import Lean
import Lean.Replay

/-!
Post-build check, not imported by the proof. Replay the local declarations
over a single Mathlib environment with the kernel API used by leanchecker.
A native_decide computation is an axiom as far as this API is concerned.
The numerical computation must be run during the actual build.
-/
open Lean

namespace Postcheck

def loadPart (mod : Name) : IO ModuleData := do
  let file ← findOLean mod
  let mut files := #[file]
  let srv := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  if ← srv.pathExists then
    files := files.push srv
    if ← priv.pathExists then files := files.push priv
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw (IO.userError s!"empty object file {mod}")
  return data

structure Batch where
  seen : NameSet := {}
  todo : Array (Name × ModuleData) := #[]

def gather : Nat → Name → Batch → IO Batch
  | 0, m, _ => throw (IO.userError s!"too many levels in {m}")
  | depth+1, m, state => do
    if state.seen.contains m || !(`Conjectures).isPrefixOf m then return state
    let data ← loadPart m
    let mut next := {state with seen := state.seen.insert m}
    for item in data.imports do
      next ← gather depth item.module next
    return {next with todo := next.todo.push (m,data)}

/-- Reconstruct the exact proposition emitted by Lean 4.36 for one group.
In particular the decidability instance must be equality of booleans. -/
def expected (j g : Nat) : Expr :=
  let yes := mkConst ``Bool.true
  let eqTrue := fun b => mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) b yes
  let test := mkApp2 (mkConst `Wavefront.Prellberg.Check.block) (mkNatLit j) (mkNatLit g)
  let inst := mkApp2 (mkConst ``instDecidableEqBool) test yes
  eqTrue (mkApp2 (mkConst ``Decidable.decide) (eqTrue test) inst)

def permitted : Std.HashMap Name Expr := Id.run do
  let mut entries := {}
  for j in [4:40] do
    for g in [0:j / 10 + 1] do
      let code := (if j < 10 then "B0" else "B") ++ toString j ++ toString g
      let mod := Name.str `Conjectures.NoThreeInLine.Prellberg.Coverage code
      entries := entries.insert mod (expected j g)
  return entries

/-- Follow constants in both types and proof terms. This is a separate
diagnostic from the list of axioms printed by Lean. -/
def reachable (kernel : Kernel.Environment) (names : NameSet) (count : Nat)
    (root : Name) : IO NameSet := do
  let mut seen := ({} : NameSet).insert root
  let mut work := [root]
  for _ in [:count] do
    let n :: todo := work | break
    work := todo
    let some ci := kernel.find? n | throw (IO.userError s!"missing declaration {n}")
    for m in ci.getUsedConstantsAsSet do
      if names.contains m && !seen.contains m then
        seen := seen.insert m
        work := m :: work
  unless work.isEmpty do throw (IO.userError "incomplete dependency traversal")
  return seen

/-- Check use of the sweep, common vertex weights, deadlines, angular
enclosures and scaling in the actual proof of the conditional bound. -/
def theoryLinks : List Name := [
  `Wavefront.Sweep.clock_sweep,
  `Wavefront.Vertex.Weights.jensen_square,
  `Wavefront.Vertex.Weights.concave,
  `Wavefront.Vertex.Warped.sqrt_le_tangent,
  `Wavefront.Prellberg.Check.le_deadlines,
  `Wavefront.Prellberg.Check.scene_covers,
  `Wavefront.Prellberg.Check.budget_sound,
  `Wavefront.Prellberg.total_bound,
  `Wavefront.Prellberg.pair_risk,
  `Wavefront.Prellberg.AllBlocks.uniform,
  `Wavefront.Prellberg.AllBlocks.risk,
  `Wavefront.Prellberg.AllBlocks.eventually]

def requireLinks (kernel : Kernel.Environment) (names : NameSet) (count : Nat)
    (root : Name) (required nativeNames : List Name) : IO Unit := do
  let deps ← reachable kernel names count root
  for n in required ++ nativeNames do
    unless deps.contains n do
      throw (IO.userError s!"dependency {n} not found in {root}")
  IO.println s!"{root} uses all {required.length} selected lemmas and {nativeNames.length} required numerical axioms."

def check (roots : List Name) : IO Unit := do
  let mut batch : Batch := {}
  for mod in roots do
    batch ← gather 500 mod batch
  if batch.todo.isEmpty then throw (IO.userError "no project modules")
  let base ← importModules #[{module := `Mathlib}] {}
  let mut kernel := base.toKernelEnv
  let mut count := 0
  let mut native := 0
  let mut nativeNames : List Name := []
  let mut names : NameSet := {}
  let mut remaining := permitted
  for (mod,data) in batch.todo do
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo info := ci then
        if remaining[mod]? != some info.type || !info.levelParams.isEmpty ||
            !info.name.toString.contains "._native.native_decide.ax" then
          throw (IO.userError s!"unrecognized local axiom in {mod}: {info.name} : {info.type}")
        remaining := remaining.erase mod
        native := native + 1
        nativeNames := info.name :: nativeNames
      names := names.insert ci.name
      constants := constants.insert ci.name ci
    IO.println s!"Replay {mod} ({constants.size} declarations)"
    (← IO.getStdout).flush
    kernel ← kernel.replay constants
    count := count + constants.size
  IO.println s!"Kernel replay passed: {batch.todo.size} modules, {count} local declarations."
  IO.println s!"Local native_decide axioms accepted by replay: {native}."
  if names.contains `Wavefront.Prellberg.AllBlocks.exact then
    for n in theoryLinks do IO.println s!"Theory dependency: {n}"
    requireLinks kernel names count `Wavefront.Prellberg.AllBlocks.exact theoryLinks []
  if roots.contains `Conjectures.NoThreeInLine.Prellberg.Result then
    unless native == 96 && remaining.isEmpty do
      throw (IO.userError s!"expected 96 numerical groups, got {native}")
    IO.println "Each numerical axiom has exactly the expected proposition and group indices."
    for n in [`Conjectures.NoThreeInLine.PrellbergExact, `Conjectures.NoThreeInLine.PrellbergTheorem1,
              `Conjectures.NoThreeInLine.PrellbergEventually, `Conjectures.NoThreeInLine.Prellberg15601] do
      unless (kernel.find? n).isSome do throw (IO.userError s!"missing {n}")
      let more := [`Wavefront.Prellberg.verified,`Wavefront.Prellberg.Results.all]
      requireLinks kernel names count n (theoryLinks ++ more) nativeNames

end Postcheck

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := if args.isEmpty then [`Conjectures.NoThreeInLine.Prellberg.Result]
              else args.map String.toName
  Postcheck.check mods

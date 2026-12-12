import Conjectures.NoThreeInLine.Prellberg.Run

/-! Scheduling of spatial subdivisions. A successful visit always checks
the whole square or all four children. Task scheduling affects only time. -/
namespace Wavefront.Prellberg.Check

def attempt (c : Cell) (b : Box) : Bool :=
  if b.d ≥ 512 then leaf c b 384 1 2
  else if b.d ≥ 256 then leaf c b 560 1 3
  else if b.d ≥ 128 then
    if c.i < 2 then leaf c b 864 2 2 else leaf c b 864 1 3
  else if b.d ≥ 64 then
    if c.i < 2 then leaf c b 1216 3 1 else leaf c b 1216 2 2
  else if b.d ≥ 32 then leaf c b 1792 3 2
  else if b.d ≥ 16 then leaf c b 2304 3 2
  else if b.d ≥ 8 then leaf c b 3072 4 2
  else if b.d ≥ 4 then leaf c b 4096 4 2
  else if b.d ≥ 2 then leaf c b 6144 4 3
  else leaf c b 8192 5 2

def visit (c : Cell) : Nat → Box → Bool
  | 0,b => attempt c b
  | k+1,b => attempt c b ||
      (visit c k (b.sub 0 0) && visit c k (b.sub 0 1) &&
       visit c k (b.sub 1 0) && visit c k (b.sub 1 1))

def smallBox (c : Cell) (u v : Nat) : Box := ⟨c.i*A+512*u,c.j*A+512*v,512⟩

def job (c : Cell) (u v : Nat) : Task Bool :=
  Task.spawn fun _ => visit c 9 (smallBox c u v)

def jobs (i j : Nat) : List (Task Bool) :=
  if i > j ∨ H i j = 0 then []
  else
    let c := cell i j
    (List.range 16).flatMap fun u => (List.range 16).map (job c u)

def block (j g : Nat) : Bool :=
  let work := (List.range 10).flatMap fun u => jobs (10*g+u) j
  work.all Task.get

end Wavefront.Prellberg.Check

import Conjectures.NoThreeInLine.Prellberg.Leading

/-! Primitive-direction summation of a fixed vertex envelope.
All error constants are independent of the order of the board and location
of the root inside its certified square. -/
noncomputable section
namespace Wavefront.Prellberg
open JointScan Check Finset NoThreeInLineWavefront

def factor (k : ℕ) := (6 / Real.pi ^ 2) * Real.log (↑(40*k:ℕ))
theorem factor_nn {k : ℕ} (hk : 0 < k) : 0 ≤ factor k :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 40*k by omega)))

def errBound (n : ℕ) (a : Buf) := ∑ i : Fin 4, |halfError (envelope n a i)|

theorem errBound_le (n : ℕ) (a : Buf) (i : Fin 4) :
    halfError (envelope n a i) ≤ errBound n a :=
  (le_abs_self _).trans (single_le_sum (f:=fun i => |halfError (envelope n a i)|)
    (fun _ _ => abs_nonneg _) (mem_univ i))

def scalar (k n : ℕ) := scale^2 / (2*n*(D:ℝ)^2) * factor k

theorem single_half {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (o : Root)
    (s : List Atom) (neg : Bool) (i : Fin 4) :
    halfDirectionSum (envelope n (accumulate o neg n s) i) (40*k) ≤
      scalar k n * (chart o neg n s).atV i + errBound n (accumulate o neg n s) := by
  let a := accumulate o neg n s
  have he : |halfDirectionSum (envelope n a i) (40*k) -
    (∫ x in (0:ℝ)..1, envelope n a i x) * factor k| ≤ halfError (envelope n a i) :=
    primitive_angular_bv _ (envelope_bv n a i) _ (by positivity)
  have hh := (abs_le.mp he).2.trans (errBound_le _ _ _)
  dsimp only [a] at hh
  rw [envelope_integral _ _ hn] at hh
  unfold scalar
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem half_avg {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) {n : ℕ} (hn : 0 < n) (neg : Bool) :
    (∑ d ∈ Ioc 0 (40*k), ∑ b ∈ prim d, (mainPart k p neg s d b / d)^2) ≤
      w.avg (fun i => halfDirectionSum (envelope n (accumulate o neg n s) i) (40*k)) := by
  simp only [halfDirectionSum,w.sum]
  apply sum_le_sum
  intro d hd
  rw [avg_div,w.sum,Finset.sum_div]
  apply sum_le_sum
  intro b hb
  obtain ⟨hd₁,hd₂⟩ := mem_Ioc.mp hd
  have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
  rw [div_pow]
  exact div_le_div_of_nonneg_right (mainPart_le h hk hn neg hd₁ hd₂ hb') (sq_nonneg _)

def axisCost (o : Root) (n : ℕ) (s : List Atom) :=
  errBound n (accumulate o false n s) + errBound n (accumulate o true n s) + 2*latticeCost s
def axisEnergy (k : ℕ) (p : Point) := energy k p false + energy k p true

theorem half_bound {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) {n : ℕ} (hn : 0 < n) (neg : Bool) :
    energy k p neg ≤ scalar k n * bl w (chart o neg n s) +
      errBound n (accumulate o neg n s) + latticeCost s := by
  refine (energy_le hk p neg s).trans (add_le_add ?_ le_rfl)
  refine (half_avg h hk hn neg).trans ?_
  have hh := w.mono (single_half hk hn o s neg)
  rw [w.add,w.const,w.mul] at hh
  exact hh

theorem axis_bound {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    axisEnergy k p ≤ scalar k n * bl w (axis o n s) + axisCost o n s := by
  rw [axisEnergy,axis,bl_add,axisCost]
  linarith only [half_bound h hk hn false,half_bound h hk hn true]

def totalEnergy (k : ℕ) (p : Point) := axisEnergy k p + axisEnergy k p.swap
def totalCost (o : Root) (n : ℕ) (s : List Atom) := axisCost o n s + axisCost o.swap n s
def cap : ℝ := 3.28986

theorem total_swap (k : ℕ) (p : Point) : totalEnergy k p.swap = totalEnergy k p := by
  simp [totalEnergy,add_comm]

theorem flip_bl_eq (q : Quad) (w : W) : bl (flipW w) q = bl w q.swap := by
  exact bl_flip q.swap w

theorem total_bound {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) (hp : p ∈ board (40*k)) {n : ℕ} (hn : 0 < n)
    (hc : (score o n s).peak * 100000 ≤ 328986 * 2 * (n:ℤ) * D * D) :
    totalEnergy k p ≤ scale^2 * cap * factor k + totalCost o n s := by
  have h₀ := axis_bound h hk hn
  have h₁ := axis_bound (h.flip hk hp) hk hn
  rw [flip_bl_eq] at h₁
  have ht : totalEnergy k p ≤ scalar k n * bl w (score o n s) + totalCost o n s := by
    rw [totalEnergy,score,bl_add,totalCost]
    linarith only [h₀,h₁]
  apply ht.trans
  apply add_le_add_left
  rw [scalar,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (factor_nn hk)
  rw [div_mul_eq_mul_div,mul_comm (scale^2),mul_div_right_comm,mul_comm (scale^2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hd : (0:ℝ) < D := by norm_num [D]
  rw [div_le_iff₀ (by positivity)]
  have he : ((score o n s).peak:ℝ) * 100000 ≤ 328986 * 2 * (n:ℝ) * D * D :=
    by exact_mod_cast hc
  unfold cap
  exact (bl_le w _).trans (by linarith only [he])

end Wavefront.Prellberg

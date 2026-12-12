import Conjectures.NoThreeInLine.Prellberg.LineTable
import Conjectures.NoThreeInLine.UniversalSweep

/-!
Sample the table at the midpoints of the 40k by 40k grid. The factor
1.00000123 is a convenient reference normalization. Scale.lean allows
a further multiplier and takes the supremum up to the exact endpoint.
-/
namespace Wavefront.Prellberg
open Finset JointScan JointScan.Paper

noncomputable def scale : ℝ := 1.00000123
noncomputable def mean : ℝ := scale * (12480795587 / 8000000000)
noncomputable def unitMass (k : ℕ) : ℝ := scale / (10000000 * (40 * (k:ℝ)))
def raw (k : ℕ) (z : Point) := H (z.1/k) (z.2/k)
noncomputable def m (k : ℕ) (z : Point) := unitMass k * (raw k z:ℝ)

theorem scale_pos : 0 < scale := by norm_num [scale]
theorem unit_nonneg (k : ℕ) : 0 ≤ unitMass k := by
  unfold unitMass
  have := scale_pos
  positivity

theorem m_nonneg (k : ℕ) (z : Point) : 0 ≤ m k z :=
  mul_nonneg (unit_nonneg _) (Nat.cast_nonneg _)

theorem index_lt {k : ℕ} (hk : 0 < k) {z : Point} (hz : z ∈ board (40*k)) :
    z.1/k < 40 ∧ z.2/k < 40 := by
  simpa only [Nat.div_lt_iff_lt_mul hk, board, mem_product, mem_range] using hz

theorem raw_swap {k : ℕ} (hk : 0 < k) {z : Point} (hz : z ∈ board (40*k)) :
    raw k z.swap = raw k z := by
  have hh := index_lt hk hz
  exact symm ⟨_,hh.2⟩ ⟨_,hh.1⟩

theorem site_bound {k : ℕ} (hk : 0 < k) {z : Point} (hz : z ∈ board (40*k)) :
    m k z ≤ 5.57 / ((40*k : ℕ):ℝ) := by
  have hh := index_lt hk hz
  have ht : (raw k z:ℝ) ≤ 55661110 := by
    exact_mod_cast (show raw k z ≤ 55661110 from bound ⟨_,hh.1⟩ ⟨_,hh.2⟩)
  apply (mul_le_mul_of_nonneg_left ht (unit_nonneg k)).trans
  unfold unitMass scale
  push_cast
  field_simp
  norm_num

private theorem cells (k : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (40*k), f (i/k) = k * ∑ a ∈ range 40, f a := by
  have h := (finProdFinEquiv.symm : Fin (40*k) ≃ Fin 40 × Fin k).sum_comp
    (fun z : Fin 40 × Fin k => f z.1)
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  change ∑ i : Fin (40*k), f (finProdFinEquiv.symm i : Fin 40 × Fin k).1 = _
  rw [h,Fintype.sum_prod_type,Finset.mul_sum]
  simp

theorem raw_total (k : ℕ) : ∑ z ∈ board (40*k), raw k z = k * (k * 24961591174) := by
  rw [board,sum_product]
  simp only [raw,cells k (H _)]
  rw [cells k (fun i => k * ∑ j ∈ range 40, H i j),← Finset.mul_sum,total]

theorem total_mass {k : ℕ} (hk : 0 < k) :
    ∑ z ∈ board (40*k), m k z = mean * ((40*k : ℕ):ℝ) := by
  simp only [m,← Finset.mul_sum,← Nat.cast_sum,raw_total]
  unfold mean unitMass
  push_cast
  field_simp
  ring

end Wavefront.Prellberg

import Conjectures.NoThreeInLine.Prellberg.Data

/-! Exact compressed line test on the coarse square. We use columns
even for slopes of absolute value 2. This gives slack without interpolation. -/
namespace Wavefront.Prellberg
open Finset

def layer (c b : ℤ) (i : ℕ) : ℕ :=
  let j := c*i+b
  if 0 ≤ j ∧ j < 40 then H i j.toNat else 0

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally f n + f n

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

set_option maxHeartbeats 100000000 in
private theorem table : ∀ c : Fin 5, ∀ b : Fin 196,
    tally (layer ((c.val : ℤ)-2) ((b.val : ℤ)-78)) 40 ≤ 797520093 := by
  decide +kernel

theorem layer_bound (c b : ℤ) (hc : -2 ≤ c ∧ c ≤ 2) :
    ∑ i ∈ range 40, layer c b i ≤ 797520093 := by
  by_cases hb : -78 ≤ b ∧ b ≤ 117
  · have h := table ⟨(c+2).toNat,by omega⟩ ⟨(b+78).toNat,by omega⟩
    simp only [tally_eq, show ((c+2).toNat:ℤ)-2=c by omega,
      show ((b+78).toNat:ℤ)-78=b by omega] at h
    exact h
  · rw [sum_eq_zero]
    · decide
    intro i hi
    have hu : (i:ℤ) < 40 := by have := mem_range.mp hi; omega
    have hlo := mul_le_mul_of_nonneg_right hc.1 (Int.natCast_nonneg i)
    have hhi := mul_le_mul_of_nonneg_right hc.2 (Int.natCast_nonneg i)
    simp only [layer,ite_eq_right_iff]
    intro h
    omega

end Wavefront.Prellberg

import Conjectures.NoThreeInLine.Prellberg.Extremal
import Conjectures.NoThreeInLine.Prellberg.Certificate

/-!
# Prellberg's 40 by 40 construction, December 2026

The exact liminf bound, the statement of Theorem 1, and all sufficiently
large board sizes. The only native reductions are the finite evaluations in
Prellberg/Coverage. The implication from AllBlocks is proved without them.
-/

open Filter Wavefront Wavefront.Prellberg

/-- Exact lower bound displayed in Prellberg's note. -/
theorem Conjectures.NoThreeInLine.PrellbergExact :
    (12480795587/8000000000 : ℝ) * (Real.pi / Real.sqrt (3*(328986/100000 : ℝ))) ≤
      liminf (fun n : ℕ => (maxPoints n:ℝ)/n) atTop :=
  verified.exact

/-- Theorem 1, with the strict inequality as stated in the paper. -/
theorem Conjectures.NoThreeInLine.PrellbergTheorem1 :
    (1.56010135:ℝ) < liminf (fun n : ℕ => (maxPoints n:ℝ)/n) atTop :=
  (lt_trans (by norm_num) exact_gt).trans_le verified.exact

/-- Stronger explicit coefficient, valid on every sufficiently large board. -/
theorem Conjectures.NoThreeInLine.PrellbergEventually :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℕ × ℕ),
      Legal n S ∧ (1.5601013769:ℝ)*n ≤ S.card :=
  eventually_atTop.1 (verified.eventually exact_gt)

/-- A direct 1.5601 statement, spelling out the determinant and grid bounds. -/
theorem Conjectures.NoThreeInLine.Prellberg15601 :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℕ × ℕ),
      ((∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) ≠ ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1)) ∧
        (1.5601:ℝ)*n ≤ S.card :=
  eventually_atTop.1 (verified.eventually (lt_trans (by norm_num) exact_gt))

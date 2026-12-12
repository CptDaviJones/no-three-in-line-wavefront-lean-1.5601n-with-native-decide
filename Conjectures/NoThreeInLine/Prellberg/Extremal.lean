import Conjectures.NoThreeInLine.Prellberg.Scale

/-! The maximum over all legal subsets and the exact liminf statement. -/
noncomputable section
namespace Wavefront.Prellberg
open JointScan Finset Filter
open scoped Classical

/-- Prellberg's D(n), in zero-based coordinates. -/
def maxPoints (n : ℕ) := ((board n).powerset.filter (Legal n)).sup card

theorem le_maxPoints {n : ℕ} {S : Finset Point} (hs : Legal n S) : S.card ≤ maxPoints n := by
  apply Finset.le_sup
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hs⟩
  intro z hz
  simpa only [board,mem_product,mem_range] using hs.1 z hz

theorem maxPoints_attained (n : ℕ) : ∃ S : Finset Point, Legal n S ∧ maxPoints n = S.card := by
  have he : Legal n ∅ := by simp [Legal]
  have hs : ((board n).powerset.filter (Legal n)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),he⟩⟩
  obtain ⟨S,hS,h⟩ := Finset.exists_mem_eq_sup _ hs card
  exact ⟨S,(mem_filter.mp hS).2,h⟩

theorem card_bound {n : ℕ} {S : Finset Point} (h : Legal n S) : S.card ≤ 2*n := by
  have hm : Set.MapsTo Prod.fst ↑S ↑(range n) := fun z hz => mem_range.mpr (h.1 z hz).1
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _ ∈ range n, 2 := by
      apply sum_le_sum
      intro i _
      by_contra! hh
      obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hh
      obtain ⟨ha,hx⟩ := mem_filter.mp ha
      obtain ⟨hb,hy⟩ := mem_filter.mp hb
      obtain ⟨hc,hz⟩ := mem_filter.mp hc
      exact h.2 a ha b hb c hc hab hac hbc (by simp [hx,hy,hz])
    _ = _ := by simp [Nat.mul_comm]

theorem maxPoints_bounded : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (maxPoints n:ℝ)/n) := by
  apply isBoundedUnder_of_eventually_le (a:=(2:ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨S,hS,h⟩ := maxPoints_attained n
  rw [h,div_le_iff₀ (by positivity)]
  exact_mod_cast card_bound hS

theorem AllBlocks.exact (h : AllBlocks) :
    exactBound ≤ liminf (fun n : ℕ => (maxPoints n:ℝ)/n) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  apply le_liminf_of_le maxPoints_bounded.isCoboundedUnder_ge
  filter_upwards [h.eventually hc,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨S,hS,he⟩ := hn
  exact (le_div_iff₀ (by positivity)).mpr (he.trans (Nat.cast_le.mpr (le_maxPoints hS)))

end Wavefront.Prellberg

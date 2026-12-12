import Conjectures.NoThreeInLine.Prellberg.Mass

/-! Discrete primitive line capacity, with no passage to a continuum limit.
For any direction of height at most two, one coordinate advances by one.
Grouping by the residue of that coordinate modulo k reduces the whole
line to k of the integer tests in LineTable. -/

namespace Wavefront.Prellberg
open Finset JointScan JointScan.Paper JointScan.Paper.Pencils
open scoped Classical

private theorem raw_graph {k : ℕ} (hk : 0 < k) {s : Finset Point}
    (hs : s ⊆ board (40*k)) {c b : ℤ} (hc : -2 ≤ c ∧ c ≤ 2)
    (hl : ∀ z ∈ s, (z.2 : ℤ) = c*z.1+b) :
    ∑ z ∈ s, raw k z ≤ k * 797520093 := by
  let row (z : Point) := z.1 % k
  let ix (z : Point) := z.1 / k
  have hr : ∀ z ∈ s, row z ∈ range k :=
    fun z _ => mem_range.mpr (Nat.mod_lt _ hk)
  rw [← sum_fiberwise_of_maps_to hr]
  calc
    _ ≤ ∑ _r ∈ range k, (797520093:ℕ) := ?_
    _ = _ := by simp
  apply sum_le_sum
  intro r _
  let f := s.filter (fun z => row z = r)
  let d := (c*r+b)/(k:ℤ)
  have he (z : Point) (hz : z ∈ f) : raw k z = layer c d (ix z) := by
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    have hy := (index_lt hk (hs hz')).2
    have hx : (z.1:ℤ) = (k:ℤ) * (ix z:ℤ) + r := by
      rw [← he]; exact_mod_cast (Nat.div_add_mod z.1 k).symm
    have hg : ((z.2/k:ℕ):ℤ) = c * ix z + d := by
      rw [Int.natCast_ediv,hl z hz',hx]
      rw [show c * ((k:ℤ) * (ix z:ℤ) + r) + b = (c*r+b) + c*(ix z:ℤ)*k by ring,
        Int.add_mul_ediv_right _ _ (by omega : (k:ℤ) ≠ 0)]
      exact add_comm .. 
    simp only [layer]
    rw [← hg]
    rw [ite_eq_left ⟨Int.natCast_nonneg _, (by exact_mod_cast hy)⟩,Int.toNat_natCast]
    rfl
  have inj : Set.InjOn ix f := by
    intro x hx y hy heq
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := mem_filter.mp hy
    have eq : x.1 = y.1 := by
      have ex : k * ix x + row x = x.1 := Nat.div_add_mod _ _
      have ey : k * ix y + row y = y.1 := Nat.div_add_mod _ _
      rw [heq,hx'',← hy'',ey] at ex
      exact ex.symm
    have h₁ := hl x hx'
    rw [eq,← hl y hy'] at h₁
    exact Prod.ext eq (by omega)
  calc
    _ = ∑ z ∈ f, layer c d (ix z) := sum_congr rfl he
    _ = ∑ i ∈ f.image ix, layer c d i := (sum_image inj).symm
    _ ≤ ∑ i ∈ range 40, layer c d i := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros;omega)
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (index_lt hk (hs (mem_filter.mp hz).1)).1
    _ ≤ _ := layer_bound c d hc

private theorem coprime_prim {v x : Point} (hx : v ≠ x) :
    (Pencils.prim v x).1.natAbs.Coprime (Pencils.prim v x).2.natAbs := by
  unfold Pencils.prim
  simp only [stretch,Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left _ _),
    Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right _ _),Int.natAbs_natCast]
  exact Nat.coprime_div_gcd_div_gcd (stretch_pos hx)

private theorem component_one {i j : ℤ} (hg : i.natAbs.Coprime j.natAbs)
    (h : max i.natAbs j.natAbs ≤ 2) : i.natAbs = 1 ∨ j.natAbs = 1 := by
  by_contra! hh
  have ha : 2 ∣ i.natAbs := by omega
  have hb : 2 ∣ j.natAbs := by omega
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ha hb hg

private theorem as_graph {k : ℕ} (hk : 0 < k) {s : Finset Point} (hs : s ⊆ board (40*k))
    {i j : ℤ} (hi : i.natAbs = 1) (hj : j.natAbs ≤ 2) (p : Point)
    (hl : ∀ z ∈ s, i*((z.2:ℤ)-p.2) = j*((z.1:ℤ)-p.1)) :
    ∑ z ∈ s, raw k z ≤ k * 797520093 := by
  have h : i = 1 ∨ i = -1 := by omega
  rcases h with rfl | rfl
  · apply raw_graph hk hs (c:=j) (b:=(p.2:ℤ)-j*p.1) (by omega)
    intro z hz
    linear_combination hl z hz
  · apply raw_graph hk hs (c:=-j) (b:=(p.2:ℤ)+j*p.1) (by omega)
    intro z hz
    linear_combination -hl z hz

theorem raw_short {k : ℕ} (hk : 0 < k) {a b : Point} (hn : a ≠ b)
    (ht : lineHeight a b ≤ 2) :
    ∑ z ∈ (board (40*k)).filter (col a b), raw k z ≤ k * 797520093 := by
  let s := (board (40*k)).filter (col a b)
  have hs : s ⊆ board (40*k) := filter_subset .. 
  rw [height_eq hn] at ht
  have hh (z : Point) (hz : z ∈ s) :
      (Pencils.prim a b).1*((z.2:ℤ)-a.2) = (Pencils.prim a b).2*((z.1:ℤ)-a.1) := by
    have h := (mem_filter.mp hz).2
    apply mul_right_cancel₀ (show (stretch a b:ℤ) ≠ 0 by have := stretch_pos hn;omega)
    rw [mul_right_comm _ _ (stretch a b:ℤ),expand_x,
      mul_right_comm (Pencils.prim a b).2 _ (stretch a b:ℤ),expand_y]
    dsimp [col,delta] at *
    linear_combination -h
  rcases component_one (coprime_prim hn) ht with hx | hy
  · exact as_graph hk hs hx (max_le_iff.mp ht).2 a hh
  · have hs' : s.image Prod.swap ⊆ board (40*k) := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      simpa [board,and_comm] using hs hw
    have h := as_graph hk hs' hy (max_le_iff.mp ht).1 a.swap (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (hh w hw).symm)
    rw [sum_image (by intro x _ y _ heq; simpa using congrArg Prod.swap heq)] at h
    exact le_trans (sum_congr rfl (fun z hz => (raw_swap hk (hs hz)).symm)).le h

theorem capacity {k : ℕ} (hk : 2 ≤ k) :
    Sweep.Capacity 5.57 1.994 (40*k) (m k) := by
  have hk' : 0 < k := by omega
  refine ⟨fun z hz => ⟨m_nonneg _ _,site_bound hk' hz⟩,?_⟩
  intro a ha b hb hn
  by_cases ht : lineHeight a b ≤ 2
  · have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr
      (raw_short hk' hn ht)) (unit_nonneg k)
    unfold lineMass
    simp only [m,← Finset.mul_sum,← Nat.cast_sum]
    apply h.trans
    unfold unitMass scale
    push_cast
    field_simp
    norm_num
  · have hh : (3:ℝ) ≤ lineHeight a b := by exact_mod_cast (by omega : 3 ≤ lineHeight a b)
    apply (Paper.lineMass_tally _ a b hn _ (by positivity)
      (fun z hz => site_bound hk' hz)).trans
    have hn' : 80 ≤ ((40*k:ℕ):ℝ) := by exact_mod_cast (by omega : 80 ≤ 40*k)
    have hpos : (0:ℝ) < (40*k:ℕ) := by linarith
    calc
      _ ≤ (((40*k : ℕ):ℝ)/3+1) * (5.57/((40*k:ℕ):ℝ)) := by gcongr
      _ ≤ _ := by field_simp; linarith

end Wavefront.Prellberg

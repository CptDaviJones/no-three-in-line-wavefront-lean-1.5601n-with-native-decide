import Conjectures.NoThreeInLine.Prellberg.Angular

/-! A primitive direction cover with the warped order. Horizontal lines,
vertical lines and diagonals are all included. Overlaps are harmless. -/
noncomputable section
namespace Wavefront.Prellberg
open JointScan Check Finset
open scoped Classical

def orient (swap : Bool) (p : Point) : Point := if swap then p.swap else p

@[simp] theorem orient_twice (s : Bool) (p : Point) : orient s (orient s p) = p := by
  cases s <;> rfl

@[simp] theorem orient_board (s : Bool) (n : ℕ) (p : Point) :
    orient s p ∈ board n ↔ p ∈ board n := by cases s <;> simp [orient,board,and_comm]

abbrev RayIndex := (_d : ℕ) × ℕ
abbrev PairIndex := Bool × Bool × RayIndex

def indexSet (k : ℕ) : Finset PairIndex :=
  univ ×ˢ univ ×ˢ ((Ioc 0 (40*k)).sigma prim)
def family (k : ℕ) (p : Point) (j : PairIndex) : Finset Point :=
  let q := orient j.1 p
  let i := j.2.2
  (lineSites k q j.2.1 i.1 i.2).image (orient j.1)

theorem mem_family {k : ℕ} {p z : Point} {u neg : Bool} {d b : ℕ}
    (h : orient u z ∈ lineSites k (orient u p) neg d b) :
    z ∈ family k p (u,neg,⟨d,b⟩) :=
  mem_image.mpr ⟨_,h,orient_twice _ _⟩

theorem Early.flip {k : ℕ} (hk : 0 < k) {p z : Point} (hp : p ∈ board (40*k))
    (h : Early k p z) : Early k p.swap z.swap := by
  refine ⟨fun he => h.1 (by simpa using congrArg Prod.swap he),?_,?_⟩
  · exact (orient_board true _ _).mpr h.2.1
  · rw [time_swap hk h.2.1,time_swap hk hp]
    exact h.2.2

theorem Inc.flip {p z : Point} {u v : ℤ} (h : Inc p z u v) : Inc p.swap z.swap v u :=
  h.imp fun _ he => ⟨he.2,he.1⟩

private theorem horizontal {k : ℕ} {p z w : Point} (hp : p ∈ board (40*k))
    (hz : Early k p z) (hw : Early k p w)
    {u v : ℤ} (hg : Int.gcd u v = 1) (hle : v.natAbs ≤ u.natAbs)
    (hz' : Inc p z u v) (hw' : Inc p w u v) :
    ∃ (neg : Bool) (d b : ℕ), d ∈ Ioc 0 (40*k) ∧ b ∈ prim d ∧
      z ∈ lineSites k p neg d b ∧ w ∈ lineSites k p neg d b := by
  have hu : 0 < u.natAbs := by
    by_contra! h
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    simp [hu,hv] at hg
  have hlen : u.natAbs ≤ 40*k := by
    obtain ⟨t,hx,hy⟩ := hz'
    have ht : t ≠ 0 := by
      intro he
      apply hz.1
      apply Prod.ext <;> [simpa [he] using hx; simpa [he] using hy]
    have hz1 := mem_range.mp (mem_product.mp hz.2.1).1
    have hp1 := mem_range.mp (mem_product.mp hp).1
    have he : u*t = (z.1:ℤ)-p.1 := by linarith
    have hh : u.natAbs*t.natAbs ≤ 40*k := by rw [← Int.natAbs_mul,he];omega
    exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ht)).trans hh
  let a := if 0 ≤ u then v else -v
  let neg := decide (a < 0)
  have he : slope neg * v.natAbs = a := by
    have ha : a.natAbs = v.natAbs := by dsimp [a];split <;> simp
    rw [← ha]
    simp only [Check.slope,neg,decide_eq_true_eq]
    split <;> simp only [one_mul,neg_mul] <;> omega
  have member (q : Point) (ha : Early k p q) (h : Inc p q u v) :
      q ∈ lineSites k p neg u.natAbs v.natAbs := by
    rw [mem_sites]
    refine ⟨ha.2.1,ha.2.2,?_⟩
    rw [he]
    obtain ⟨l,h1,h2⟩ := h
    by_cases h : 0 ≤ u
    · have he : (u.natAbs:ℤ) = u := by omega
      exact ⟨l,by rw [he];exact h1,by simpa [a,h] using h2⟩
    · have he : (u.natAbs:ℤ) = -u := by omega
      exact ⟨-l,by simpa [he] using h1,by simpa [a,h] using h2⟩
  have hc : v.natAbs.Coprime u.natAbs := by rw [Nat.coprime_comm];exact hg
  exact ⟨neg,u.natAbs,v.natAbs,mem_Ioc.mpr ⟨hu,hlen⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hle⟩,hc⟩, member _ hz hz', member _ hw hw'⟩

private def liftPoint (p : Point) : ℤ × ℤ := (p.1,p.2)

theorem pairs_covered {k : ℕ} (hk : 0 < k) {p z w : Point} (hp : p ∈ board (40*k))
    (hz : Early k p z) (hw : Early k p w) (hc : Paper.col p z w) :
    ∃ j ∈ indexSet k, z ∈ family k p j ∧ w ∈ family k p j := by
  have hne : liftPoint p ≠ liftPoint z := by
    intro he
    exact hz.1 (Prod.ext (by have := congrArg Prod.fst he; dsimp [liftPoint] at this; omega)
      (by have := congrArg Prod.snd he; dsimp [liftPoint] at this; omega))
  obtain ⟨⟨u,v⟩,c,_,hg,hc'⟩ := GridLines.parametrization (liftPoint p) (liftPoint z) hne
  have rep (q : Point) (h : Paper.col p z q) : Inc p q u v := by
    have he := hc' (liftPoint q) h
    exact ⟨c (liftPoint q),(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  have hz' := rep z (by simp [Paper.col,mul_comm])
  have hw' := rep w hc
  rcases le_total v.natAbs u.natAbs with h | h
  · obtain ⟨neg,d,b,hd,hb,h1,h2⟩ := horizontal hp hz hw hg h hz' hw'
    exact ⟨(false,neg,⟨d,b⟩),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_univ _,mem_sigma.mpr ⟨hd,hb⟩⟩⟩,mem_family (u:=false) h1,mem_family (u:=false) h2⟩
  · have hg' : Int.gcd v u = 1 := (Int.gcd_comm ..).trans hg
    obtain ⟨neg,d,b,hd,hb,h1,h2⟩ := horizontal ((orient_board true _ _).mpr hp)
      (hz.flip hk hp) (hw.flip hk hp) hg' h hz'.flip hw'.flip
    exact ⟨(true,neg,⟨d,b⟩),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_univ _,mem_sigma.mpr ⟨hd,hb⟩⟩⟩,mem_family (u:=true) h1,mem_family (u:=true) h2⟩

theorem family_sum {k : ℕ} (hk : 0 < k) (p : Point) (u neg : Bool) (j : RayIndex) :
    (∑ z ∈ family k p (u,neg,j), m k z) = lineMass k (orient u p) neg j.1 j.2 := by
  unfold family
  rw [sum_image (by intro a _ b _ he; simpa using congrArg (orient u) he)]
  apply sum_congr rfl
  intro z hz
  cases u
  · rfl
  · exact m_swap hk (mem_sites.mp hz).1

theorem family_energy {k : ℕ} (hk : 0 < k) (p : Point) :
    (∑ j ∈ indexSet k, (∑ z ∈ family k p j, m k z)^2) = totalEnergy k p := by
  simp only [indexSet,sum_product,Fintype.sum_bool,family_sum hk,sum_sigma]
  unfold totalEnergy axisEnergy energy
  simp only [orient,ite_true,Bool.false_eq_true,ite_false]
  ring

def prior (k : ℕ) (p : Point) := (board (40*k)).filter fun z =>
  0 < m k z ∧ time k z ≤ time k p ∧ z ≠ p

theorem pair_risk {k : ℕ} (hk : 0 < k) {p : Point} (hp : p ∈ board (40*k)) :
    Sweep.pairRisk p (m k) (prior k p) ≤ totalEnergy k p / 2 := by
  let t := (prior k p).toList
  have hn : t.Nodup := nodup_toList _
  have he (z : Point) (hz : z ∈ t) : Early k p z := by
    obtain ⟨hb,_,ht,hne⟩ := mem_filter.mp (mem_toList.mp hz)
    exact ⟨hne,hb,ht⟩
  have h := PairFamilyBound.pair_mass_le (indexSet k) (family k p) p (m k) (m_nonneg k) t hn
    (fun z hz w hw _ hc => pairs_covered hk hp (he z hz) (he w hw) hc)
  rw [Sweep.pairMass_eq_pairRisk p _ _ hn,family_energy hk] at h
  simpa only [t,toList_toFinset] using h

end Wavefront.Prellberg

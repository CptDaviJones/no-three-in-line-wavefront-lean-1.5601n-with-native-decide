import Conjectures.NoThreeInLine.Prellberg.Lattice

/-! Correctness of range increments, prefix sums and (possibly empty) bin partitions. -/
noncomputable section
namespace Wavefront.Prellberg.Check
open Finset

def offsetAt (a : Buf) (m : ℕ) := ∑ i ∈ range m, a[i]!.delta
def paid (a : Buf) (k : ℕ) := a[k]!.vals.add (constEnds (offsetAt a (k+1)))
def budget (a : Buf) (w : W) (v : Dir) := ev w v.t (paid a v.k)

theorem budget_eq (a : Buf) (w : W) (v : Dir) :
    budget a w v = ev w v.t a[v.k]!.vals + offsetAt a (v.k+1) := by
  simp [budget,paid]

@[simp] theorem size_mark (a : Buf) (i : ℕ) (u : ℤ) : (mark a i u).size = a.size :=
  Array.size_modify
@[simp] theorem size_bump (a : Buf) (i : ℕ) (z : Ends) : (bump a i z).size = a.size :=
  Array.size_modify
@[simp] theorem size_scatter (f : ℕ → Ends) (l j : ℕ) (a : Buf) :
    (scatter f l j a).size = a.size := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [scatter, ih, size_bump]

@[simp] theorem size_segment (b : Band) (f : ℕ → Ends) (l r : ℕ) (a : Buf) :
    (segment b f l r a).size = a.size := by
  unfold segment
  split_ifs <;> simp

@[simp] theorem size_bins (b : Band) (f : ℕ → Ends) (n : ℕ) (a : Buf) :
    (paintBins b f n a).size = a.size := by simp [paintBins]

@[simp] theorem size_paint (p : Root) (neg : Bool) (n : ℕ) (a : Buf) (t : Atom) :
    (paintAtom p neg n a t).size = a.size := by cases t <;> simp [paintAtom]

theorem entry_mark (a : Buf) (i j : ℕ) (u : ℤ) (hj : j < a.size) :
    (mark a i u)[j]!.vals = a[j]!.vals ∧
    (mark a i u)[j]!.delta = a[j]!.delta + (if i = j then u else 0) := by
  rw [getElem!_pos (mark a i u) j (by simpa using hj : j < (mark a i u).size),getElem!_pos a j hj]
  unfold mark
  rw [Array.getElem_modify]
  split <;> simp

theorem entry_bump (a : Buf) (i j : ℕ) (z : Ends) (hj : j < a.size) :
    (bump a i z)[j]!.vals = (if i = j then a[j]!.vals.add z else a[j]!.vals) ∧
    (bump a i z)[j]!.delta = a[j]!.delta := by
  rw [getElem!_pos (bump a i z) j (by simpa using hj : j < (bump a i z).size),getElem!_pos a j hj]
  unfold bump
  rw [Array.getElem_modify]
  split <;> simp

theorem budget_mark (a : Buf) (i : ℕ) (u : ℤ) (w : W) (v : Dir) (hk : v.k < a.size) :
    budget (mark a i u) w v = budget a w v + (if i ≤ v.k then (u:ℝ) else 0) := by
  have he : offsetAt (mark a i u) (v.k+1) =
      offsetAt a (v.k+1) + (if i ≤ v.k then u else 0) := by
    unfold offsetAt
    calc
      _ = ∑ j ∈ range (v.k+1), (a[j]!.delta + if i=j then u else 0) := by
        apply sum_congr rfl
        intro j hj
        exact (entry_mark a i j u ((mem_range.mp hj).trans_le hk)).2
      _ = _ := by rw [sum_add_distrib,sum_ite_eq]; simp
  rw [budget_eq,budget_eq,(entry_mark _ _ _ _ hk).1, he]
  simp [add_assoc]

theorem budget_bump (a : Buf) (i : ℕ) (z : Ends) (w : W) (v : Dir) (hk : v.k < a.size) :
    budget (bump a i z) w v = budget a w v + (if i = v.k then ev w v.t z else 0) := by
  have he : offsetAt (bump a i z) (v.k+1) = offsetAt a (v.k+1) := by
    apply sum_congr rfl
    intro j hj
    exact (entry_bump a i j z ((mem_range.mp hj).trans_le hk)).2
  rw [budget_eq,budget_eq,(entry_bump _ _ _ _ hk).1, he]
  split <;> simp [add_right_comm]

theorem budget_scatter (f : ℕ → Ends) (l j : ℕ) (a : Buf) (w : W) (v : Dir)
    (hk : v.k < a.size) :
    budget (scatter f l j a) w v =
      budget a w v + (if l ≤ v.k ∧ v.k < l+j then ev w v.t (f v.k) else 0) := by
  induction j generalizing a with
  | zero => simp [scatter]
  | succ j ih =>
    rw [scatter,ih _ (by simpa),budget_bump _ _ _ _ _ hk]
    by_cases h : l+j = v.k
    · simp [h,show v.k < l+(j+1) by omega,show l ≤ v.k by omega]
    · simp only [ite_eq_right h,add_zero]
      simp only [show v.k < l+(j+1) ↔ v.k < l+j by omega]

theorem budget_segment {v : Dir} {w : W} {b : Band} {f : ℕ → Ends} {z : ℝ}
    (hc : Controls v w z b f) (l r : ℕ) (a : Buf) (hk : v.k < a.size) :
    budget a w v + (if l ≤ v.k ∧ v.k < r then z else 0) ≤ budget (segment b f l r a) w v := by
  unfold segment
  by_cases hg : l ≥ r
  · simp [hg,show ¬(l ≤ v.k ∧ v.k < r) by omega]
  rw [ite_eq_right hg]
  by_cases h : b.first.above l r
  · rw [ite_eq_left h]
    have hu : l ≤ v.k ∧ v.k < r → z ≤ (b.whole:ℝ) :=
      fun g => hc.full (Linear.above_pos h g.1 g.2)
    by_cases hz : b.whole == 0
    · rw [ite_eq_left hz]
      have hh := beq_iff_eq.mp hz
      rw [hh,Int.cast_zero] at hu
      split <;> simp_all
    rw [ite_eq_right hz,budget_mark _ _ _ _ _ (by simpa),budget_mark _ _ _ _ _ hk]
    push_cast
    split_ifs <;> first | omega | linarith [hu (by omega)] | linarith
  rw [ite_eq_right h]
  by_cases hh : b.second.above l r
  · rw [ite_eq_left hh]
    split
    · rename_i hi
      exact add_le_of_nonpos_right (hc.empty (Linear.above_pos hh hi.1 hi.2))
    simp
  rw [ite_eq_right hh,budget_scatter _ _ _ _ _ _ hk,Nat.add_sub_of_le (by omega : l ≤ r)]
  split
  · exact add_le_add le_rfl hc.localBound
  exact le_rfl

theorem budget_bins {v : Dir} {w : W} {b : Band} {f : ℕ → Ends} {z : ℝ}
    (hc : Controls v w z b f) (a : Buf) (hk : v.k < a.size) :
    budget a w v + z ≤ budget (paintBins b f v.n a) w v := by
  let l := b.left v.n
  let r := max l (b.right v.n)
  let a' := segment b f 0 l a
  let a'' := scatter f l (r-l) a'
  have hlr : l ≤ r := le_max_left _ _
  have hk' : v.k < a'.size := by simpa [a']
  have hk'' : v.k < a''.size := by simpa [a'',a']
  have h₁ := budget_segment hc 0 l a hk
  have h₂ : budget a'' w v = _ := budget_scatter f l (r-l) a' w v hk'
  rw [Nat.add_sub_of_le hlr] at h₂
  apply le_trans _ (budget_segment hc r v.n a'' hk'')
  rw [h₂]
  change budget a w v + _ ≤ budget (segment b f 0 l a) w v + _ + _
  have := v.hk
  split_ifs at * <;> first | omega | linarith [hc.localBound]

theorem budget_atom {v : Dir} (p : Root) (w : W) (hd : 0 ≤ p.d) {h : ℝ} (hh : 0 < h)
    (a : Buf) (hk : v.k < a.size) (t : Atom) (ht : t.valid) :
    budget a w v + observed p w v h t ≤ budget (paintAtom p v.neg v.n a t) w v := by
  cases t with
  | edge x y d u => exact budget_bins (edge_controls p w v hd hh x y d u ht) a hk
  | tri f => exact budget_bins (tri_controls p w v hd hh f ht) a hk

def massAt (s : List Atom) (neg : Bool) (r x y : ℝ) :=
  (s.map (Atom.eval neg r x y)).sum
def errAt (s : List Atom) := (s.map Atom.err).sum
def Valid (s : List Atom) := ∀ t ∈ s, Atom.valid t

theorem errAt_nonneg (s : List Atom) : 0 ≤ errAt s := by
  induction s with
  | nil => simp [errAt]
  | cons a s ih => exact add_nonneg a.err_nonneg ih

theorem budget_sum {v : Dir} (p : Root) (w : W) (hd : 0 ≤ p.d) {h : ℝ} (hh : 0 < h)
    (s : List Atom) (hs : Valid s) (a : Buf) (hk : v.k < a.size) :
    budget a w v + ((∑ i ∈ samples p w h, massAt s v.neg (τ p w) (X p w + i*h)
      (Y p w + v.s*v.m*(i*h))) * h - errAt s * h) ≤
    budget (s.foldl (paintAtom p v.neg v.n) a) w v := by
  induction s generalizing a with
  | nil => simp [massAt,errAt]
  | cons t s ih =>
    rw [List.foldl_cons]
    have ht := budget_atom (v:=v) p w hd hh a hk t (hs t (by simp))
    apply le_trans _ (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)) _ (by simpa))
    simp only [massAt,errAt,List.map_cons,List.sum_cons,sum_add_distrib,observed] at *
    linarith only [ht]

theorem size_acc (p : Root) (neg : Bool) (n : ℕ) (s : List Atom) :
    (accumulate p neg n s).size = n := by
  suffices ∀ a : Buf, (s.foldl (paintAtom p neg n) a).size = a.size by
    exact (this (init n)).trans Array.size_replicate
  induction s with
  | nil => intro a; rfl
  | cons t s ih => intro a; rw [List.foldl_cons,ih,size_paint]

theorem budget_init (w : W) (v : Dir) : budget (init v.n) w v = 0 := by
  have ht (i : ℕ) (hi : i < v.n) : (init v.n)[i]! = ⟨constEnds 0,0⟩ := by
    rw [getElem!_pos (init v.n) i (by simpa [init])]
    simp [init]
  have hu : offsetAt (init v.n) (v.k+1) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [ht i ((mem_range.mp hi).trans_le v.hk)]
  rw [budget_eq,hu,ht v.k v.hk]
  simp

theorem budget_sound (p : Root) (w : W) (v : Dir) (hd : 0 ≤ p.d) {h : ℝ} (hh : 0 < h)
    (s : List Atom) (hs : Valid s) :
    (∑ i ∈ samples p w h, massAt s v.neg (τ p w) (X p w + i*h) (Y p w + v.s*v.m*(i*h))) * h ≤
    budget (accumulate p v.neg v.n s) w v + errAt s * h := by
  have hb := budget_sum (v:=v) p w hd hh s hs (init v.n) (by simpa [init] using v.hk)
  rw [budget_init,zero_add] at hb
  exact sub_le_iff_le_add.mp hb

end Wavefront.Prellberg.Check

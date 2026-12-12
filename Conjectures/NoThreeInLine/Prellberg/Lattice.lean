import Conjectures.NoThreeInLine.Prellberg.Bands
import Conjectures.NoThreeInLine.DensityGain.WavefrontProgress

/-! Sampling closed triangles and half-open rectangles on a shifted lattice.
The error per primitive direction is uniform in the root. -/
noncomputable section
namespace Wavefront.Prellberg.Check
open Chord

theorem upper_count {h t a b : ℝ} (hh : 0 < h) (hab : a ≤ b) (s : Finset ℤ)
    (hs : ∀ i ∈ s, t + (i:ℝ)*h ∈ Set.Icc a b) :
    (s.card:ℝ)*h ≤ b-a+2*h := by
  have hsub : s ⊆ indices a (b+h) t h := by
    intro i hi
    exact (mem_indices hh i).mpr ⟨(hs i hi).1,(hs i hi).2.trans_lt (lt_add_of_pos_right _ hh)⟩
  have hu := (abs_lt.mp (count_error (t:=t) (hab.trans (le_add_of_nonneg_right hh.le)) hh)).2
  have h' := mul_lt_mul_of_pos_right hu hh
  rw [sub_mul,div_mul_cancel₀ _ hh.ne'] at h'
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hh.le)
  linarith

theorem lower_count {h t a b : ℝ} (hh : 0 < h) (s : Finset ℤ)
    (hs : ∀ i : ℤ, t + i*h ∈ Set.Ioo a b → i ∈ s) :
    b-a-2*h ≤ (s.card:ℝ)*h := by
  rcases le_total (a+h) b with h'|h'
  · have hsub : indices (a+h) b t h ⊆ s := by
      intro i hi
      obtain ⟨hl,hr⟩ := (mem_indices hh _).mp hi
      exact hs i ⟨(lt_add_of_pos_right a hh).trans_le hl,hr⟩
    have hu := (abs_lt.mp (count_error (t:=t) h' hh)).1
    have he := mul_lt_mul_of_pos_right hu hh
    rw [sub_mul,div_mul_cancel₀ _ hh.ne'] at he
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hh.le)
    linarith
  · exact (show b-a-2*h ≤ 0 by linarith).trans (by positivity)

def onEdge (neg : Bool) (x y d a b : ℝ) : Prop :=
  a ∈ Set.Ico x (x+d) ∧ (if neg then b < y else y ≤ b)
instance (neg : Bool) (x y d a b : ℝ) : Decidable (onEdge neg x y d a b) := by
  unfold onEdge; infer_instance

def samples (p : Root) (w : W) (h : ℝ) := indices 0 P (X p w) h

def hits (p : Root) (w : W) (v : Dir) (h x y d : ℝ) :=
  (samples p w h).filter (fun i : ℤ => onEdge v.neg x y d (X p w + i*h)
    (Y p w + v.s*v.m*(i*h)))

theorem cross_le {p : Root} {w : W} {v : Dir} {x y d z : ℝ}
    (h : onEdge v.neg x y d (X p w + z) (Y p w + v.s*v.m*z)) :
    crossX p w v y ≤ X p w + z := by
  rw [crossX,add_le_add_iff_left,div_le_iff₀ v.hm]
  have h' := h.2
  by_cases hn : v.neg <;> simp [hn,Dir.s,slope] at h' ⊢ <;> linarith

theorem cross_hit {p : Root} {w : W} {v : Dir} {x y d z : ℝ}
    (hx : X p w+z ∈ Set.Ico x (x+d)) (hc : crossX p w v y < X p w+z) :
    onEdge v.neg x y d (X p w + z) (Y p w + v.s*v.m*z) := by
  rw [crossX,add_lt_add_iff_left,div_lt_iff₀ v.hm] at hc
  refine ⟨hx,?_⟩
  by_cases hn : v.neg <;> simp [hn,Dir.s,slope] at hc ⊢ <;> linarith

theorem hit_count (p : Root) (w : W) (v : Dir) {h : ℝ} (hh : 0 < h)
    {x y d : ℕ} (he : x+d ≤ P) :
    |((hits p w v h x y d).card:ℝ)*h - span x d (crossX p w v y)| ≤ 2*h := by
  let c := crossX p w v y
  let b := (x:ℝ)+d
  let a := min b (max (x:ℝ) c)
  have he' : b ≤ (P:ℝ) := by dsimp [b]; exact_mod_cast he
  have hlo : b-a-2*h ≤ ((hits p w v h x y d).card:ℝ)*h := by
    apply lower_count (t:=X p w) hh
    intro i hi
    rcases (min_lt_iff.mp hi.1) with hi'|hi'
    · exact False.elim (hi.2.not_ge hi'.le)
    obtain ⟨hi₀,hc⟩ := max_lt_iff.mp hi'
    have h₀ : (0:ℝ) ≤ x := Nat.cast_nonneg _
    exact Finset.mem_filter.mpr ⟨(mem_indices hh i).mpr ⟨h₀.trans hi₀.le,hi.2.trans_le he'⟩,
      cross_hit ⟨hi₀.le,hi.2⟩ hc⟩
  have hhi : ((hits p w v h x y d).card:ℝ)*h ≤ b-a+2*h := by
    apply upper_count (t:=X p w) hh (min_le_left _ _)
    intro i hi
    have h' := (Finset.mem_filter.mp hi).2
    exact ⟨(min_le_right _ _).trans (max_le h'.1.1 (cross_le h')), h'.1.2.le⟩
  rw [span_interval _ _ (by positivity)]
  change |_ - (b-a)| ≤ _
  rw [abs_le]
  constructor <;> linarith

def Atom.eval (neg : Bool) (r x y : ℝ) : Atom → ℝ
  | .edge a b d z => if onEdge neg a b d x y then (slope neg : ℝ)*z else 0
  | .tri f => if f.inside x y r then f.h else 0

def Atom.valid : Atom → Prop
  | .edge x _ d _ => x+d ≤ P
  | .tri f => 0 ≤ f.h

def Atom.err : Atom → ℝ
  | .edge _ _ _ a => 2 * |(a:ℝ)|
  | .tri f => 2 * |(f.h:ℝ)|

theorem Atom.err_nonneg (a : Atom) : 0 ≤ a.err := by cases a <;> simp only [err] <;> positivity

def observed (p : Root) (w : W) (v : Dir) (h : ℝ) (a : Atom) : ℝ :=
  (∑ i ∈ samples p w h, a.eval v.neg (τ p w) (X p w + i*h) (Y p w + v.s*v.m*(i*h))) * h -
    a.err * h

structure Controls (v : Dir) (w : W) (z : ℝ) (b : Band) (f : ℕ → Ends) : Prop where
  localBound : z ≤ ev w v.t (f v.k)
  full : 0 < b.first.atReal v.u → z ≤ b.whole
  empty : 0 < b.second.atReal v.u → z ≤ 0

theorem edge_controls (p : Root) (w : W) (v : Dir) (hd : 0 ≤ p.d) {h : ℝ} (hh : 0 < h)
    (x y d : ℕ) (a : ℤ) (he : x+d ≤ P) :
    Controls v w (observed p w v h (.edge x y d a)) (edgeBand p v.neg v.n x y d a)
      (edgeCost (ray p v.n (slope v.neg) x y d a)) := by
  let c := crossX p w v y
  have h₀ : observed p w v h (.edge x y d a) ≤ v.s*a*span x d c := by
    have hs : |v.s| = 1 := by unfold Dir.s slope; split <;> norm_num
    have hc := mul_le_mul_of_nonneg_left (hit_count (y:=y) p w v hh he) (abs_nonneg (v.s*a))
    rw [← abs_mul,abs_mul v.s,hs,one_mul] at hc
    have hu := (abs_le.mp hc).2
    unfold observed
    simp only [Atom.eval,Atom.err,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change ((hits p w v h x y d).card:ℝ) * (v.s*a) * h - 2*|(a:ℝ)| * h ≤ _
    dsimp [c]
    linarith only [hu]
  refine ⟨h₀.trans (edge_bound p w v x y d a), ?_,?_⟩
  · intro h'
    rw [show span x d c = d from edge_full w v hd h'] at h₀
    simpa [edgeBand,band,Dir.s] using h₀
  · intro h'
    rw [show span x d c = 0 from edge_empty w v hd h',mul_zero] at h₀
    exact h₀

theorem tri_controls (p : Root) (w : W) (v : Dir) (hd : 0 ≤ p.d) {h : ℝ} (hh : 0 < h)
    (f : Cut) (hf : 0 ≤ f.h) :
    Controls v w (observed p w v h (.tri f)) (triBand p v.neg v.n f)
      (triCost (wedge p v.n (slope v.neg) f)) := by
  have hz : (0:ℝ) ≤ f.h := by exact_mod_cast hf
  have h₀ : 0 < (triBand p v.neg v.n f).first.atReal v.u ∨
      0 < (triBand p v.neg v.n f).second.atReal v.u → observed p w v h (.tri f) ≤ 0 := by
    intro he
    have hs := tri_separated w v hd he
    simp only [observed,Atom.eval,hs,ite_false,Finset.sum_const_zero,zero_mul,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (Atom.err_nonneg _) hh.le)
  refine ⟨?_,fun h' => by rw [tri_zero,Int.cast_zero]; exact h₀ (.inl h'),fun h' => h₀ (.inr h')⟩
  obtain ⟨a,b,hab,he,hin⟩ := tri_interval p w v f hf
  let J := (samples p w h).filter (fun i : ℤ =>
    f.inside (X p w+i*h) (Y p w+v.s*v.m*(i*h)) (τ p w))
  have hc : (J.card:ℝ)*h ≤ b-a+2*h := by
    apply upper_count (t:=0) hh hab
    intro i hi
    rw [zero_add]
    exact hin _ (Finset.mem_filter.mp hi).2
  unfold observed
  simp only [Atom.eval,Atom.err,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,abs_of_nonneg hz]
  change (J.card:ℝ) * f.h * h - 2*f.h*h ≤ _
  linear_combination he + (f.h:ℝ)*hc

end Wavefront.Prellberg.Check

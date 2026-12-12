import Conjectures.NoThreeInLine.Prellberg.Clock
import Conjectures.NoThreeInLine.Prellberg.Buffer

/-! The integer scene dominates the actual set of earlier donors, also in ties.
All statements in this file hold pointwise, including at the boundary. -/
noncomputable section
namespace Wavefront.Prellberg.Check

@[simp] theorem mass_nil (neg : Bool) (r x y : ℝ) : massAt [] neg r x y = 0 := rfl
@[simp] theorem mass_cons (a : Atom) (s : List Atom) (neg : Bool) (r x y : ℝ) :
    massAt (a::s) neg r x y = a.eval neg r x y + massAt s neg r x y := rfl
@[simp] theorem mass_append (a b : List Atom) (neg : Bool) (r x y : ℝ) :
    massAt (a++b) neg r x y = massAt a neg r x y + massAt b neg r x y := by
  simp [massAt]

structure Safe (neg : Bool) (r x y : ℝ) (s : List Atom) : Prop where
  valid : Valid s
  nn : 0 ≤ massAt s neg r x y

structure Covers (c : Cell) (b : Box) (neg : Bool) (r x y : ℝ) (s : List Atom) : Prop
    extends Safe neg r x y s where
  cover : Within b x y → clock c x y ≤ r → (c.h:ℝ) ≤ massAt s neg r x y

variable {neg : Bool} {r x y : ℝ} {a s : List Atom}

theorem safe_nil : Safe neg r x y [] := ⟨by simp [Valid],le_refl _⟩
theorem Safe.append (ha : Safe neg r x y a) (hs : Safe neg r x y s) :
    Safe neg r x y (a++s) := by
  constructor
  · intro t h
    exact (List.mem_append.mp h).elim (ha.valid t) (hs.valid t)
  rw [mass_append]
  exact add_nonneg ha.nn hs.nn

instance (b : Box) (x y : ℝ) : Decidable (Within b x y) := by unfold Within; infer_instance

theorem edges_identity (b : Box) (a : ℤ) (neg : Bool) (r x y : ℝ) :
    massAt (edges b a) neg r x y =
      if Within b x y then (a:ℝ) else 0 := by
  cases neg <;>
    simp only [edges,mass_cons,mass_nil,Atom.eval,Within,onEdge,slope,
      Bool.false_eq_true,ite_false,ite_true,Int.cast_one,Int.cast_neg,Nat.cast_add,
      add_zero,one_mul,neg_mul,mul_neg,neg_neg,Set.mem_Ico]
  all_goals
    have := Nat.cast_nonneg (α:=ℝ) b.d
    split_ifs <;> first | ring1 | grind

theorem edges_cover {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b k) (hc : 0 ≤ c.h) :
    Covers c b neg r x y (edges b c.h) := by
  have hc' : (0:ℝ) ≤ c.h := by exact_mod_cast hc
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa [Valid,edges,Atom.valid] using h.last
  · rw [edges_identity];split <;> first | assumption | exact le_rfl
  · intro hb _
    rw [edges_identity,ite_eq_left hb]

theorem tri_safe {f : Cut} (h : 0 ≤ f.h) : Safe neg r x y [.tri f] := by
  constructor
  · simpa [Valid,Atom.valid] using h
  simp only [mass_cons,mass_nil,add_zero,Atom.eval]
  split
  · exact_mod_cast h
  exact le_rfl

theorem min_down (q : Quad) (w : W) (hw : w.coeff 2 = 0) :
    (min (min q.a q.d) q.b : ℝ) ≤ bl w q := by
  let m := min (min q.a q.d) q.b
  have he : bl w (⟨q.a,q.b,m,q.d⟩) = bl w q := by simp [bl_expr,hw]
  rw [← he]
  exact (by simp [Quad.bot,m,min_comm,min_left_comm] : (min (min (q.a:ℝ) q.d) q.b) ≤
    ((⟨q.a,q.b,m,q.d⟩:Quad).bot:ℝ)).trans (le_bl _ _)

theorem min_up (q : Quad) (w : W) (hw : w.coeff 1 = 0) :
    (min (min q.a q.d) q.c : ℝ) ≤ bl w q := by
  simpa [Quad.swap,bl_expr,flipW,add_assoc,add_comm,add_left_comm] using
    min_down q.swap (flipW w) (by exact hw)

theorem inside_cut (b : Box) (a : ℤ) (q : Quad) (w : W) (down : Bool)
    (ht : if down then w.coeff 2 = 0 else w.coeff 1 = 0)
    (hb : Within b x y) (hx : px b w = x) (hy : py b w = y) (hr : bl w q ≤ r) :
    (cut b a q down).inside x y r := by
  refine ⟨Set.Ico_subset_Icc_self hb.1,Set.Ico_subset_Icc_self hb.2,?_,?_⟩
  · subst x y
    cases down <;> simp [cut,px,py,wx,wy] at ht ⊢
    · rw [ht]
      exact mul_le_mul_of_nonneg_right (by linarith [w.nonneg 2]) (by positivity)
    · rw [ht]
      exact mul_le_mul_of_nonneg_right (by linarith [w.nonneg 1]) (by positivity)
  · subst x y
    have hh := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) b.d)
    cases down <;> simp [cut,px,py,wx,wy,bl_expr,w0 w] at ht hh ⊢ <;>
      rw [ht] at hh ⊢ <;> linarith only [hh]

theorem partial_cover {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b k)
    (hc : 0 ≤ c.h) {hi : ℤ} (hr : r ≤ hi) :
    Covers c b neg r x y (partialBox b c.h (nodes c b) hi) := by
  let q := nodes c b
  let sa := if min (min q.a q.d) q.b ≤ hi then [Atom.tri (cut b c.h q true)] else []
  let sb := if min (min q.a q.d) q.c ≤ hi then [Atom.tri (cut b c.h q false)] else []
  have ha : Safe neg r x y sa := by
    unfold sa
    split
    · exact tri_safe hc
    exact safe_nil
  have hb : Safe neg r x y sb := by
    unfold sb
    split
    · exact tri_safe hc
    exact safe_nil
  refine ⟨ha.append hb, ?_⟩
  intro hw ht
  change _ ≤ massAt (sa++sb) _ _ _ _
  rw [mass_append]
  obtain ⟨w,htr,hx,hy⟩ := hw.weights h.pos
  have hh : bl w q ≤ r := (nodes_le h htr).trans (by rw [hx,hy]; exact ht)
  rcases htr with hu|hd
  · have h₀ : min (min q.a q.d) q.c ≤ hi := by
      exact_mod_cast (min_up q w hu).trans (hh.trans hr)
    have h₁ := inside_cut b c.h q w false hu hw hx hy hh
    apply le_add_of_nonneg_of_le ha.nn
    unfold sb
    rw [ite_eq_left h₀]
    simp [Atom.eval,h₁,show (cut b c.h q false).h = c.h from rfl]
  · have h₀ : min (min q.a q.d) q.b ≤ hi := by
      exact_mod_cast (min_down q w hd).trans (hh.trans hr)
    have h₁ := inside_cut b c.h q w true hd hw hx hy hh
    apply le_add_of_le_of_nonneg _ hb.nn
    unfold sa
    rw [ite_eq_left h₀]
    simp [Atom.eval,h₁,show (cut b c.h q true).h = c.h from rfl]

theorem late_cover {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b k)
    {hi : ℤ} (hr : r ≤ hi) (hl : (nodes c b).bot > hi) :
    Covers c b neg r x y [] := by
  refine ⟨safe_nil,?_⟩
  intro hw ht
  obtain ⟨w,htr,hx,hy⟩ := hw.weights h.pos
  have hh := (le_bl _ _).trans (nodes_le h htr)
  rw [hx,hy] at hh
  exact False.elim (hl.not_ge (Int.cast_le (R:=ℝ) |>.mp (hh.trans (ht.trans hr))))

theorem donors_cover (c : Cell) (hc : 0 ≤ c.h) (lo hi : ℤ) (hr : r ≤ hi)
    {k : ℕ} {b : Box} (h : Aligned c b k) :
    Covers c b neg r x y (donors c lo hi k b (nodes c b)) := by
  induction k generalizing b with
  | zero =>
    rw [donors]
    split
    · exact late_cover h hr (by assumption)
    split
    · exact edges_cover h hc
    exact partial_cover h hc hr
  | succ k ih =>
    rw [donors]
    split
    · exact late_cover h hr (by assumption)
    split
    · exact edges_cover h hc
    have h₀ := ih (h.sub (le_of_lt (by decide : 0 < 1)) (le_of_lt (by decide : 0 < 1)))
    have h₁ := ih (h.sub (le_of_lt (by decide : 0 < 1)) le_rfl)
    have h₂ := ih (h.sub le_rfl (le_of_lt (by decide : 0 < 1)))
    have h₃ := ih (h.sub le_rfl le_rfl)
    refine ⟨((h₀.toSafe.append h₁.toSafe).append h₂.toSafe).append h₃.toSafe,?_⟩
    intro hb ht
    dsimp only
    simp only [mass_append]
    rcases Within.split h hb with h'|h'|h'|h'
    · linarith only [h₀.cover h' ht,h₁.nn,h₂.nn,h₃.nn]
    · linarith only [h₀.nn,h₁.cover h' ht,h₂.nn,h₃.nn]
    · linarith only [h₀.nn,h₁.nn,h₂.cover h' ht,h₃.nn]
    · linarith only [h₀.nn,h₁.nn,h₂.nn,h₃.cover h' ht]

end Wavefront.Prellberg.Check

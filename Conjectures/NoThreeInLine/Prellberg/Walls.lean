import Conjectures.NoThreeInLine.Prellberg.Blend

/-! The three clipping planes. The ranking heuristic never enters the proof. -/
noncomputable section
namespace Wavefront.Prellberg.Check

def Wall.holds (g : Wall) (w : W) (v : Dir) (z : ℝ) : Prop :=
  ((g.a:ℝ) + g.b*v.u) * z ≤ bl w g.z * g.n

theorem Wall.bound {g : Wall} {w : W} {v : Dir} {z : ℝ}
    (ho : g.ok v.k) (hh : g.holds w v z) : z ≤ ev w v.t (g.offset v.k) := by
  let a := g.step v.k
  let b := g.step (v.k+1)
  simp only [ok,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ho
  change (a > 0 ∧ b > 0) ∨ (((a ≥ 0 ∧ b ≥ 0) ∧ a+b > 0) ∧ g.z.peak ≤ 0) at ho
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hab : 0 < a.toNat+b.toNat := by omega
  have h := up4_sound w g.z g.n a.toNat b.toNat hab (by omega) v.hc
  have e : mix v.t a.toNat b.toNat = (g.a:ℝ) + g.b*v.u := by
    rw [← Int.cast_natCast,← Int.cast_natCast (R := ℝ) b.toNat,Int.toNat_of_nonneg ha,
      Int.toNat_of_nonneg hb]
    simp [a,b,step,mix,Dir.u]
    ring
  have hp := mix_pos (Nat.cast_nonneg a.toNat) (Nat.cast_nonneg b.toNat)
    (by exact_mod_cast hab) v.ht
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm z,e]
  rw [e] at h
  exact le_trans hh h

def Pair.bounds (r : Pair) (w : W) (v : Dir) (z : ℝ) : Prop :=
  r.hi.ok v.k ∧ r.hi.holds w v z ∧ r.lo.ok v.k ∧ r.lo.holds w v (-z)

theorem select_bounds {p : Pair} {g : Wall} {w : W} {v : Dir} {z : ℝ}
    (hp : p.bounds w v z) (hg : g.holds w v z) :
    (select p g v.k).bounds w v z := by
  unfold select
  split
  · split
    · exact ⟨by assumption,hg,hp.2.2⟩
    exact hp
  dsimp only
  split
  · rename_i h
    refine ⟨hp.1,hp.2.1,(Bool.and_eq_true _ _).mp h |>.1,?_⟩
    simp only [Wall.holds,Int.cast_neg] at hg ⊢
    linarith only [hg]
  exact hp

theorem outer_bounds {p : Root} {b : Box} {w : W} {v : Dir} {z : ℝ}
    (hx : X p w + z ∈ Set.Icc (b.x:ℝ) (b.x+b.d)) : (outer p b).bounds w v z := by
  rcases hx with ⟨h₁,h₂⟩
  simp only [X,wx] at h₁ h₂
  refine ⟨?_,?_,?_,?_⟩
  · simp [outer,Wall.ok,Wall.step]
  · simp only [outer,Wall.holds,bl_expr,w0 w]
    push_cast
    linarith only [h₂]
  · simp [outer,Wall.ok,Wall.step]
  · simp only [outer,Wall.holds,bl_expr,w0 w]
    push_cast
    linarith only [h₁]

theorem plane_holds {p : Root} {w : W} {v : Dir} {z : ℝ} {a b c e : ℤ}
    (h : a * (X p w + z) + b * (Y p w + v.s*v.m*z) ≤ (c:ℝ) + e*τ p w) :
    (plane p v.n (slope v.neg) a b c e).holds w v z := by
  have he : bl w (plane p v.n (slope v.neg) a b c e).z =
      (c:ℝ) + e*τ p w - a*X p w - b*Y p w := by
    simp only [plane,X,Y,wx,wy,τ,bl_expr,w0 w]
    push_cast
    ring
  unfold Wall.holds
  rw [he]
  simp only [plane,Int.toNat_natCast,Int.cast_mul,Int.cast_natCast]
  rw [← v.mn]
  change ((a:ℝ)*v.n+b*v.s*(v.m*v.n))*z ≤ _
  linear_combination (v.n:ℝ) * h

/-- The diagonal and the moving time plane are closed, so equality and ties
are covered. Adjacent triangles may overlap on their common diagonal. -/
def Cut.inside (f : Cut) (x y r : ℝ) : Prop :=
  x ∈ Set.Icc (f.box.x:ℝ) (f.box.x+f.box.d) ∧
  y ∈ Set.Icc (f.box.y:ℝ) (f.box.y+f.box.d) ∧
  (if f.down then y - f.box.y ≤ x - f.box.x else x - f.box.x ≤ y - f.box.y) ∧
  f.u*(x-f.box.x)+f.v*(y-f.box.y)+f.t*f.box.d ≤ r*f.box.d

instance (f : Cut) (x y r : ℝ) : Decidable (f.inside x y r) := by
  unfold Cut.inside
  infer_instance

theorem choose_bounds {p : Root} {w : W} {v : Dir} {z : ℝ} {f : Cut}
    (h : f.inside (X p w + z) (Y p w + v.s*v.m*z) (τ p w)) :
    (choose (wedge p v.n (slope v.neg) f) v.k).bounds w v z := by
  rcases h with ⟨hx,⟨hy,Hy⟩,hd,ht⟩
  unfold choose
  apply select_bounds
  · apply select_bounds
    · apply select_bounds
      · exact outer_bounds hx
      · apply plane_holds
        by_cases H : f.down <;> simp [H] <;> linarith only [hy,Hy]
    · apply plane_holds
      by_cases H : f.down <;> simp [H] at hd ⊢ <;> linarith only [hd]
  · apply plane_holds
    push_cast
    linarith only [ht]

theorem tri_interval (p : Root) (w : W) (v : Dir) (f : Cut) (hf : 0 ≤ f.h) :
    ∃ a b : ℝ, a ≤ b ∧ f.h * (b-a) ≤ ev w v.t (triCost (wedge p v.n (slope v.neg) f) v.k) ∧
      ∀ z, f.inside (X p w + z) (Y p w + v.s*v.m*z) (τ p w) → z ∈ Set.Icc a b := by
  let r := wedge p v.n (slope v.neg) f
  let q := choose r v.k
  let e := (q.hi.offset v.k).add (q.lo.offset v.k)
  change ∃ a b : ℝ, a ≤ b ∧ f.h * (b-a) ≤ ev w v.t (triCost r v.k) ∧ _
  unfold triCost
  dsimp only
  split
  · refine ⟨f.box.x - X p w, (f.box.x:ℝ)+f.box.d - X p w, by simp, ?_, ?_⟩
    · simp [r,wedge]
      exact le_of_eq (mul_comm _ _)
    · intro z hz
      exact ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  let l := -ev w v.t (q.lo.offset v.k)
  let u := ev w v.t (q.hi.offset v.k)
  refine ⟨l,max l u, le_max_left _ _, ?_,?_⟩
  · rw [ev_mul]
    apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ f.h by exact_mod_cast hf)
    have h := ev_max w v.hc 0 e
    rw [Int.cast_zero,show ev w v.t e = u-l by simp [e,u,l]] at h
    rw [← max_sub_sub_right,sub_self]
    exact h
  · intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := choose_bounds hz
    exact ⟨neg_le.mp (Wall.bound h₃ h₄), (Wall.bound h₁ h₂).trans (le_max_right _ _)⟩

end Wavefront.Prellberg.Check

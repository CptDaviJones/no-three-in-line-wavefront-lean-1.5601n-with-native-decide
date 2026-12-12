import Conjectures.NoThreeInLine.Prellberg.Walls

/-! Bounds on signed horizontal jumps. Negative jumps require lower bounds on length. -/
noncomputable section
namespace Wavefront.Prellberg.Check

def crossX (p : Root) (w : W) (v : Dir) (y : ℝ) :=
  X p w + v.s * (y - Y p w) / v.m

def span (x d c : ℝ) := max 0 (min d (x+d-c))

theorem span_nonneg (x d c : ℝ) : 0 ≤ span x d c := le_max_left _ _
theorem span_le (x c : ℝ) {d : ℝ} (hd : 0 ≤ d) : span x d c ≤ d :=
  max_le hd (min_le_left _ _)
theorem span_interval (x c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    span x d c = x+d - min (x+d) (max x c) := by
  unfold span
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem ray_eq (p : Root) (w : W) (v : Dir) (x y d a : ℤ) :
    let e := ray p v.n (slope v.neg) x y d a
    bl w e.base + bl w e.f / v.u = (x:ℝ) + d - crossX p w v y := by
  have h := v.hm.ne'
  have hu := v.hu.ne'
  dsimp only [crossX,X,Y,wx,wy]
  rw [← v.mn]
  simp only [bl_expr,w0 w,ray, Dir.s]
  push_cast
  have hn := v.hn.ne'
  field_simp
  ring

theorem rayQ_bound (p : Root) (w : W) (v : Dir) (x y d a : ℤ) (pos : Bool) :
    let e := ray p v.n (slope v.neg) x y d a
    let j : ℤ := if pos then 1 else -1
    (v.k = 0 → (e.f.map (j*·)).peak ≤ 0) →
      j*((x:ℝ)+d-crossX p w v y) ≤ ev w v.t (rayQ e v.k pos) := by
  intro e j hz
  have hx : rayQ e v.k pos =
      (⟨e.base.map (j*·),e.base.map (j*·)⟩ : Ends).add
      (up4 (e.f.map (j*·)) 1 v.k (v.k+1)) := by
    simp only [rayQ,← Int.natCast_add_one,Int.toNat_natCast]
    rfl
  have h := up4_sound w (e.f.map (j*·)) 1 v.k (v.k+1) (by omega) (by
    intro ht
    exact hz (by omega)) v.hc
  have hmix : mix v.t v.k (↑(v.k+1:ℕ)) = v.u := by simp [mix,Dir.u]; ring
  rw [bl_mul, Nat.cast_one, mul_one,hmix] at h
  have h' := (div_le_iff₀ v.hu).mpr h
  have he : ev w v.t ⟨e.base.map (j*·),e.base.map (j*·)⟩ = j*bl w e.base := by simp [ev]
  rw [hx,ev_add,he,← ray_eq p w v x y d a,mul_add,← mul_div_assoc]
  exact add_le_add le_rfl h'

theorem edge_bound (p : Root) (w : W) (v : Dir) (x y d : ℕ) (a : ℤ) :
    (v.s*a) * span x d (crossX p w v y) ≤
      ev w v.t (edgeCost (ray p v.n (slope v.neg) x y d a) v.k) := by
  let e := ray p v.n (slope v.neg) x y d a
  have hw : (e.w:ℝ) = v.s*a := by simp [e,ray,Dir.s]
  rw [← hw]
  change _ ≤ ev w v.t (edgeCost e v.k)
  unfold edgeCost
  dsimp only
  split
  · rename_i h
    have hh : (0:ℝ) ≤ e.w := by exact_mod_cast h.le
    split
    · rw [ev_const,Int.cast_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [e,ray] using span_le (x:ℝ) (crossX p w v y) (Nat.cast_nonneg (α := ℝ) d)) hh
    · rename_i he
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
      have hj := rayQ_bound p w v x y d a true (by
        intro hk
        have h₀ : e.f.peak ≤ 0 := by omega
        simpa [Quad.map,Quad.peak] using h₀)
      simp only [ite_true, Int.cast_one,one_mul, Int.cast_natCast] at hj
      have hm := ev_max w v.hc 0 (rayQ e v.k true)
      rw [Int.cast_zero] at hm
      rw [show (fun b => e.w * max 0 b) = (e.w*·) ∘ (max 0) by rfl]
      have heq : (rayQ e v.k true).map ((e.w*·) ∘ (max 0)) =
          ((rayQ e v.k true).map (max 0)).map (e.w*·) := by rfl
      rw [heq,ev_mul]
      exact mul_le_mul_of_nonneg_left ((max_le_max le_rfl ((min_le_right _ _).trans hj)).trans hm) hh
  · rename_i h
    have hh : (e.w:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt h
    split
    · rw [ev_const, Int.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hh (span_nonneg _ _ _)
    · rename_i he
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
      have hj := rayQ_bound p w v x y d a false (by
        intro hk
        have h₀ : 0 ≤ e.f.bot := by omega
        change (e.f.map ((-1)*·)).peak ≤ 0
        simp [Quad.map,Quad.bot,Quad.peak] at h₀ ⊢
        exact h₀)
      simp only [Bool.false_eq_true,ite_false,Int.cast_neg,Int.cast_one,neg_one_mul,
        Int.cast_natCast] at hj
      have hm := ev_max w v.hc (-e.len) (rayQ e v.k false)
      rw [Int.cast_neg,show (e.len:ℝ) = d by simp [e,ray]] at hm
      have heq : (rayQ e v.k false).map (fun b => -e.w * max (-e.len) b) =
          ((rayQ e v.k false).map (max (-e.len))).map ((-e.w)*·) := by rfl
      rw [heq,ev_mul,Int.cast_neg,← neg_mul_neg (e.w:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr hh)
      apply le_trans _ hm
      unfold span
      refine (neg_le_neg (le_max_right _ _)).trans ?_
      rw [min_def]
      split
      · exact le_max_left _ _
      · exact hj.trans (le_max_right _ _)

end Wavefront.Prellberg.Check

import Conjectures.NoThreeInLine.Prellberg.Rays

/-! A range of bins may be skipped only with a strict affine separation. -/
noncomputable section
namespace Wavefront.Prellberg.Check

def Linear.atReal (f : Linear) (x : ℝ) : ℝ := f.a + f.b*x

theorem Linear.above_pos {f : Linear} {l r : ℕ} {v : Dir}
    (h : f.above l r) (hl : l ≤ v.k) (hr : v.k < r) : 0 < f.atReal v.u := by
  simp only [above, Bool.and_eq_true, val] at h
  have ha : (0:ℝ) < f.a + f.b*(l:ℝ) := by exact_mod_cast of_decide_eq_true h.1
  have hb : (0:ℝ) < f.a + f.b*(r:ℝ) := by exact_mod_cast of_decide_eq_true h.2
  have hu : (l:ℝ) ≤ v.u := (Nat.cast_le.mpr hl).trans (le_add_of_nonneg_right v.ht.1.le)
  have hv : v.u ≤ r := (add_le_add le_rfl v.ht.2.le).trans (by exact_mod_cast hr)
  rcases le_total 0 (f.b:ℝ) with h'|h'
  · exact ha.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu h'))
  · exact hb.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_left hv h'))

theorem y_lo {p : Root} (w : W) (v : Dir) (hd : 0 ≤ p.d) :
    (p.lo v.neg:ℝ) ≤ v.s * Y p w ∧ v.s * Y p w ≤ p.hi v.neg := by
  have := Y_range p w hd
  cases h : v.neg <;> simp [Root.lo,Root.hi,Dir.s,slope,h] <;> tauto

theorem sepL {p : Root} (w : W) (v : Dir) (hd : 0 ≤ p.d) {x y u t a : ℤ}
    (h : 0 < (band p v.neg v.n x y u t a).first.atReal v.u) :
    0 < v.m * (x-X p w) + v.s * (Y p w-y) := by
  simp only [band,Linear.atReal,Int.cast_mul,Int.cast_sub,Int.cast_natCast] at h
  rw [← v.mn] at h
  have hx := mul_le_mul_of_nonneg_left (X_range p w hd).2 v.hm.le
  have hy := (y_lo w v hd).1
  apply pos_of_mul_pos_right _ v.hn.le
  unfold Dir.s at *
  linear_combination h + (v.n:ℝ)*hx + (v.n:ℝ)*hy

theorem sepR {p : Root} (w : W) (v : Dir) (hd : 0 ≤ p.d) {x y u t a : ℤ}
    (h : 0 < (band p v.neg v.n x y u t a).second.atReal v.u) :
    0 < v.m * (X p w-u) + v.s * (t-Y p w) := by
  simp only [band,Linear.atReal,Int.cast_mul,Int.cast_sub,Int.cast_natCast] at h
  rw [← v.mn] at h
  have hx := mul_le_mul_of_nonneg_left (X_range p w hd).1 v.hm.le
  have hy := (y_lo w v hd).2
  apply pos_of_mul_pos_right _ v.hn.le
  unfold Dir.s at *
  linear_combination h + (v.n:ℝ)*hx + (v.n:ℝ)*hy

theorem edge_full {p : Root} (w : W) (v : Dir) (hd : 0 ≤ p.d)
    {x y d : ℕ} {a : ℤ}
    (h : 0 < (edgeBand p v.neg v.n x y d a).first.atReal v.u) :
    span x d (crossX p w v y) = d := by
  have h' := sepL w v hd h
  push_cast at h'
  have hc : crossX p w v y ≤ x := by
    unfold crossX
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ v.hm]
    linarith
  rw [span,min_eq_left (by linarith),max_eq_right (by positivity)]

theorem edge_empty {p : Root} (w : W) (v : Dir) (hd : 0 ≤ p.d)
    {x y d : ℕ} {a : ℤ}
    (h : 0 < (edgeBand p v.neg v.n x y d a).second.atReal v.u) :
    span x d (crossX p w v y) = 0 := by
  have h' := sepR w v hd h
  push_cast at h'
  have hc : (x:ℝ)+d ≤ crossX p w v y := by
    unfold crossX
    rw [add_comm (X p w),← sub_le_iff_le_add,le_div_iff₀ v.hm]
    linarith
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hc))

theorem tri_separated {p : Root} (w : W) (v : Dir) (hd : 0 ≤ p.d) {f : Cut}
    (h : 0 < (triBand p v.neg v.n f).first.atReal v.u ∨
         0 < (triBand p v.neg v.n f).second.atReal v.u) (z : ℝ) :
    ¬ f.inside (X p w + z) (Y p w + v.s*v.m*z) (τ p w) := by
  rintro ⟨⟨hx,Hx⟩,⟨hy,Hy⟩,hΔ,_⟩
  apply lt_irrefl (0:ℝ)
  have hm := v.hm.le
  have ht := sub_nonneg.mpr v.hm_lt.le
  unfold triBand at h
  dsimp only at h
  by_cases hn : v.neg
  · have hs : v.s = -1 := by simp [Dir.s,slope,hn]
    simp only [ite_eq_left hn] at h
    rcases h with h | h
    · have h' := sepL w v hd h
      rw [hs] at h' hy
      push_cast at h'
      linear_combination h' + v.m*hx + hy
    · have h' := sepR w v hd h
      rw [hs] at h' Hy
      push_cast at h'
      linear_combination h' + v.m*Hx + Hy
  have hs : v.s = 1 := by simp [Dir.s,slope,hn]
  simp only [ite_eq_right hn] at h
  rw [hs] at hΔ hy Hy
  by_cases hf : f.down
  · simp only [ite_eq_left hf] at h hΔ
    rcases h with h | h
    · have h' := sepL w v hd h
      rw [hs] at h'
      push_cast at h'
      linear_combination h' + hΔ + (1-v.m)*Hx
    · have h' := sepR w v hd h
      rw [hs] at h'
      push_cast at h'
      linear_combination h' + v.m*Hx + hy
  · simp only [ite_eq_right hf] at h hΔ
    rcases h with h | h
    · have h' := sepL w v hd h
      rw [hs] at h'
      push_cast at h'
      linear_combination h' + v.m*hx + Hy
    · have h' := sepR w v hd h
      rw [hs] at h'
      push_cast at h'
      linear_combination h' + hΔ + (1-v.m)*hx

@[simp] theorem tri_zero (p : Root) (neg : Bool) (n : ℕ) (f : Cut) :
    (triBand p neg n f).whole = 0 := by
  simp [triBand,band]; split_ifs <;> rfl

end Wavefront.Prellberg.Check

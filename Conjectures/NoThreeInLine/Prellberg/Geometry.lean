import Conjectures.NoThreeInLine.Prellberg.Blend

/-! Dyadic squares respect the two affine pieces of the warped clock.
The same representation works for both interpolation and the moving deadline. -/
noncomputable section
namespace Wavefront.Prellberg.Check

def Within (b : Box) (x y : ℝ) :=
  x ∈ Set.Ico (b.x:ℝ) (b.x+b.d) ∧ y ∈ Set.Ico (b.y:ℝ) (b.y+b.d)

structure Aligned (c : Cell) (b : Box) (k : ℕ) : Prop where
  pos : 0 < b.d
  div : 2^k ∣ b.d
  last : b.x+b.d ≤ P
  diag : b.x+c.j*A = b.y+c.i*A ∨ b.x+c.j*A+b.d ≤ b.y+c.i*A ∨ b.y+c.i*A+b.d ≤ b.x+c.j*A

theorem Aligned.half {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b (k+1)) :
    b.d / 2 * 2 = b.d :=
  Nat.div_mul_cancel (dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) h.div)

theorem Aligned.sub {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b (k+1))
    {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) : Aligned c (b.sub i j) k := by
  have he := h.half
  have hp := h.pos
  have hd := h.div
  rw [pow_succ,mul_comm] at hd
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Box.sub]; omega
  · exact (Nat.dvd_div_iff_mul_dvd (show 2 ∣ b.d from dvd_trans (dvd_mul_right _ _) hd)).mpr hd
  · have := h.last
    interval_cases i <;> simp only [Box.sub,zero_mul,one_mul] <;> omega
  · have := h.diag
    interval_cases i <;> interval_cases j <;> simp only [Box.sub,zero_mul,one_mul] <;> omega

theorem Aligned.full (c : Cell) (hi : c.i < 40) {k : ℕ} (hk : k ≤ 13) :
    Aligned c (macroBox c) k := by
  refine ⟨by change 0 < A; decide,?_,?_,?_⟩
  · exact pow_dvd_pow 2 hk
  · simp only [macroBox,P,A]; omega
  · left; simp [macroBox,add_comm]

theorem Within.split {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b (k+1))
    {x y : ℝ} (hb : Within b x y) :
    Within (b.sub 0 0) x y ∨ Within (b.sub 0 1) x y ∨
    Within (b.sub 1 0) x y ∨ Within (b.sub 1 1) x y := by
  have he : (((b.d/2 : ℕ):ℝ))*2 = b.d := by exact_mod_cast h.half
  rcases hb with ⟨⟨hx,Hx⟩,⟨hy,Hy⟩⟩
  simp only [Within,Box.sub,zero_mul,add_zero,one_mul,Nat.cast_add,Set.mem_Ico]
  rcases lt_or_ge x ((b.x:ℝ) + ↑(b.d/2)) with h₁|h₁ <;>
    rcases lt_or_ge y ((b.y:ℝ) + ↑(b.d/2)) with h₂|h₂
  · exact .inl ⟨⟨hx,h₁⟩,⟨hy,h₂⟩⟩
  · exact .inr (.inl ⟨⟨hx,h₁⟩,⟨h₂,by linarith⟩⟩)
  · exact .inr (.inr (.inl ⟨⟨h₁,by linarith⟩,⟨hy,h₂⟩⟩))
  · exact .inr (.inr (.inr ⟨⟨h₁,by linarith⟩,⟨h₂,by linarith⟩⟩))

def px (b : Box) (w : W) : ℝ := b.x + wx w * b.d
def py (b : Box) (w : W) : ℝ := b.y + wy w * b.d
@[simp] theorem X_root (b : Box) (q : Quad) (w : W) : X (root b q) w = px b w := by
  simp [X,root,px]
@[simp] theorem Y_root (b : Box) (q : Quad) (w : W) : Y (root b q) w = py b w := by
  simp [Y,root,py]

def TriW (w : W) := w.coeff 1 = 0 ∨ w.coeff 2 = 0

def bary (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) : W where
  coeff := ![1-max x y, x-min x y, y-min x y, min x y]
  nonneg i := by
    fin_cases i <;> simp
    · exact ⟨hx.2,hy.2⟩
    · exact ⟨hx.1,hy.1⟩
  total := by
    simp [Fin.sum_univ_four]
    linarith [min_add_max x y]

theorem bary_tri (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    TriW (bary x y hx hy) := by
  rcases le_total x y with h|h
  · left; simp [bary,min_eq_left h]
  · right; simp [bary,min_eq_right h]

theorem Within.weights {b : Box} {x y : ℝ} (h : Within b x y) (hd : 0 < b.d) :
    ∃ w : W, TriW w ∧ px b w = x ∧ py b w = y := by
  have hd' : (0:ℝ) < b.d := by exact_mod_cast hd
  have hx : (x-b.x)/b.d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h.1.1) hd'.le, (div_le_one hd').mpr (by linarith [h.1.2])⟩
  have hy : (y-b.y)/b.d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h.2.1) hd'.le, (div_le_one hd').mpr (by linarith [h.2.2])⟩
  refine ⟨_,bary_tri _ _ hx hy,?_,?_⟩ <;>
    simp [px,py,wx,wy,bary,div_mul_cancel₀ _ hd'.ne']

def lin4 (w : W) (a b c d : ℝ) := w.coeff 0*a + w.coeff 1*b + w.coeff 2*c + w.coeff 3*d

theorem lin_min (w : W) (ht : TriW w) (x y d : ℝ) (hd : 0 ≤ d)
    (h : x = y ∨ x+d ≤ y ∨ y+d ≤ x) :
    lin4 w (min x y) (min (x+d) y) (min x (y+d)) (min (x+d) (y+d)) =
      min (x+wx w*d) (y+wy w*d) := by
  have hx : wx w ≤ 1 := by unfold wx; linarith [w.nonneg 0,w.nonneg 2,w0 w]
  have hy : wy w ≤ 1 := by unfold wy; linarith [w.nonneg 0,w.nonneg 1,w0 w]
  have hx' := mul_nonneg (add_nonneg (w.nonneg 1) (w.nonneg 3)) hd
  have hy' := mul_nonneg (add_nonneg (w.nonneg 2) (w.nonneg 3)) hd
  have hx'' := mul_le_of_le_one_left hd hx
  have hy'' := mul_le_of_le_one_left hd hy
  unfold wx wy at *
  unfold lin4
  rcases h with rfl|h|h
  · rw [min_self,min_eq_right (by linarith),min_eq_left (by linarith),min_self,w0 w]
    rcases ht with ht|ht
    · rw [min_eq_left (by linarith [mul_nonneg (w.nonneg 2) hd,congrArg (· * d) ht]),ht]; ring
    · rw [min_eq_right (by linarith [mul_nonneg (w.nonneg 1) hd,congrArg (· * d) ht]),ht]; ring
  · rw [min_eq_left (by linarith),min_eq_left h,min_eq_left (by linarith),
      min_eq_left (by linarith),min_eq_left (by linarith),w0 w]; ring
  · rw [min_eq_right (by linarith),min_eq_right (by linarith),min_eq_right h,
      min_eq_right (by linarith),min_eq_right (by linarith),w0 w]; ring

end Wavefront.Prellberg.Check

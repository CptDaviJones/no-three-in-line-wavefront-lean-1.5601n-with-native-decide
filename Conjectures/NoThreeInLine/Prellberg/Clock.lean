import Conjectures.NoThreeInLine.Prellberg.Geometry

/-! A clock in fixed units. Its vertex secants give lower times for donors,
and its supporting planes give a moving upper time for the root. -/
noncomputable section
namespace Wavefront.Prellberg.Check
open Vertex

def rinterp (q : Quad) (x y : ℝ) : ℝ :=
  (q.a:ℝ)*A + (q.b-(q.a:ℝ))*x + (q.c-(q.a:ℝ))*y +
    ((q.a:ℝ)+q.d-q.b-q.c)*min x y
def warp (c : Cell) (x y : ℝ) : ℝ :=
  rinterp c.φ (x-↑(c.i*A)) (y-↑(c.j*A))
def rad (x : ℝ) := Real.sqrt (30517578125*x)
def clock (c : Cell) (x y : ℝ) := (rad x + rad y + warp c x y / A) / 256

theorem phi_cast (c : Cell) (x y : ℕ) : (phi c x y : ℝ) = warp c x y := by
  simp [phi,interp,warp,rinterp]

def cx (b : Box) : Fin 4 → ℕ := ![b.x, b.x+b.d, b.x, b.x+b.d]
def cy (b : Box) : Fin 4 → ℕ := ![b.y, b.y, b.y+b.d, b.y+b.d]

theorem tab_at (b : Box) (f : ℕ → ℕ → ℤ) (i : Fin 4) :
    (Quad.tab (fun u v => f (b.x+u*b.d) (b.y+v*b.d))).atV i = f (cx b i) (cy b i) := by
  fin_cases i <;> simp [Quad.tab,Quad.atV,cx,cy]

theorem cx_avg (b : Box) (w : W) : w.avg (fun i => (cx b i:ℝ)) = px b w := by
  simp [Weights.avg,Fin.sum_univ_four,cx,px,wx,w0 w]
  ring
theorem cy_avg (b : Box) (w : W) : w.avg (fun i => (cy b i:ℝ)) = py b w := by
  simp [Weights.avg,Fin.sum_univ_four,cy,py,wy,w0 w]
  ring

theorem lin_interp (q : Quad) (w : W) (ht : TriW w) (x y d : ℝ) (hd : 0 ≤ d)
    (h : x = y ∨ x+d ≤ y ∨ y+d ≤ x) :
    lin4 w (rinterp q x y) (rinterp q (x+d) y) (rinterp q x (y+d)) (rinterp q (x+d) (y+d)) =
      rinterp q (x+wx w*d) (y+wy w*d) := by
  unfold rinterp
  rw [← lin_min w ht x y d hd h]
  unfold lin4 wx wy
  rw [w0 w]
  ring

theorem warp_avg {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b k) {w : W} (ht : TriW w) :
    w.avg (fun i => warp c (cx b i) (cy b i)) = warp c (px b w) (py b w) := by
  let x := (b.x:ℝ) - ↑(c.i*A)
  let y := (b.y:ℝ) - ↑(c.j*A)
  have he : x = y ∨ x+b.d ≤ y ∨ y+b.d ≤ x := by
    rcases h.diag with ha|ha|ha
    · have ha' : (b.x:ℝ)+↑(c.j*A) = (b.y:ℝ)+↑(c.i*A) := by exact_mod_cast ha
      left; dsimp [x,y]; linarith
    · have ha' : (b.x:ℝ)+↑(c.j*A)+b.d ≤ (b.y:ℝ)+↑(c.i*A) := by exact_mod_cast ha
      right;left; dsimp [x,y];linarith
    · have ha' : (b.y:ℝ)+↑(c.i*A)+b.d ≤ (b.x:ℝ)+↑(c.j*A) := by exact_mod_cast ha
      right;right; dsimp [x,y];linarith
  have he' := lin_interp c.φ w ht x y b.d (by positivity) he
  simpa [Weights.avg,Fin.sum_univ_four,cx,cy,warp,px,py,lin4,x,y,add_sub_right_comm] using he'

theorem floor_le (a b : ℤ) (hb : 0 < b) : ((a/b:ℤ):ℝ) ≤ a/(b:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem le_ceil (a b : ℤ) (hb : 0 < b) : a/(b:ℝ) ≤ (ceilQ a b:ℝ) := by
  simpa [ceilQ,neg_div] using neg_le_neg (floor_le (-a) b hb)

theorem sqrt_lo (x : ℕ) : (loSqrt x:ℝ) ≤ rad x := by
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  exact_mod_cast Nat.sqrt_le (30517578125*x)

theorem lower_le (c : Cell) (x y : ℕ) : (lower c x y:ℝ) ≤ clock c x y := by
  apply (floor_le _ 256 (by decide)).trans
  have ht := floor_le (phi c x y) A (by decide)
  rw [phi_cast,Int.cast_natCast] at ht
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_ofNat,clock]
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add (sqrt_lo x) (sqrt_lo y)) ht)
    (by norm_num)

theorem rad_avg (w : W) (f : Fin 4 → ℕ) :
    w.avg (fun i => rad (f i)) ≤ rad (w.avg fun i => (f i:ℝ)) := by
  have h := w.concave (v := fun i => 30517578125*(f i:ℝ)) Real.strictConcaveOn_sqrt.concaveOn
    (by intro i; change 0 ≤ 30517578125*(f i:ℝ); positivity)
  have he : w.point (fun i => 30517578125*(f i:ℝ)) =
      30517578125 * w.avg (fun i => (f i:ℝ)) := by
    rw [← w.mul]
    simp [Weights.point,Weights.avg]
  rw [he] at h
  exact h

theorem avg_div (w : W) (f : Fin 4 → ℝ) (z : ℝ) :
    w.avg (fun i => f i / z) = w.avg f / z := by
  simp only [div_eq_inv_mul,w.mul]

theorem nodes_le {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b k) {w : W} (ht : TriW w) :
    bl w (nodes c b) ≤ clock c (px b w) (py b w) := by
  unfold bl
  refine (w.mono (v:=fun i => clock c (cx b i) (cy b i)) (fun i => ?_)).trans ?_
  · rw [nodes,tab_at]
    exact lower_le _ _ _
  rw [clock]
  simp only [clock,avg_div,w.add,warp_avg h ht]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add_left
  rw [← cx_avg,← cy_avg]
  exact add_le_add (rad_avg w (cx b)) (rad_avg w (cy b))


def tangentAt (m : ℕ) (x : ℝ) :=
  Warped.tangent (↑(max 1 (loSqrt m)) : ℝ) (30517578125*x)

theorem rad_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : rad x ≤ tangentAt m x := by
  apply Warped.sqrt_le_tangent (by positivity)
  exact_mod_cast (show (0:ℕ) < max 1 (loSqrt m) by omega)

theorem tangent_upper (x m : ℕ) : tangentAt m x ≤ (upperSqrt x m:ℝ) := by
  let u := max 1 (loSqrt m)
  have hu : 0 < u := by dsimp [u];omega
  have he : 0 < 2*(P:ℤ)*u := by unfold P;positivity
  apply le_trans _ (le_ceil _ _ he)
  change Warped.tangent (u:ℝ) _ ≤ (((S:ℤ)*S*x + (P:ℤ)*u*u : ℤ):ℝ) / ↑(2*(P:ℤ)*u)
  simp only [Warped.tangent,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,P,S]
  norm_num
  apply le_of_eq
  field_simp
  ring

theorem deadline_upper (c : Cell) (b : Box) (i : Fin 4) :
    (tangentAt (b.x+b.d/2) (cx b i) + tangentAt (b.y+b.d/2) (cy b i) +
      warp c (cx b i) (cy b i) / A) / 256 ≤ ((deadlines c b).atV i : ℝ) := by
  let f := fun x y => ceilQ (upperSqrt x (b.x+b.d/2) + upperSqrt y (b.y+b.d/2) +
      ceilQ (phi c x y) A) 256
  rw [deadlines,tab_at b f]
  unfold f
  apply le_trans _ (le_ceil _ 256 (by decide))
  simp only [Int.cast_add,Int.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add (add_le_add (tangent_upper _ _) (tangent_upper _ _))
  simpa only [phi_cast,Int.cast_natCast] using le_ceil (phi c (cx b i) (cy b i)) A (by decide)

theorem avg_tangent (w : W) (m : ℕ) (f : Fin 4 → ℕ) :
    w.avg (fun i => tangentAt m (f i)) = tangentAt m (w.avg fun i => (f i:ℝ)) := by
  simp only [tangentAt,Warped.tangent,avg_div,w.add,w.const,w.mul]

theorem le_deadlines {c : Cell} {b : Box} {k : ℕ} (h : Aligned c b k) {w : W} (ht : TriW w) :
    clock c (px b w) (py b w) ≤ bl w (deadlines c b) := by
  apply le_trans _ (w.mono (deadline_upper c b))
  simp only [avg_div,w.add,warp_avg h ht,avg_tangent,cx_avg,cy_avg]
  have hx : 0 ≤ px b w :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg (w.nonneg 1) (w.nonneg 3)) (by positivity))
  have hy : 0 ≤ py b w :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg (w.nonneg 2) (w.nonneg 3)) (by positivity))
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add (rad_le _ hx) (rad_le _ hy)) le_rfl)
    (by norm_num)

end Wavefront.Prellberg.Check

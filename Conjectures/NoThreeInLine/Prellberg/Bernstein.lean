import Conjectures.NoThreeInLine.Prellberg.Plan
import Conjectures.NoThreeInLine.MovingDeadline
import Mathlib

/-! Quadratic positivity for the two integer endpoint majorants.
An endpoint denominator may be zero, since bins are used on their interiors. -/
namespace Wavefront.Prellberg.Check

def mix (t a b : ℝ) : ℝ := (1-t)*a + t*b

theorem mix_mono {t a b c d : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

@[simp] theorem mix_same (t a : ℝ) : mix t a a = a := by unfold mix; ring

theorem mix_pos {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < mix t a b := by
  unfold mix
  rcases ha.eq_or_lt with he | he
  · rw [← he,zero_add] at h
    rw [← he,mul_zero,zero_add]
    exact mul_pos ht.1 h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) he) (mul_nonneg ht.1.le hb)

theorem bernstein {x y a b z t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h₁ : z ≤ x*a) (h₂ : z ≤ y*b) (h₃ : 2*z ≤ x*b+y*a) :
    z ≤ mix t x y * mix t a b := by
  have ht' := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  unfold mix
  linear_combination (1-t)^2 * h₁ + t^2 * h₂ + (t*(1-t)) * h₃

theorem cdiv (u a : Nat) (ha : 0 < a) : u ≤ (u+a-1)/a*a := by
  have h := Nat.mod_add_div (u+a-1) a
  have h' := Nat.mod_lt (u+a-1) ha
  rw [Nat.mul_comm _ a]
  omega

theorem cross_pos {a b u x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : u ≤ x*a) (hy : u ≤ y*b) :
    2*(u:ℤ) ≤ (x:ℤ)*b + (y:ℤ)*a := by
  have ax : (u:ℤ) ≤ x*(a:ℤ) := by exact_mod_cast hx
  have ay : (u:ℤ) ≤ y*(b:ℤ) := by exact_mod_cast hy
  have hz : (0:ℤ) < a*b := by positivity
  apply le_of_mul_le_mul_right _ hz
  have hv := mul_nonneg (Int.natCast_nonneg u) (sq_nonneg ((a:ℤ)-b))
  linear_combination (b:ℤ)^2 * ax + (a:ℤ)^2 * ay + hv

theorem up_bounds (z : ℤ) (n a b : ℕ) (h : 0 < a+b)
    (hs : a = 0 ∨ b = 0 → z ≤ 0) :
    let q := up z n a b
    z*n ≤ q.l*a ∧ z*n ≤ q.r*b ∧ 2*(z*(n:ℤ)) ≤ q.l*b+q.r*a := by
  let v := z.natAbs*n
  simp only [up, Bool.or_eq_true,beq_iff_eq]
  by_cases hab : a = 0 ∨ b = 0
  · simp only [ite_eq_left hab]
    have hv : z*(n:ℤ) = -(v:ℤ) := by
      dsimp [v]
      rw [Int.natCast_natAbs,abs_of_nonpos (hs hab)]
      ring
    let d := v/(a+b)
    have hd : (d:ℤ)*(a+b : ℤ) ≤ v := by
      exact_mod_cast (Nat.div_mul_le_self v (a+b))
    change z*(n:ℤ) ≤ -(d:ℤ)*a ∧ z*(n:ℤ) ≤ -(d:ℤ)*b ∧
        2*(z*(n:ℤ)) ≤ -(d:ℤ)*b + -(d:ℤ)*a
    rw [hv]
    have ha : 0 ≤ (d:ℤ)*a := by positivity
    have hb : 0 ≤ (d:ℤ)*b := by positivity
    constructor
    · linarith
    constructor <;> linarith
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  simp only [ite_eq_right hab]
  by_cases hz : 0 ≤ z
  · simp only [ite_eq_left hz]
    have hv : z*(n:ℤ) = (v:ℤ) := by
      dsimp [v]
      rw [Int.natCast_natAbs,abs_of_nonneg hz]
    rw [hv]
    exact ⟨by exact_mod_cast cdiv v a ha,by exact_mod_cast cdiv v b hb,
      cross_pos ha hb (cdiv v a ha) (cdiv v b hb)⟩
  simp only [ite_eq_right hz]
  let l := v/a
  let r := v/b
  let e := (l*b+r*a-2*v+(a+b)-1)/(a+b)
  have he := cdiv (l*b+r*a-2*v) (a+b) h
  have he' : l*b+r*a ≤ 2*v+e*(a+b) := by dsimp [e];omega
  have he'' : (l:ℤ)*b+r*(a:ℤ) ≤ 2*(v:ℤ)+e*((a:ℤ)+b) := by exact_mod_cast he'
  have hv : z*(n:ℤ) = -(v:ℤ) := by
    dsimp [v]
    rw [Int.natCast_natAbs,abs_of_nonpos (by omega : z ≤ 0)]
    ring
  have hl : (l:ℤ)*a ≤ v := by exact_mod_cast Nat.div_mul_le_self v a
  have hr : (r:ℤ)*b ≤ v := by exact_mod_cast Nat.div_mul_le_self v b
  change z*(n:ℤ) ≤ ((e:ℤ)-l)*a ∧ z*(n:ℤ) ≤ ((e:ℤ)-r)*b ∧
      2*(z*(n:ℤ)) ≤ ((e:ℤ)-l)*b + ((e:ℤ)-r)*a
  rw [hv]
  exact ⟨by linarith only [hl,show 0 ≤ (e:ℤ)*a by positivity],
    by linarith only [hr,show 0 ≤ (e:ℤ)*b by positivity],by linarith only [he'']⟩

theorem up_sound (z : ℤ) (n a b : ℕ) (h : 0 < a+b) (hs : a = 0 ∨ b = 0 → z ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (z:ℝ)*n ≤ mix t (up z n a b).l (up z n a b).r * mix t a b := by
  obtain ⟨hl,hr,hc⟩ := up_bounds z n a b h hs
  apply bernstein ht
  · exact_mod_cast hl
  · exact_mod_cast hr
  · exact_mod_cast hc

end Wavefront.Prellberg.Check

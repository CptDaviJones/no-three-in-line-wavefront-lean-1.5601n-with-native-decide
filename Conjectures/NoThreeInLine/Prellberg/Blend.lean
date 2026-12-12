import Conjectures.NoThreeInLine.Prellberg.Bernstein

/-! Evaluation of a certificate in the same four weights for every direction. -/
noncomputable section
namespace Wavefront.Prellberg.Check
open Vertex
abbrev W := Weights (Fin 4)

def Quad.atV (q : Quad) : Fin 4 → ℤ := ![q.a, q.b, q.c, q.d]

@[simp] theorem Quad.at_fill (a : ℤ) (i : Fin 4) : (Quad.fill a).atV i = a := by
  fin_cases i <;> rfl
@[simp] theorem Quad.at_add (q p : Quad) (i : Fin 4) :
    (q.add p).atV i = q.atV i + p.atV i := by fin_cases i <;> rfl
@[simp] theorem Quad.at_map (q : Quad) (f : ℤ → ℤ) (i : Fin 4) :
    (q.map f).atV i = f (q.atV i) := by fin_cases i <;> rfl
theorem Quad.le_peak (q : Quad) (i : Fin 4) : q.atV i ≤ q.peak := by
  fin_cases i <;> simp [atV,peak]
theorem Quad.bot_le (q : Quad) (i : Fin 4) : q.bot ≤ q.atV i := by
  fin_cases i <;> simp [atV,bot]

def bl (w : W) (q : Quad) := w.avg (fun i => (q.atV i : ℝ))
def ev (w : W) (t : ℝ) (e : Ends) := mix t (bl w e.l) (bl w e.r)

theorem bl_expr (w : W) (q : Quad) :
    bl w q = w.coeff 0*q.a + w.coeff 1*q.b + w.coeff 2*q.c + w.coeff 3*q.d := by
  simp [bl, Weights.avg, Fin.sum_univ_succ,Quad.atV,add_assoc]

theorem w0 (w : W) : w.coeff 0 = 1 - w.coeff 1 - w.coeff 2 - w.coeff 3 := by
  have h := w.total
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty, Finset.sum_empty,Fin.succ_zero_eq_one] at h
  norm_num at h
  linarith

theorem bl_le (w : W) (q : Quad) : bl w q ≤ q.peak :=
  w.le_const fun i => Int.cast_le.mpr (q.le_peak i)
theorem le_bl (w : W) (q : Quad) : (q.bot:ℝ) ≤ bl w q :=
  (w.const (q.bot:ℝ)).symm.le.trans (w.mono fun i => Int.cast_le.mpr (q.bot_le i))

@[simp] theorem bl_fill (w : W) (a : ℤ) : bl w (Quad.fill a) = a := by simp [bl]
@[simp] theorem bl_add (w : W) (q p : Quad) : bl w (q.add p) = bl w q + bl w p := by
  simp [bl,w.add]
@[simp] theorem bl_mul (w : W) (a : ℤ) (q : Quad) : bl w (q.map (a*·)) = a * bl w q := by
  simp [bl,w.mul]
@[simp] theorem ev_const (w : W) (t : ℝ) (a : ℤ) : ev w t (constEnds a) = a := by
  simp [ev,constEnds]
@[simp] theorem ev_add (w : W) (t : ℝ) (e f : Ends) : ev w t (e.add f) = ev w t e + ev w t f := by
  simp [ev,Ends.add,mix]
  ring
@[simp] theorem ev_mul (w : W) (t : ℝ) (a : ℤ) (e : Ends) :
    ev w t (e.map (a*·)) = a * ev w t e := by
  simp [ev,Ends.map,mix]
  ring

theorem ev_avg (w : W) (t : ℝ) (e : Ends) :
    ev w t e = w.avg (fun i => mix t (e.l.atV i) (e.r.atV i)) := by
  simp only [ev,bl,mix,w.add,w.mul]

theorem ev_max (w : W) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (a : ℤ) (e : Ends) :
    max (a:ℝ) (ev w t e) ≤ ev w t (e.map (max a)) := by
  simp only [ev_avg,Ends.map, Quad.at_map,Int.cast_max]
  apply max_le
  · refine (w.const (a:ℝ)).symm.le.trans (w.mono fun i => ?_)
    exact (mix_same t a).symm.le.trans (mix_mono ht (le_max_left _ _) (le_max_left _ _))
  · exact w.mono fun i => mix_mono ht (le_max_right _ _) (le_max_right _ _)

theorem up4_sound (w : W) (z : Quad) (n a b : ℕ) (h : 0 < a+b)
    (hs : a = 0 ∨ b = 0 → z.peak ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    bl w z * n ≤ ev w t (up4 z n a b) * mix t a b := by
  rw [ev_avg,mul_comm,mul_comm _ (mix t _ _), bl,← w.mul,← w.mul]
  apply w.mono
  intro i
  rw [mul_comm,mul_comm (mix t (a:ℝ) _)]
  have hi := up_sound (z.atV i) n a b h (fun H => (z.le_peak i).trans (hs H)) ht
  fin_cases i <;> exact hi

def wx (w : W) := w.coeff 1 + w.coeff 3
def wy (w : W) := w.coeff 2 + w.coeff 3
def X (p : Root) (w : W) : ℝ := p.x + wx w * p.d
def Y (p : Root) (w : W) : ℝ := p.y + wy w * p.d
def τ (p : Root) (w : W) : ℝ := bl w p.tau

def flipW (w : W) : W where
  coeff := ![w.coeff 0,w.coeff 2,w.coeff 1,w.coeff 3]
  nonneg i := by fin_cases i <;> exact w.nonneg _
  total := by simp [Fin.sum_univ_succ]; linarith [w0 w]

@[simp] theorem bl_flip (p : Quad) (w : W) : bl (flipW w) p.swap = bl w p := by
  simp [bl_expr,flipW,Quad.swap]
  ring
@[simp] theorem X_flip (p : Root) (w : W) : X p.swap (flipW w) = Y p w := by rfl
@[simp] theorem Y_flip (p : Root) (w : W) : Y p.swap (flipW w) = X p w := by rfl
@[simp] theorem τ_flip (p : Root) (w : W) : τ p.swap (flipW w) = τ p w := bl_flip _ _

theorem X_range (p : Root) (w : W) (hd : 0 ≤ p.d) :
    (p.x:ℝ) ≤ X p w ∧ X p w ≤ p.x+(p.d:ℝ) := by
  have hw : wx w ≤ 1 := by unfold wx; linarith [w0 w,w.nonneg 0,w.nonneg 2]
  have h : (0:ℝ) ≤ p.d := by exact_mod_cast hd
  exact ⟨le_add_of_nonneg_right (mul_nonneg (add_nonneg (w.nonneg 1) (w.nonneg 3)) h),
    add_le_add le_rfl (mul_le_of_le_one_left h hw)⟩
theorem Y_range (p : Root) (w : W) (hd : 0 ≤ p.d) :
    (p.y:ℝ) ≤ Y p w ∧ Y p w ≤ p.y+(p.d:ℝ) := by
  exact X_range p.swap (flipW w) hd

/-- An open slope bin, in one of the four oriented charts. -/
structure Dir where
  neg : Bool
  n : ℕ
  k : ℕ
  t : ℝ
  hk : k < n
  ht : t ∈ Set.Ioo (0:ℝ) 1

namespace Dir
variable (v : Dir)
def u := v.k + v.t
def s : ℝ := slope v.neg
def m := v.u / v.n
theorem hc : v.t ∈ Set.Icc (0:ℝ) 1 := ⟨v.ht.1.le,v.ht.2.le⟩
theorem hn : (0:ℝ) < v.n := by exact_mod_cast Nat.zero_lt_of_lt v.hk
theorem hu : 0 < v.u := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) v.ht.1
theorem hm : 0 < v.m := div_pos v.hu v.hn
theorem hu_lt : v.u < v.n := by
  have h : (v.k:ℝ)+1 ≤ v.n := by exact_mod_cast v.hk
  exact lt_of_lt_of_le (add_lt_add_right v.ht.2 _) h
theorem hm_lt : v.m < 1 := (div_lt_one v.hn).mpr v.hu_lt
theorem mn : v.m * v.n = v.u := div_mul_cancel₀ _ v.hn.ne'
theorem ss : v.s * v.s = 1 := by unfold s slope; split <;> norm_num
theorem sg {x : ℝ} : v.s * (v.s * x) = x := by rw [← mul_assoc,v.ss,one_mul]
end Dir

end Wavefront.Prellberg.Check

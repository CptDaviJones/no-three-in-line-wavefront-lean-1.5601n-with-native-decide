import Conjectures.NoThreeInLine.Prellberg.Buffer

/-! The prefix scan really sums the two squares of the final bin endpoints. -/
noncomputable section
namespace Wavefront.Prellberg.Check
open Finset

theorem bufInd {motive : Buf → Prop} (a : Buf) (nil : motive #[])
    (step : ∀ a x, motive a → motive (a.push x)) : motive a := by
  rcases a with ⟨l⟩
  induction l using List.reverseRecOn with
  | nil => exact nil
  | append_singleton l x ih =>
    have he : (Array.mk l).push x = Array.mk (l ++ [x]) := by
      apply Array.ext'
      simp
    rw [← he]
    exact step ⟨l⟩ x ih

theorem push_prev (a : Buf) (x : Entry) (i : ℕ) (hi : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega),getElem!_pos a i hi,Array.getElem_push_lt hi]

theorem push_last (a : Buf) (x : Entry) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp),Array.getElem_push_eq]

theorem offset_push (a : Buf) (x : Entry) {m : ℕ} (hm : m ≤ a.size) :
    offsetAt (a.push x) m = offsetAt a m := by
  apply sum_congr rfl
  intro i hi
  rw [push_prev a x i ((mem_range.mp hi).trans_le hm)]

theorem offset_end (a : Buf) (x : Entry) :
    offsetAt (a.push x) (a.size+1) = offsetAt a a.size + x.delta := by
  unfold offsetAt
  rw [sum_range_succ,push_last]
  exact congrArg (· + x.delta) (offset_push a x le_rfl)

theorem scan_shift (a : Buf) : (scan a).shift = offsetAt a a.size := by
  induction a using bufInd with
  | nil => simp [scan,offsetAt]
  | step a x ih =>
    rw [Array.size_push,offset_end,← ih]
    unfold scan
    rw [Array.foldl_push]
    rfl

theorem paid_prev (a : Buf) (x : Entry) (i : ℕ) (hi : i < a.size) :
    paid (a.push x) i = paid a i := by
  unfold paid
  rw [push_prev a x i hi,offset_push a x hi]

def parts (e : Ends) (i : Fin 4) : ℝ := sq (e.l.atV i) + (sq (e.r.atV i) : ℝ)

theorem update_value (t : Tot) (x : Entry) (i : Fin 4) :
    ((update t x).value.atV i:ℝ) = t.value.atV i +
      parts (x.vals.add (constEnds (t.shift+x.delta))) i := by
  fin_cases i <;> simp [update,Tot.value,Quad.atV,parts,Ends.add,constEnds,
    Quad.add,Quad.zip,Quad.fill]

theorem scan_sum (a : Buf) (i : Fin 4) :
    ((scan a).value.atV i : ℝ) = ∑ k ∈ range a.size, parts (paid a k) i := by
  induction a using bufInd with
  | nil =>
    rw [Array.size_empty,range_zero,sum_empty]
    fin_cases i <;> simp [scan,Tot.value,Quad.atV]
  | step a x ih =>
    rw [Array.size_push,sum_range_succ,show scan (a.push x) = update (scan a) x by
      exact Array.foldl_push,update_value,ih,scan_shift]
    congr 1
    · apply sum_congr rfl
      intro k hk
      rw [paid_prev a x k (mem_range.mp hk)]
    · rw [paid,push_last,offset_end]

theorem chart_sum (p : Root) (neg : Bool) (n : ℕ) (s : List Atom) (i : Fin 4) :
    ((chart p neg n s).atV i : ℝ) =
      ∑ k ∈ range n, parts (paid (accumulate p neg n s) k) i := by
  rw [chart,scan_sum,size_acc]

theorem sq_bound (z : ℤ) : (z:ℝ)^2 ≤ 128^2 * (sq z:ℝ) := by
  let c := (z.natAbs+127)/128
  have hc : z.natAbs ≤ 128*c := by dsimp [c]; omega
  have h : |(z:ℝ)| ≤ 128*(c:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hc
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,pow_two (c:ℝ)] at h'
  simpa only [sq,Nat.cast_mul,c] using h'

def partsAt (e : Ends) (i : Fin 4) (t : ℝ) : ℝ := mix t (sq (e.l.atV i)) (sq (e.r.atV i))

theorem parts_nonneg (e : Ends) (i : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ partsAt e i t :=
  (mix_same t 0).symm.le.trans (mix_mono ht (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem square_mix (x y : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mix t x y ^ 2 ≤ mix t (x^2) (y^2) := by
  unfold mix
  linear_combination mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (x-y))

theorem square_ev (w : W) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (e : Ends) :
    ev w t e ^ 2 ≤ 128^2 * w.avg (fun i => partsAt e i t) := by
  rw [ev_avg,← w.mul]
  apply le_trans (w.jensen_square _)
  apply w.mono
  intro i
  apply le_trans (square_mix _ _ ht)
  apply le_trans (mix_mono ht (sq_bound _) (sq_bound _))
  simp only [partsAt,mix]
  exact le_of_eq (by ring)

end Wavefront.Prellberg.Check

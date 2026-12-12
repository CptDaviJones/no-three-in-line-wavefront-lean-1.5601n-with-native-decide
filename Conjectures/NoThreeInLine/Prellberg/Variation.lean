import Conjectures.NoThreeInLine.Prellberg.Scan
import Conjectures.NoThreeInLine.Prellberg.Mass

/-! Bounded-variation majorants. Isolated rational bin boundaries get
an independent coarse bound, with exactly zero cost in the integral. -/
noncomputable section
namespace Wavefront.Prellberg.Check
open Set MeasureTheory

def BV (f : ℝ → ℝ) := BoundedVariationOn f (Icc 0 1)

namespace BV
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : BV (fun _ => a) :=
  (monotone_const.monotoneOn _).boundedVariationOn (C:=|a|) fun _ _ => le_rfl

theorem id : BV (fun x => x) := BoundedVariationOn.id_Icc _ _

theorem add (hf : BV f) (hg : BV g) : BV (fun x => f x + g x) := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf,hg⟩) ?_
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  apply le_trans (Finset.sum_le_sum (fun i _ => edist_add_add_le _ _ _ _))
  rw [Finset.sum_add_distrib]
  exact add_le_add (eVariationOn.sum_le hu hs) (eVariationOn.sum_le hu hs)

theorem mul (hf : BV f) (hg : BV g) : BV (fun x => f x * g x) :=
  BoundedVariationOn.mul hf hg

theorem sub (hf : BV f) (hg : BV g) : BV (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem div (hf : BV f) (a : ℝ) : BV (fun x => f x / a) := by
  simpa only [div_eq_mul_inv] using hf.mul (const a⁻¹)

theorem sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ) (h : ∀ i ∈ s, BV (u i)) :
    BV (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem lower (a : ℝ) : BV (fun x => if a ≤ x then 1 else 0) := by
  have hm : Monotone (fun x : ℝ => if a ≤ x then (1:ℝ) else 0) := by
    intro x y h
    dsimp only
    split_ifs <;> linarith
  exact (hm.monotoneOn _).boundedVariationOn (C:=1) (by intro x _;split <;> norm_num)

theorem upper (b : ℝ) : BV (fun x => if b < x then 1 else 0) := by
  have hm : Monotone (fun x : ℝ => if b < x then (1:ℝ) else 0) := by
    intro x y h
    dsimp only
    split_ifs <;> linarith
  exact (hm.monotoneOn _).boundedVariationOn (C:=1) (by intro x _;split <;> norm_num)

theorem restrict (hf : BV f) {a b : ℝ} (h : a ≤ b) : BV ((Icc a b).indicator f) := by
  have he : (Icc a b).indicator f =
      fun x => ((if a ≤ x then 1 else 0)-(if b < x then 1 else 0))*f x := by
    ext x
    simp only [indicator,mem_Icc]
    split_ifs <;> first | ring1 | grind
  rw [he]
  exact ((lower a).sub (upper b)).mul hf

theorem integrable (hf : BV f) : IntervalIntegrable f volume 0 1 :=
  BoundedVariationOn.intervalIntegrable hf (by simp [uIcc_of_le])

end BV

theorem restrict_integral {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..1, (Icc a b).indicator f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Icc,Set.inter_eq_right.mpr (Icc_subset_Icc ha hb),
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le h]

theorem mix_integral (x y : ℝ) :
    (∫ t in (0:ℝ)..1, mix t x y) = (x+y)/2 := by
  have he : (fun t => mix t x y) = fun t => x + (y-x)*t := by ext;unfold mix;ring
  rw [he,intervalIntegral.integral_add (BV.const x).integrable ((BV.const (y-x)).mul BV.id).integrable,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
  ring

theorem bin_integral {n : ℝ} (hn : 0 < n) (k x y : ℝ) :
    (∫ z in (k/n)..((k+1)/n), mix (n*z-k) x y) = (x+y)/(2*n) := by
  rw [intervalIntegral.integral_comp_mul_left (fun u => mix (u-k) x y) hn.ne',
    mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hn.ne',
    intervalIntegral.integral_comp_sub_right (fun u => mix u x y),sub_self,add_sub_cancel_left,
    mix_integral,smul_eq_mul]
  field_simp


def stripe (n k : ℕ) (e : Ends) (i : Fin 4) :=
  (Icc ((k:ℝ)/n) (((k:ℝ)+1)/n)).indicator (fun z => partsAt e i ((n:ℝ)*z-k))
def spike (n k : ℕ) :=
  (Icc ((k:ℝ)/n) ((k:ℝ)/n)).indicator (fun _ => (200:ℝ))

def envelope (n : ℕ) (a : Buf) (i : Fin 4) (x : ℝ) :=
  scale^2 * (∑ k ∈ Finset.range n, stripe n k (paid a k) i x) / D^2 +
    ∑ k ∈ Finset.range (n+1), spike n k x

theorem stripe_bv (n k : ℕ) (e : Ends) (i : Fin 4) : BV (stripe n k e i) := by
  have ht := ((BV.const (n:ℝ)).mul BV.id).sub (BV.const k)
  apply BV.restrict _ (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  exact (((BV.const 1).sub ht).mul (BV.const _)).add (ht.mul (BV.const _))

theorem spike_bv (n k : ℕ) : BV (spike n k) := (BV.const 200).restrict le_rfl

theorem envelope_bv (n : ℕ) (a : Buf) (i : Fin 4) : BV (envelope n a i) :=
  (((BV.const (scale^2)).mul (BV.sum _ _ fun k _ => stripe_bv n k (paid a k) i)).div (D^2)).add
    (BV.sum _ _ fun k _ => spike_bv n k)

theorem stripe_integral {n k : ℕ} (hk : k < n) (e : Ends) (i : Fin 4) :
    (∫ x in (0:ℝ)..1, stripe n k e i x) = parts e i / (2*n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hb : ((k:ℝ)+1)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hk)
  rw [stripe,restrict_integral (by positivity) hb
    (div_le_div_of_nonneg_right (by linarith) hn.le)]
  exact bin_integral hn _ _ _

theorem spike_integral {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (∫ x in (0:ℝ)..1, spike n k x) = 0 := by
  have hb : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  rw [spike,restrict_integral (by positivity) hb le_rfl,intervalIntegral.integral_same]

theorem envelope_integral (p : Root) (neg : Bool) {n : ℕ} (hn : 0 < n)
    (s : List Atom) (i : Fin 4) :
    (∫ x in (0:ℝ)..1, envelope n (accumulate p neg n s) i x) =
      scale^2 * (chart p neg n s).atV i / (2*n*(D:ℝ)^2) := by
  let a := accumulate p neg n s
  have h₁ := BV.sum (Finset.range n) _ fun k _ => stripe_bv n k (paid a k) i
  have h₂ := BV.sum (Finset.range (n+1)) _ fun k _ => spike_bv n k
  unfold envelope
  rw [intervalIntegral.integral_add (((BV.const _).mul h₁).div _).integrable h₂.integrable,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => (stripe_bv n k (paid a k) i).integrable),
    intervalIntegral.integral_finsetSum (fun k _ => (spike_bv n k).integrable),chart_sum]
  have h₂' : (∑ k ∈ Finset.range (n+1), ∫ x in (0:ℝ)..1, spike n k x) = 0 :=
    Finset.sum_eq_zero fun k hk => spike_integral hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have h₁' : (∑ k ∈ Finset.range n, ∫ x in (0:ℝ)..1, stripe n k (paid a k) i x) =
      (∑ k ∈ Finset.range n, parts (paid a k) i) / (2*n) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk => stripe_integral (Finset.mem_range.mp hk) _ _
  rw [h₂',h₁']
  dsimp only [a]
  ring

theorem stripe_nn {n : ℕ} (hn : 0 < n) (k : ℕ) (e : Ends) (i : Fin 4) (x : ℝ) :
    0 ≤ stripe n k e i x := by
  apply Set.indicator_nonneg
  intro z hz
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ := (div_le_iff₀ hn').mp hz.1
  have h₂ := (le_div_iff₀ hn').mp hz.2
  exact parts_nonneg _ _ ⟨by linarith,by linarith⟩

theorem spike_nn (n k : ℕ) (x : ℝ) : 0 ≤ spike n k x := by
  apply Set.indicator_nonneg
  norm_num

theorem envelope_boundary {n : ℕ} (hn : 0 < n) (a : Buf) (i : Fin 4) {k : ℕ} (hk : k ≤ n) :
    200 ≤ envelope n a i ((k:ℝ)/n) := by
  unfold envelope
  apply le_add_of_nonneg_of_le
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ =>
      stripe_nn hn j _ _ _)) (sq_nonneg _)
  apply le_trans _ (Finset.single_le_sum (f:=fun j => spike n j ((k:ℝ)/n))
    (fun j _ => spike_nn _ _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  simp [spike]

theorem envelope_open (v : Dir) (a : Buf) (i : Fin 4) :
    scale^2 * partsAt (paid a v.k) i v.t / D^2 ≤ envelope v.n a i v.m := by
  have h₀ : v.m ∈ Icc ((v.k:ℝ)/v.n) (((v.k:ℝ)+1)/v.n) :=
    ⟨(div_le_div_iff_of_pos_right v.hn).mpr (le_add_of_nonneg_right v.ht.1.le),
     (div_le_div_iff_of_pos_right v.hn).mpr (add_le_add le_rfl v.ht.2.le)⟩
  unfold envelope
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun j _ => spike_nn _ _ _)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (Finset.single_le_sum (f:=fun j => stripe v.n j (paid a j) i v.m)
    (fun j _ => stripe_nn (Nat.zero_lt_of_lt v.hk) j _ _ _) (Finset.mem_range.mpr v.hk))
  rw [stripe,indicator_of_mem h₀,mul_comm (v.n:ℝ),v.mn,Dir.u,add_sub_cancel_left]

end Wavefront.Prellberg.Check

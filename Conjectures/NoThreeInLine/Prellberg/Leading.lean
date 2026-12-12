import Conjectures.NoThreeInLine.Prellberg.Variation
import Conjectures.NoThreeInLine.Prellberg.Grid

/-! A single direction. The square of the main term is bounded by the
common-weight average. The lattice error is kept outside that average. -/
noncomputable section
namespace Wavefront.Prellberg
open JointScan Check Finset

theorem locate {n : ℕ} (hn : 0 < n) (neg : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∃ j : ℕ, j ≤ n ∧ x = (j:ℝ)/n) ∨ ∃ v : Dir, v.neg = neg ∧ v.n = n ∧ v.m = x := by
  let j := ⌊(n:ℝ)*x⌋₊
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj : (j:ℝ) ≤ n*x := Nat.floor_le (mul_nonneg hn'.le hx.1)
  have he : (n:ℝ)*x ≤ n := mul_le_of_le_one_right hn'.le hx.2
  rcases hj.eq_or_lt with h|h
  · left
    exact ⟨j, Nat.floor_le_of_le he, (eq_div_iff hn'.ne').mpr (by linarith)⟩
  right
  have ht : (n:ℝ)*x-j ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith, by linarith [show (n:ℝ)*x < j+1 from Nat.lt_floor_add_one _]⟩
  have hj' : j < n := by exact_mod_cast h.trans_le he
  refine ⟨⟨neg,n,j,_,hj',ht⟩,rfl,rfl,?_⟩
  simp only [Dir.m,Dir.u,add_sub_cancel]
  field_simp

def mainPart (k : ℕ) (p : Point) (neg : Bool) (s : List Atom) (d b : ℕ) :=
  max 0 ((lineMass k p neg d b - remainder s / ((40*k : ℕ):ℝ))*d)

theorem mainPart_data {k : ℕ} (hk : 0 < k) (p : Point) (neg : Bool) (s : List Atom)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ 40*k) (b : ℕ) :
    0 ≤ lineMass k p neg d b ∧ 0 ≤ mainPart k p neg s d b ∧ mainPart k p neg s d b ≤ 12 ∧
    lineMass k p neg d b ≤ mainPart k p neg s d b / d + remainder s / ((40*k:ℕ):ℝ) := by
  refine ⟨lineMass_nonneg ..,le_max_left ..,max_le (by norm_num) ?_,?_⟩
  · apply le_trans _ (coarse hk p neg hd hd' b)
    exact mul_le_mul_of_nonneg_right (sub_le_self _
      (div_nonneg (remainder_nn _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  · rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    exact le_max_right _ _

theorem mainPart_open {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) {d b : ℕ} (hd : 0 < d)
    (v : Dir) (hv : v.m = (b:ℝ)/d) :
    mainPart k p v.neg s d b ^ 2 ≤
      w.avg (fun i => envelope v.n (accumulate o v.neg v.n s) i v.m) := by
  let a := accumulate o v.neg v.n s
  have he := w.mono (envelope_open v a)
  rw [avg_div,w.mul] at he
  apply le_trans _ he
  refine le_trans (b := (scale * budget a w v / (128*D)) ^ 2) ?_ ?_
  · unfold mainPart
    rw [max_def]
    split
    · exact pow_le_pow_left₀ (by assumption) (h.mass hk hd v hv) _
    · norm_num;exact sq_nonneg _
  rw [div_pow,mul_pow,mul_pow]
  have hb : budget a w v ^ 2 ≤ 128^2 * w.avg (fun i => partsAt (paid a v.k) i v.t) :=
    square_ev w v.hc _
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (sq_nonneg scale)) (by positivity))
  exact le_of_eq (by ring)

theorem mainPart_le {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) {n : ℕ} (hn : 0 < n) (neg : Bool)
    {d b : ℕ} (hd : 0 < d) (hd' : d ≤ 40*k) (hb : b ≤ d) :
    mainPart k p neg s d b ^ 2 ≤
      w.avg (fun i => envelope n (accumulate o neg n s) i ((b:ℝ)/d)) := by
  have hx : (b:ℝ)/d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hb)⟩
  rcases locate hn neg hx with ⟨j,hj,hx⟩|⟨v,rfl,rfl,hv⟩
  · obtain ⟨_,h₀,h₁,_⟩ := mainPart_data hk p neg s hd hd' b
    rw [hx]
    apply le_trans (b := (200:ℝ)) (by nlinarith)
    exact (w.const 200).symm.le.trans (w.mono (fun i => envelope_boundary hn _ i hj))
  · rw [← hv]
    exact mainPart_open h hk hd v hv

def prim (d : ℕ) : Finset ℕ := (Icc 0 d).filter fun b => b.Coprime d

def energy (k : ℕ) (p : Point) (neg : Bool) : ℝ :=
  ∑ d ∈ Ioc 0 (40*k), ∑ b ∈ prim d, lineMass k p neg d b ^ 2

def latticeCost (s : List Atom) : ℝ := 2*(2*12*remainder s + remainder s^2)

theorem energy_le {k : ℕ} (hk : 0 < k) (p : Point) (neg : Bool) (s : List Atom) :
    energy k p neg ≤
      (∑ d ∈ Ioc 0 (40*k), ∑ b ∈ prim d, (mainPart k p neg s d b / d) ^ 2) + latticeCost s := by
  apply NoThreeInLineWavefront.discrete_direction_square_error _ (by positivity) prim
    (lineMass k p neg) (mainPart k p neg s) 2 12 (remainder s) (by norm_num) (remainder_nn _)
  · intro d hd
    apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
    rw [Nat.card_Icc]
    have := (mem_Ioc.mp hd).1
    exact_mod_cast (show d+1-0 ≤ 2*d by omega)
  · intro d hd b _
    exact mainPart_data hk p neg s (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2 b

end Wavefront.Prellberg

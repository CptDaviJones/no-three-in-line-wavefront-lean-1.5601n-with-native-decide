module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Vertex bounds for angular energy

One set of barycentric weights represents the root across **all** directions.
The geometry supplies an upper envelope for the chord, or directly for its
square. The vertex scores can be larger than the actual values at the vertices.
Merely sampling a function at the vertices gives no such certificate.

* `energy_on_hull` treats an arbitrary measure on directions, up to null sets.
* `energy_of_bins` accepts a separate, possibly nonuniform partition per chart.
* `energy_of_integer_bins` supports exact natural-number scores and any positive scale.
* `Weights.signed_jump` treats clipped minima of affine branches, including negative
  density jumps. The branch choice is shared by all vertices of the term.

There is no choice of clock, density, grid, symmetry, or number of vertices here.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
namespace Wavefront.Vertex

/-- A spatial convex combination. Its coefficients may depend on the root. -/
structure Weights (V : Type*) [Fintype V] where
  coeff : V → ℝ
  nonneg : ∀ i, 0 ≤ coeff i
  total : ∑ i, coeff i = 1

variable {V : Type*} [Fintype V] {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Weights

variable (w : Weights V)

def avg (u : V → ℝ) : ℝ := ∑ i, w.coeff i * u i

def point (v : V → E) : E := ∑ i, w.coeff i • v i

theorem mono {u v : V → ℝ} (h : ∀ i, u i ≤ v i) : w.avg u ≤ w.avg v :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem strict {u v : V → ℝ} (h : ∀ i, u i < v i) : w.avg u < w.avg v := by
  have he : ∃ i, 0 < w.coeff i := by
    by_contra! h'
    have hz : ∑ i, w.coeff i ≤ 0 := sum_nonpos fun i _ => h' i
    rw [w.total] at hz
    exact one_pos.not_ge hz
  obtain ⟨i, hi⟩ := he
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (w.nonneg j))
    ⟨i, mem_univ i, mul_lt_mul_of_pos_left (h i) hi⟩

@[simp] theorem const (c : ℝ) : w.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, w.total, one_mul]

theorem add (u v : V → ℝ) : w.avg (fun i => u i + v i) = w.avg u + w.avg v := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (u v : V → ℝ) : w.avg (fun i => u i - v i) = w.avg u - w.avg v := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem mul (c : ℝ) (u : V → ℝ) : w.avg (fun i => c * u i) = c * w.avg u := by
  simp only [avg, Finset.mul_sum, mul_left_comm c]

theorem sum {I : Type*} (s : Finset I) (u : I → V → ℝ) :
    w.avg (fun i => ∑ j ∈ s, u j i) = ∑ j ∈ s, w.avg (u j) := by
  simp only [avg, Finset.mul_sum]
  exact sum_comm

theorem le_const {u : V → ℝ} {K : ℝ} (h : ∀ i, u i ≤ K) : w.avg u ≤ K :=
  (w.mono h).trans_eq (w.const K)

theorem point_mem {v : V → E} {D : Set E} (h : Convex ℝ D) (hv : ∀ i, v i ∈ D) :
    w.point v ∈ D :=
  h.sum_mem (fun i _ => w.nonneg i) w.total (fun i _ => hv i)

theorem point_mem_hull (v : V → E) : w.point v ∈ convexHull ℝ (Set.range v) :=
  w.point_mem (convex_convexHull _ _) fun i => subset_convexHull ℝ _ ⟨i, rfl⟩

theorem affine (v : V → E) (f : E →ᵃ[ℝ] ℝ) :
    f (w.point v) = w.avg (fun i => f (v i)) := by
  have h := univ.map_affineCombination v w.coeff w.total f
  simpa only [affineCombination_eq_linear_combination _ _ _ w.total, Function.comp_apply,
    smul_eq_mul, point, avg] using h

theorem concave {D : Set E} {v : V → E} {f : E → ℝ} (hf : ConcaveOn ℝ D f)
    (hv : ∀ i, v i ∈ D) : w.avg (fun i => f (v i)) ≤ f (w.point v) := by
  simpa only [avg, point, smul_eq_mul] using
    hf.le_map_sum (p := v) (fun i _ => w.nonneg i) w.total (fun i _ => hv i)

/-- The variance identity also works for signed vertex proxies. -/
theorem jensen_square (u : V → ℝ) : w.avg u ^ 2 ≤ w.avg (fun i => u i ^ 2) := by
  have hv := w.mono (u := fun _ => 0) (v := fun i => (u i - w.avg u)^2)
    (fun _ => sq_nonneg _)
  have he : (fun i => (u i - w.avg u)^2) =
      fun i => u i ^ 2 + ((-2 * w.avg u) * u i + w.avg u ^ 2) := by
    funext i
    ring
  rw [he, w.const, w.add, w.add, w.mul, w.const] at hv
  linarith

theorem square {z : ℝ} {u : V → ℝ} (hz : 0 ≤ z) (hu : z ≤ w.avg u) :
    z^2 ≤ w.avg (fun i => u i ^ 2) :=
  (pow_le_pow_left₀ hz hu 2).trans (w.jensen_square u)

/-- One decision per direction or bin. Choosing independently at the individual
vertices would in general destroy the inequality. -/
theorem square_or_cap {z c : ℝ} {u : V → ℝ} (useCap : Bool) (hz : 0 ≤ z)
    (hc : z ≤ c) (hu : z ≤ w.avg u) :
    z^2 ≤ w.avg (fun i => if useCap then c^2 else u i ^ 2) := by
  cases useCap with
  | false => exact w.square hz hu
  | true => simpa only [ite_true, w.const] using pow_le_pow_left₀ hz hc 2

end Weights

/-- The vertex list may contain repetitions. No triangulation or full-dimensionality
hypothesis is needed. Vertices outside the chosen support get coefficient zero. -/
theorem exists_weights {v : V → E} {p : E} (hp : p ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Weights V, w.point v = p := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, a, hn, ht, he⟩ := hp
  let w : Weights V :=
    { coeff := fun i => if i ∈ s then a i else 0
      nonneg := fun i => by split <;> [exact hn i ‹_›; exact le_rfl]
      total := by rw [Fintype.sum_ite_mem, ht] }
  refine ⟨w, ?_⟩
  rw [affineCombination_eq_linear_combination _ _ _ ht] at he
  simpa only [Weights.point, w, ite_smul, zero_smul, Fintype.sum_ite_mem] using he


/-- The order is origin, first edge, second edge, opposite corner. -/
def corners (o a b : E) : Fin 4 → E := ![o, o + a, o + b, o + a + b]

/-- Bilinear weights work on a tilted or degenerate parallelogram as well. -/
def bilinear (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Weights (Fin 4) where
  coeff := ![(1-x)*(1-y), x*(1-y), (1-x)*y, x*y]
  nonneg := by
    obtain ⟨hx₀, hx₁⟩ := hx
    obtain ⟨hy₀, hy₁⟩ := hy
    intro i
    fin_cases i <;> simp <;> apply mul_nonneg <;> linarith
  total := by simp [Fin.sum_univ_succ]; ring

theorem bilinear_point (o a b : E) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    (bilinear x y hx hy).point (corners o a b) = o + x • a + y • b := by
  simp [Weights.point, bilinear, corners, Fin.sum_univ_succ]
  module

theorem mem_parallelogram (o a b : E) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    o + x • a + y • b ∈ convexHull ℝ (Set.range (corners o a b)) :=
  bilinear_point o a b hx hy ▸ (bilinear x y hx hy).point_mem_hull (corners o a b)

namespace Weights

variable (w : Weights V)

/-- A signed density change times the positive part of the least branch.
The branches may be indexed by any type. For a positive jump it suffices to
round one fixed branch up. For a negative jump a common lower envelope of
the branches may be rounded down, or the contribution may be dropped.
In an application `ha` usually follows from `Weights.affine`. -/
theorem signed_jump {I : Type*} (δ : ℝ) (pick : I) (useLower : Bool)
    {t : ℝ} {a : I → ℝ} {b : I → V → ℝ} {hi lo : V → ℝ}
    (ht : IsLeast (Set.range a) t) (ha : ∀ j, a j = w.avg (b j))
    (hhi : 0 < δ → ∀ i, b pick i ≤ hi i) (hlo : δ ≤ 0 → ∀ j i, lo i ≤ b j i) :
    δ * max 0 t ≤ w.avg (fun i =>
      if 0 < δ then δ * max 0 (hi i) else δ * (if useLower then lo i else 0)) := by
  by_cases h : 0 < δ
  · simp only [ite_eq_left h, w.mul]
    apply mul_le_mul_of_nonneg_left _ h.le
    refine max_le ?_ ?_
    · exact (w.const 0).ge.trans (w.mono (fun _ => le_max_left _ _))
    · have hp : t ≤ a pick := ht.2 (Set.mem_range_self pick)
      rw [ha] at hp
      exact hp.trans (w.mono fun i => (hhi h i).trans (le_max_right _ _))
  · simp only [ite_eq_right h, w.mul]
    apply mul_le_mul_of_nonpos_left _ (le_of_not_gt h)
    cases useLower with
    | false => simpa only [Bool.false_eq_true, ite_false, w.const] using (le_max_left (0:ℝ) t)
    | true =>
      obtain ⟨j, rfl⟩ := ht.1
      exact (w.mono (hlo (le_of_not_gt h) j)).trans ((ha j).ge.trans (le_max_right _ _))

/-- For affine branches the equality of spatial averages is automatic.
There can be any number of branches, unrelated to the number of vertices. -/
theorem affine_jump {I : Type*} (v : V → E) (f : I → E →ᵃ[ℝ] ℝ)
    (δ : ℝ) (pick : I) (useLower : Bool) {t : ℝ} {hi lo : V → ℝ}
    (ht : IsLeast (Set.range fun j => f j (w.point v)) t)
    (hhi : 0 < δ → ∀ i, f pick (v i) ≤ hi i)
    (hlo : δ ≤ 0 → ∀ j i, lo i ≤ f j (v i)) :
    δ * max 0 t ≤ w.avg (fun i =>
      if 0 < δ then δ * max 0 (hi i) else δ * (if useLower then lo i else 0)) :=
  w.signed_jump δ pick useLower (b := fun j i => f j (v i)) ht
    (fun j => w.affine v (f j)) hhi hlo

/-- Combine signed pieces, including opposite rays, before squaring the chord. -/
theorem sum_upper {I : Type*} (s : Finset I) {g : I → ℝ} {u : I → V → ℝ}
    (h : ∀ j ∈ s, g j ≤ w.avg (u j)) :
    ∑ j ∈ s, g j ≤ w.avg (fun i => ∑ j ∈ s, u j i) := by
  rw [w.sum]
  exact sum_le_sum h

end Weights

section Measured

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrated score bound. Both the choice of direction space and its measure
are free. All vertex scores must use the same spatial weights. -/
theorem integral_le_of_scores (w : Weights V) {F : Ω → ℝ} {S : V → Ω → ℝ} {K : ℝ}
    (hf : Integrable F μ) (hs : ∀ i, Integrable (S i) μ)
    (hb : ∀ᵐ s ∂μ, F s ≤ w.avg (fun i => S i s))
    (hk : ∀ i, (∫ s, S i s ∂μ) ≤ K) :
    (∫ s, F s ∂μ) ≤ K := by
  have ht (i : V) (_ : i ∈ (univ : Finset V)) :
      Integrable (fun s => w.coeff i * S i s) μ := (hs i).const_mul _
  calc
    _ ≤ ∫ s, ∑ i, w.coeff i * S i s ∂μ :=
      integral_mono_ae hf (integrable_finsetSum univ ht) hb
    _ = w.avg (fun i => ∫ s, S i s ∂μ) := by
      rw [integral_finsetSum univ ht]
      simp only [Weights.avg, integral_const_mul]
    _ ≤ K := w.le_const hk

/-- An upper envelope on the whole chord suffices. No convexity assumption on
the actual chord mass or on the final energy is made. -/
theorem energy_le (w : Weights V) {Z : Ω → ℝ} {U : V → Ω → ℝ} {K : ℝ}
    (hz : Integrable (fun s => Z s ^ 2) μ)
    (hu : ∀ i, Integrable (fun s => U i s ^ 2) μ)
    (h : ∀ᵐ s ∂μ, 0 ≤ Z s ∧ Z s ≤ w.avg (fun i => U i s))
    (hk : ∀ i, (∫ s, U i s ^ 2 ∂μ) ≤ K) :
    (∫ s, Z s ^ 2 ∂μ) ≤ K := by
  refine integral_le_of_scores w (S := fun i s => U i s ^ 2) hz hu ?_ hk
  filter_upwards [h] with s hs
  exact w.square hs.1 hs.2

/-- Four-corner form with explicit bilinear weights. The edge vectors can
be unequal or oblique. Only the canonical blend is required at each root,
even if it admits other barycentric representations. -/
theorem four_corner (o a b : E) {Z : E → Ω → ℝ} {U : Fin 4 → Ω → ℝ} {K : ℝ}
    (hu : ∀ i, Integrable (fun s => U i s ^ 2) μ)
    (hk : ∀ i, (∫ s, U i s ^ 2 ∂μ) ≤ K)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      Integrable (fun s => Z (o + x • a + y • b) s ^ 2) μ)
    (h : ∀ x (hx : x ∈ Icc (0:ℝ) 1) y (hy : y ∈ Icc (0:ℝ) 1), ∀ᵐ s ∂μ,
      0 ≤ Z (o + x • a + y • b) s ∧
      Z (o + x • a + y • b) s ≤ (bilinear x y hx hy).avg (fun i => U i s)) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, (∫ s, Z (o + x • a + y • b) s ^ 2 ∂μ) ≤ K :=
  fun x hx y hy => energy_le (bilinear x y hx hy) (hz x hx y hy) hu (h x hx y hy) hk

/-- Vertex principle on any finite convex hull. One may discard a null set of
directions for each root, for example lines lying along a cell boundary.
The root weights are fixed *before* selecting a direction. -/
theorem energy_on_hull (v : V → E) {Z : E → Ω → ℝ} {U : V → Ω → ℝ} {K : ℝ}
    (hz : ∀ p ∈ convexHull ℝ (Set.range v), Integrable (fun s => Z p s ^ 2) μ)
    (hu : ∀ i, Integrable (fun s => U i s ^ 2) μ)
    (h : ∀ w : Weights V, ∀ᵐ s ∂μ,
      0 ≤ Z (w.point v) s ∧ Z (w.point v) s ≤ w.avg (fun i => U i s))
    (hk : ∀ i, (∫ s, U i s ^ 2 ∂μ) ≤ K) :
    ∀ p ∈ convexHull ℝ (Set.range v), (∫ s, Z p s ^ 2 ∂μ) ≤ K := by
  intro p hp
  obtain ⟨w, rfl⟩ := exists_weights hp
  exact energy_le w (hz _ hp) hu (h w) hk

/-- A useful sufficient condition. Only a convex *upper proxy* is needed in
each direction. Vertex rounding can be outward and direction-dependent. -/
theorem energy_of_convex_majorant (v : V → E) {Z : E → Ω → ℝ} {U : V → Ω → ℝ}
    (G : Ω → E → ℝ) {K : ℝ}
    (hz : ∀ p ∈ convexHull ℝ (Set.range v), Integrable (fun s => Z p s ^ 2) μ)
    (hu : ∀ i, Integrable (fun s => U i s ^ 2) μ)
    (hg : ∀ᵐ s ∂μ, ConvexOn ℝ (convexHull ℝ (Set.range v)) (G s) ∧
      ∀ i, G s (v i) ≤ U i s)
    (hb : ∀ p ∈ convexHull ℝ (Set.range v), ∀ᵐ s ∂μ, 0 ≤ Z p s ∧ Z p s ≤ G s p)
    (hk : ∀ i, (∫ s, U i s ^ 2 ∂μ) ≤ K) :
    ∀ p ∈ convexHull ℝ (Set.range v), (∫ s, Z p s ^ 2 ∂μ) ≤ K := by
  apply energy_on_hull v hz hu _ hk
  intro w
  filter_upwards [hg, hb _ (w.point_mem_hull v)] with s hs hp
  refine ⟨hp.1, hp.2.trans (le_trans ?_ (w.mono hs.2))⟩
  have hv (i : V) (_ : i ∈ (univ : Finset V)) : v i ∈ convexHull ℝ (Set.range v) :=
    subset_convexHull ℝ _ ⟨i, rfl⟩
  simpa only [Weights.avg, Weights.point, smul_eq_mul] using
    hs.1.map_sum_le (p := v) (fun i _ => w.nonneg i) w.total hv

end Measured


section Bins

variable {C : Type*} [Fintype C]

/-- Each chart may choose its own number and lengths of slope bins. The bound
is only needed on open bins. Repeated partition points cause zero cost. -/
theorem energy_of_bins (w : Weights V) (n : C → ℕ) (cut : C → ℕ → ℝ)
    (Z : C → ℝ → ℝ) (S : C → ℕ → V → ℝ) {K : ℝ}
    (hc : ∀ c, Monotone (cut c))
    (hf : ∀ c, IntervalIntegrable (fun s => Z c s ^ 2) volume (cut c 0) (cut c (n c)))
    (hb : ∀ c j, j < n c → ∀ s ∈ Ioo (cut c j) (cut c (j+1)),
      Z c s ^ 2 ≤ w.avg (S c j))
    (hk : ∀ i, (∑ c, ∑ j ∈ Finset.range (n c),
      (cut c (j+1) - cut c j) * S c j i) ≤ K) :
    (∑ c, ∫ s in cut c 0..cut c (n c), Z c s ^ 2) ≤ K := by
  apply le_trans _ (w.le_const hk)
  rw [w.sum]
  refine sum_le_sum fun c _ => ?_
  have hi (j : ℕ) (hj : j < n c) :
      IntervalIntegrable (fun s => Z c s ^ 2) volume (cut c j) (cut c (j+1)) := by
    apply (hf c).mono_set
    rw [uIcc_of_le (hc c (Nat.le_succ j)), uIcc_of_le (hc c (Nat.zero_le (n c)))]
    exact Icc_subset_Icc (hc c (Nat.zero_le j)) (hc c hj)
  rw [← intervalIntegral.sum_integral_adjacent_intervals hi, w.sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  calc
    _ ≤ ∫ _s in cut c j..cut c (j+1), w.avg (S c j) :=
      intervalIntegral.integral_mono_on_of_le_Ioo (hc c (Nat.le_succ j))
        (hi j hj') intervalIntegrable_const (hb c j hj')
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, w.mul]

/-- Exact score version for N equal bins in [0,1] per chart. If D is the
unit conversion for the chord, the energy conversion is D squared. -/
theorem energy_of_integer_bins (w : Weights V) {N peak : ℕ} {D : ℝ}
    (hn : 0 < N) (hd : 0 < D) (Z : C → ℝ → ℝ) (S : C → ℕ → V → ℕ)
    (hf : ∀ c, IntervalIntegrable (fun s => Z c s ^ 2) volume 0 1)
    (hb : ∀ c j, j < N → ∀ s ∈ Ioo ((j:ℝ)/N) (((j:ℝ)+1)/N),
      (D * Z c s)^2 ≤ w.avg (fun i => (S c j i : ℝ)))
    (hk : ∀ i, (∑ c, ∑ j ∈ Finset.range N, S c j i) ≤ N * peak) :
    (∑ c, ∫ s in (0:ℝ)..1, Z c s ^ 2) ≤ (peak:ℝ) / D^2 := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  let a (j : ℕ) : ℝ := (j:ℝ)/N
  have ha : Monotone a := fun _ _ h => div_le_div_of_nonneg_right
    (by exact_mod_cast h) hn'.le
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a N = 1 := div_self hn'.ne'
  let W (c : C) (j : ℕ) (i : V) := (D^2)⁻¹ * (S c j i : ℝ)
  have he (c : C) : IntervalIntegrable (fun s => Z c s ^ 2) volume (a 0) (a N) :=
    by simpa only [h0, h1] using hf c
  have hbin (c : C) (j : ℕ) (hj : j < N) (s : ℝ) (hs : s ∈ Ioo (a j) (a (j+1))) :
      Z c s ^ 2 ≤ w.avg (W c j) := by
    have h := hb c j hj s (by simpa only [a, Nat.cast_add, Nat.cast_one] using hs)
    rw [mul_pow] at h
    unfold W
    rw [w.mul, le_inv_mul_iff₀ (by positivity : 0 < D ^ 2)]
    exact h
  have htotal (i : V) :
      (∑ c, ∑ j ∈ Finset.range N, (a (j+1) - a j) * W c j i) ≤ (peak:ℝ)/D^2 := by
    have hx : (∑ c, ∑ j ∈ Finset.range N, (S c j i : ℝ)) ≤ (N:ℝ) * peak :=
      by exact_mod_cast hk i
    have step (j : ℕ) : a (j+1) - a j = (N:ℝ)⁻¹ := by
      simp only [a, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      ring
    simp only [step, W, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ (D ^ 2)⁻¹)) (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq
    field_simp
  simpa only [h0, h1] using
    energy_of_bins w (fun _ => N) (fun _ => a) Z W (fun _ => ha) he hbin htotal

end Bins

end Wavefront.Vertex


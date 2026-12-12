module

public import Conjectures.NoThreeInLine.UniversalCorners
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Moving deadlines on convex donor cells

A root and a donor need not be in the same cell. The time function only has
to be concave on the donor. An upper estimate of the root time may move with
the root. We certify a subinterval of the future part of a chord by two
witnesses per vertex. Subtract its length from a separately checked bound
on the full chord. The comparison for earlier points includes **all ties**.

The procedure is local to one direction, so the active cells and witnesses
can vary with slope. Missing witnesses must not be replaced by arbitrary
zero lengths. The full-chord and empty-cell alternatives below are safe.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Wavefront.Vertex

variable {V : Type*} [Fintype V] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Points are parametrized by displacement along a direction. The scale of
this parameter (projected or Euclidean length) is chosen by the application. -/
def chord (D : Set E) (p d : E) : Set ℝ := {t | p + t • d ∈ D}

def earlier (D : Set E) (T : E → ℝ) (p d : E) : Set ℝ :=
  {t | p + t • d ∈ D ∧ T (p + t • d) ≤ T p}

/-- Measurability in the direction parameter follows from joint
measurability of the displaced point, without continuity of the clock. -/
theorem measurable_earlier {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSMul₂ ℝ E] {dir : Ω → E} {D : Set E} {T : E → ℝ}
    (hD : MeasurableSet D) (hT : Measurable T) (p : E) (hd : Measurable dir) :
    Measurable (fun s => volume.real (earlier D T p (dir s))) := by
  let f (z : Ω × ℝ) := p + z.2 • dir z.1
  have hf : Measurable f :=
    measurable_const.add (measurable_snd.smul (hd.comp measurable_fst))
  have hs : MeasurableSet {z : Ω × ℝ | f z ∈ D ∧ T (f z) ≤ T p} :=
    (hD.preimage hf).inter (measurableSet_le (hT.comp hf) measurable_const)
  exact (measurable_measure_prodMk_left (ν := volume) hs).ennreal_toReal

/-- Both endpoints must lie in the donor, even for a collapsed interval.
A tie at either endpoint is harmless if the other endpoint is strictly
later. For a chord with both time endpoints tied, one may shrink it or
split it at a strictly later interior point. -/
structure Later (D : Set E) (T : E → ℝ) (p d : E) (τ l r : ℝ) : Prop where
  ordered : l ≤ r
  left : p + l • d ∈ D
  right : p + r • d ∈ D
  time_left : τ ≤ T (p + l • d)
  time_right : τ ≤ T (p + r • d)
  gap : l < r → τ < T (p + l • d) ∨ τ < T (p + r • d)

variable {D : Set E} {T : E → ℝ} {d : E} {v : V → E} {τ l r : V → ℝ}

/-- Interpolate within one donor chord, keeping track of strictness. -/
private theorem Later.inside {p : E} {t x y : ℝ} (h : Later D T p d t x y)
    (ht : ConcaveOn ℝ D T) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    let q := p + (a*x + b*y) • d
    q ∈ D ∧ t ≤ T q ∧ (x < y → t < T q) := by
  intro q
  let L := p + x • d
  let R := p + y • d
  have he : a • L + b • R = q := by
    unfold L R q
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm,
        ← add_smul, hab, one_smul, ← add_smul]
  have hm := ht.1 h.left h.right ha.le hb.le hab
  have hc := ht.2 h.left h.right ha.le hb.le hab
  change a • L + b • R ∈ D at hm
  change a * T L + b * T R ≤ T (a • L + b • R) at hc
  rw [he] at hm hc
  have heq : t = a*t + b*t := by rw [← add_mul, hab, one_mul]
  have hl := mul_le_mul_of_nonneg_left h.time_left ha.le
  have hr := mul_le_mul_of_nonneg_left h.time_right hb.le
  refine ⟨hm, heq.le.trans ((add_le_add hl hr).trans hc), fun hxy => ?_⟩
  apply lt_of_lt_of_le _ hc
  rw [heq]
  rcases h.gap hxy with hs | hs
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hs ha) hr
  · exact add_lt_add_of_le_of_lt hl (mul_lt_mul_of_pos_left hs hb)

theorem Weights.point_shift (w : Weights V) (v : V → E) (t : V → ℝ) (d : E) :
    w.point (fun i => v i + t i • d) = w.point v + w.avg t • d := by
  simp only [point, avg, smul_add, smul_smul, Finset.sum_smul, Finset.sum_add_distrib]

/-- If the averaged interval is nonempty, some positive-weight vertex has a
nonempty interval. A zero-weight strict inequality alone cannot pay for a tie. -/
private theorem active (w : Weights V) (h : w.avg l < w.avg r) :
    ∃ i, 0 < w.coeff i ∧ l i < r i := by
  by_contra! hh
  apply h.not_ge
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (w.nonneg i).eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (hh i hp) hp.le

/-- Each vertex supplies its own time and future interval. Their weighted
combination lies strictly in the future, except possibly at its endpoints.
The bound on T at the root is the only required relation between the clocks
on the root region and on the donor cell. -/
theorem later_interval (w : Weights V) (ht : ConcaveOn ℝ D T)
    (hroot : T (w.point v) ≤ w.avg τ) (h : ∀ i, Later D T (v i) d (τ i) (l i) (r i)) :
    ∀ t ∈ Ioo (w.avg l) (w.avg r),
      w.point v + t • d ∈ D ∧ T (w.point v) < T (w.point v + t • d) := by
  intro t hmem
  obtain ⟨k, hk, hkr⟩ := active w (hmem.1.trans hmem.2)
  obtain ⟨a, b, ha, hb, hab, he⟩ := Ioo_subset_openSegment hmem
  let u (i : V) := a * l i + b * r i
  let q (i : V) := v i + u i • d
  have hu : w.avg u = t := by
    unfold u
    rw [w.add, w.mul, w.mul]
    exact he
  have hq : w.point q = w.point v + t • d := by
    unfold q
    rw [w.point_shift, hu]
  have hi (i : V) : q i ∈ D ∧ τ i ≤ T (q i) ∧ (l i < r i → τ i < T (q i)) :=
    (h i).inside ht ha hb hab
  have hd (i : V) := (hi i).1
  have hlt : w.avg τ < w.avg (fun i => T (q i)) :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i).2.1 (w.nonneg i))
      ⟨k, Finset.mem_univ _, mul_lt_mul_of_pos_left ((hi k).2.2 hkr) hk⟩
  rw [← hq]
  exact ⟨w.point_mem ht.1 hd, (hroot.trans_lt hlt).trans_le (w.concave ht hd)⟩

/-- A nonempty interval is subtracted only after disjointness from the real
closed-time prefix has been proved. A separate full chord majorant is essential. -/
theorem earlier_le_subtract (w : Weights V) (ht : ConcaveOn ℝ D T)
    (hroot : T (w.point v) ≤ w.avg τ) (h : ∀ i, Later D T (v i) d (τ i) (l i) (r i))
    {U : V → ℝ} (hfin : volume (chord D (w.point v) d) ≠ ∞)
    (hfull : volume.real (chord D (w.point v) d) ≤ w.avg U) :
    volume.real (earlier D T (w.point v) d) ≤ w.avg (fun i => U i - (r i - l i)) := by
  have hl := later_interval w ht hroot h
  have sub : Ioo (w.avg l) (w.avg r) ⊆ chord D (w.point v) d := fun t h' => (hl t h').1
  have le : earlier D T (w.point v) d ⊆ chord D (w.point v) d \ Ioo (w.avg l) (w.avg r) :=
    fun t he => ⟨he.1, fun h' => (hl t h').2.not_ge he.2⟩
  apply (measureReal_mono le (measure_ne_top_of_subset sdiff_subset hfin)).trans
  rw [measureReal_sdiff sub measurableSet_Ioo hfin, Real.volume_real_Ioo, w.sub, w.sub]
  exact sub_le_sub hfull (le_max_left _ _)


/-- Certify a full chord by an affine strip in its line parameter. Taking a
positive part at the vertices covers crossings that disappear inside the root
region. No concavity of the *full* chord length is used. -/
theorem full_chord_of_strip (w : Weights V) (p : E)
    (h : chord D p d ⊆ Icc (w.avg l) (w.avg r)) :
    volume (chord D p d) ≠ ∞ ∧
    volume.real (chord D p d) ≤ w.avg (fun i => max 0 (r i - l i)) := by
  have hf : volume (Icc (w.avg l) (w.avg r)) ≠ ∞ := by simp [Real.volume_Icc]
  refine ⟨measure_ne_top_of_subset h hf, (measureReal_mono h hf).trans ?_⟩
  rw [Real.volume_real_Icc, ← w.sub]
  exact max_le (w.mono (fun _ => le_max_right _ _))
    ((w.const 0).ge.trans (w.mono fun _ => le_max_left _ _))

/-- If a donor misses a vertex, the subtraction may always be dropped
for the whole spatial blend at this direction. -/
theorem earlier_le_full {p : E} (D : Set E) (T : E → ℝ) (d : E)
    (hf : volume (chord D p d) ≠ ∞) :
    volume.real (earlier D T p d) ≤ volume.real (chord D p d) :=
  measureReal_mono (fun _ ht => ht.1) hf

/-- A stronger alternative for an empty future section at some vertices.
If a linear projection is constant on the line, all possible donors are in
the projected strip. It suffices to check a convex cover of that clipped
part by later vertices. This can certify zero without any interval witness. -/
theorem earlier_empty_of_strip {I : Type*} [Fintype I] (w : Weights V)
    (ht : ConcaveOn ℝ D T) (hroot : T (w.point v) ≤ w.avg τ)
    (π : E →ₗ[ℝ] ℝ) (hd : π d = 0) {a b : ℝ} (hv : ∀ i, π (v i) ∈ Icc a b)
    (u : I → E) (hu : ∀ j, u j ∈ D)
    (hcover : D ∩ π ⁻¹' Icc a b ⊆ convexHull ℝ (Set.range u))
    (hlate : ∀ i j, τ i < T (u j)) :
    earlier D T (w.point v) d = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro t he
  let q := w.point v + t • d
  have hb : π q ∈ Icc a b := by
    have hπ : π (w.point v) = w.avg (fun i => π (v i)) := w.affine v π.toAffineMap
    simp only [q, map_add, map_smul, hd, smul_zero, add_zero, hπ]
    exact ⟨(w.const a).ge.trans (w.mono fun i => (hv i).1), w.le_const fun i => (hv i).2⟩
  have hq : q ∈ convexHull ℝ (Set.range u) := hcover ⟨he.1, hb⟩
  obtain ⟨z, hz⟩ := exists_weights hq
  have hlt : w.avg τ < z.avg (fun j => T (u j)) := by
    have h (i : V) : τ i < z.avg (fun j => T (u j)) :=
      (z.const (τ i)).ge.trans_lt (z.strict (hlate i))
    exact (w.strict h).trans_eq (w.const _)
  have hc := z.concave ht hu
  rw [hz] at hc
  exact ((hroot.trans_lt hlt).trans_le hc).not_ge he.2

section Density

variable {I : Type*} [Fintype I]

/-- A nonnegative density expressed as a sum of constant cell contributions.
The domains may overlap if the density really is the sum on the overlap. -/
def mass (D : I → Set E) (ρ : I → ℝ) (T : E → ℝ) (p d : E) : ℝ :=
  ∑ j, ρ j * volume.real (earlier (D j) T p d)

/-- Identification with the line integral of the weighted sum of cell
indicators. Boundaries are charged exactly as in the supplied sets. -/
theorem mass_eq_integral {cells : I → Set E} (ρ : I → ℝ) (p d : E)
    (hm : ∀ j, MeasurableSet (earlier (cells j) T p d))
    (hf : ∀ j, volume (chord (cells j) p d) ≠ ∞) :
    mass cells ρ T p d =
      ∫ t : ℝ, ∑ j, (earlier (cells j) T p d).indicator (fun _ => ρ j) t := by
  have hi (j : I) (_ : j ∈ (Finset.univ : Finset I)) :
      Integrable ((earlier (cells j) T p d).indicator (fun _ => ρ j)) volume := by
    have hh : volume (earlier (cells j) T p d) ≠ ∞ :=
      measure_ne_top_of_subset (fun _ ht => ht.1) (hf j)
    exact (integrable_indicator_iff (hm j)).2 (integrableOn_const hh)
  rw [integral_finsetSum Finset.univ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator (hm j), setIntegral_const, smul_eq_mul, mul_comm]

/-- One common blend, independent of which cells were active. The chord
mass is summed across all donors before taking its square. -/
theorem mass_le (w : Weights V) {cells : I → Set E} {ρ : I → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    {p : E} {U : I → V → ℝ}
    (h : ∀ j, volume.real (earlier (cells j) T p d) ≤ w.avg (U j)) :
    0 ≤ mass cells ρ T p d ∧ mass cells ρ T p d ≤ w.avg (fun i => ∑ j, ρ j * U j i) := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hρ j) measureReal_nonneg
  · apply w.sum_upper
    intro j _
    rw [w.mul]
    exact mul_le_mul_of_nonneg_left (h j) (hρ j)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- End-to-end vertex reduction of the angular energy of a cell density.
Plans for the chord bounds can vary by donor and direction. The weights
are taken outside all those choices. -/
theorem energy_of_cells (v : V → E) (cells : I → Set E) (ρ : I → ℝ) (T : E → ℝ)
    (dir : Ω → E) (U : I → V → Ω → ℝ) {K : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j)
    (hz : ∀ p ∈ convexHull ℝ (Set.range v),
      Integrable (fun s => mass cells ρ T p (dir s) ^ 2) μ)
    (hu : ∀ i, Integrable (fun s => (∑ j, ρ j * U j i s) ^ 2) μ)
    (hb : ∀ w : Weights V, ∀ᵐ s ∂μ, ∀ j,
      volume.real (earlier (cells j) T (w.point v) (dir s)) ≤ w.avg (fun i => U j i s))
    (hk : ∀ i, (∫ s, (∑ j, ρ j * U j i s) ^ 2 ∂μ) ≤ K) :
    ∀ p ∈ convexHull ℝ (Set.range v), (∫ s, mass cells ρ T p (dir s) ^ 2 ∂μ) ≤ K := by
  refine energy_on_hull v (Z := fun p s => mass cells ρ T p (dir s))
    (U := fun i s => ∑ j, ρ j * U j i s) hz hu ?_ hk
  intro w
  filter_upwards [hb w] with s h
  exact mass_le w (U := fun j i => U j i s) hρ h

end Density


namespace Warped

abbrev Plane := ℝ × ℝ

/-- On one triangle the correction agrees with an affine function. Different
triangles can use different maps and the clock need not be globally concave. -/
def clock (φ : Plane →ᵃ[ℝ] ℝ) (p : Plane) : ℝ :=
  Real.sqrt p.1 + Real.sqrt p.2 + φ p

theorem concave_clock {S : Set Plane} (hs : Convex ℝ S)
    (hn : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2) (φ : Plane →ᵃ[ℝ] ℝ) :
    ConcaveOn ℝ S (clock φ) := by
  have hx : ConcaveOn ℝ S (fun p : Plane => Real.sqrt p.1) :=
    (Real.strictConcaveOn_sqrt.concaveOn.comp_affineMap
      (LinearMap.fst ℝ ℝ ℝ).toAffineMap).subset (fun p hp => (hn p hp).1) hs
  have hy : ConcaveOn ℝ S (fun p : Plane => Real.sqrt p.2) :=
    (Real.strictConcaveOn_sqrt.concaveOn.comp_affineMap
      (LinearMap.snd ℝ ℝ ℝ).toAffineMap).subset (fun p hp => (hn p hp).2) hs
  have hφ : ConcaveOn ℝ S φ :=
    ⟨hs, fun _ _ _ _ _ _ _ _ hab => by rw [Convex.combo_affine_apply hab]⟩
  exact (hx.add hy).add hφ

/-- The parameter need only be positive. Using a rational approximation
to a square root changes the slack but preserves the direction of the bound. -/
def tangent (a x : ℝ) : ℝ := (x/a + a)/2

theorem sqrt_le_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    Real.sqrt x ≤ tangent a x := by
  unfold tangent
  field_simp
  nlinarith only [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - a)]

def deadline (φ : Plane →ᵃ[ℝ] ℝ) (a b : ℝ) (p : Plane) : ℝ :=
  tangent a p.1 + tangent b p.2 + φ p

private theorem avg_tangent (w : Weights V) (x : V → ℝ) (a : ℝ) :
    w.avg (fun i => tangent a (x i)) = tangent a (w.avg x) := by
  have he (z : ℝ) : tangent a z = (1/(2*a))*z + a/2 := by
    simp only [tangent, div_eq_mul_inv, mul_inv_rev]
    ring
  simp only [he, w.add, w.mul, w.const]

/-- Supply the root-time inequality for `earlier_le_subtract`. Vertex
deadlines may be rounded upward. Only the local affine patch at the root
is used, independently of the patch used for donor concavity. -/
theorem root_bound {v : V → Plane} {T : Plane → ℝ} (w : Weights V)
    (φ : Plane →ᵃ[ℝ] ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 ≤ (w.point v).1 ∧ 0 ≤ (w.point v).2)
    (he : T (w.point v) ≤ clock φ (w.point v))
    (hτ : ∀ i, deadline φ a b (v i) ≤ τ i) :
    T (w.point v) ≤ w.avg τ := by
  have hx : (w.point v).1 = w.avg (fun i => (v i).1) :=
    w.affine v (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  have hy : (w.point v).2 = w.avg (fun i => (v i).2) :=
    w.affine v (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  refine he.trans (le_trans ?_ (w.mono hτ))
  unfold deadline clock
  rw [w.add, w.add, avg_tangent, avg_tangent, ← hx, ← hy, ← w.affine]
  exact add_le_add_left (add_le_add (sqrt_le_tangent hn.1 ha) (sqrt_le_tangent hn.2 hb)) _

end Warped

end Wavefront.Vertex


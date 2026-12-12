import Conjectures.NoThreeInLine.OrderedSweep

/-!
# A uniform ordered sweep for the no-three-in-line problem

The construction supplies two independent certificates, `Capacity` for the
weights and `Schedule` for the order. The latter can be proved using
`schedule_of_clock`, including clocks with tied time levels. All constants
in the following theorems are fixed independently of the board side.
The public interface is in `Wavefront.Sweep`. The middle of this file,
`Wavefront.Sweep.Core`, proves the fixed-cutoff estimates that back it.

* `marginals` gives a simultaneous selection estimate at each certified site.
* `loss_with_exceptions` charges the mass of uncertified sites explicitly.
* `weighted_sweep` gives a lower bound for any nonnegative score on a certified subset.
* `clock_sweep` accepts time keys instead of an explicit list.
* `ordered_sweep` gives a legal set with additive error at most η n.
* `expected_loss_vanishes` works along any family with side tending to infinity.
* `density` absorbs bounded errors in the usual geometric estimates.
-/

/-!
## Deterministic clocks and unordered collinear pairs

A clock may take values in any linear order. Its certificate may charge the
whole time level, excluding the current site. Such a certificate also bounds
the actual prefix for any resolution of ties. Only positive sites are listed.
-/

namespace Wavefront.Sweep

open JointScan JointScan.Paper Finset
open scoped Classical

/-- Symmetric contribution of two distinct sites on a line through `v`. -/
noncomputable def pairProduct (v : Point) (m : Point → ℝ) (x y : Point) : ℝ :=
  if x ≠ y ∧ col v x y then m x * m y else 0

/-- Total pair mass on a finite set. Halving counts each unordered pair once. -/
noncomputable def pairRisk (v : Point) (m : Point → ℝ) (S : Finset Point) : ℝ :=
  (∑ x ∈ S, ∑ y ∈ S, pairProduct v m x y) / 2

theorem pairMass_eq_pairRisk (v : Point) (m : Point → ℝ) (l : List Point) (hl : l.Nodup) :
    PairFamilyBound.pairMass v m l = pairRisk v m l.toFinset := by
  induction l with
  | nil => simp [PairFamilyBound.pairMass, pairRisk]
  | cons x l ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    have hx' : x ∉ l.toFinset := by simpa using hx
    have row : (∑ y ∈ l.toFinset, pairProduct v m x y) =
        m x * PairFamilyBound.partners v x m l := by
      unfold PairFamilyBound.partners
      rw [← List.sum_toFinset _ hn, mul_sum]
      apply sum_congr rfl
      intro y hy
      have hxy : x ≠ y := by rintro rfl; exact hx' hy
      simp [pairProduct, hxy, mul_ite]
    have symm (y : Point) : pairProduct v m y x = pairProduct v m x y := by
      have hc : col v y x ↔ col v x y := ⟨col_swap, col_swap⟩
      simp only [pairProduct, hc, ne_comm (a := y) (b := x), mul_comm (m y) (m x)]
    have diag : pairProduct v m x x = 0 := by simp [pairProduct]
    rw [PairFamilyBound.pairMass, ih hn, List.toFinset_cons]
    simp only [pairRisk, sum_insert hx', diag, sum_add_distrib, symm, row]
    ring

theorem pairRisk_mono {v : Point} {m : Point → ℝ} {S T : Finset Point}
    (h : S ⊆ T) (hm : ∀ x ∈ T, 0 ≤ m x) : pairRisk v m S ≤ pairRisk v m T := by
  have hp (x : Point) (hx : x ∈ T) (y : Point) (hy : y ∈ T) : 0 ≤ pairProduct v m x y := by
    unfold pairProduct
    split
    · exact mul_nonneg (hm x hx) (hm y hy)
    · exact le_rfl
  unfold pairRisk
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ T, pairProduct v m x y :=
      sum_le_sum (fun x hx => sum_le_sum_of_subset_of_nonneg h (fun y hy _ => hp x (h hx) y hy))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun x hx _ => sum_nonneg (hp x hx))

/-- Sort by any clock. Bounding the unordered pairs through time `time v`
suffices, even if an entire time level is tied. -/
theorem clock_order_of_pairRisk {α : Type*} [LinearOrder α]
    (n : ℕ) (m : Point → ℝ) (time : Point → α) (R : ℝ)
    (h : ∀ v ∈ board n, 0 < m v →
      pairRisk v m ((board n).filter (fun x => 0 < m x ∧ time x ≤ time v ∧ x ≠ v)) ≤ R) :
    ∃ L : List Point, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ board n ∧ 0 < m x) ∧
      ∀ (v : Point) (l t : List Point), L = l ++ v :: t → PairFamilyBound.pairMass v m l ≤ R := by
  let S := (board n).filter (fun x => 0 < m x)
  let cmp (x y : Point) := decide (time x ≤ time y)
  let L := S.toList.mergeSort cmp
  have hperm : L.Perm S.toList := List.mergeSort_perm _ _
  have hn := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem (x : Point) : x ∈ L ↔ x ∈ board n ∧ 0 < m x := by
    rw [hperm.mem_iff, Finset.mem_toList, mem_filter]
  have hs : L.Pairwise (fun x y => time x ≤ time y) := by
    have hs' := List.pairwise_mergeSort (le := cmp)
      (by
        intro a b c hab hbc
        simpa [cmp] using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (by intro a b; simpa [cmp] using le_total (time a) (time b)) S.toList
    simpa [L, cmp] using hs'
  refine ⟨L, hn, hmem, ?_⟩
  intro v l t he
  have hv := (hmem v).mp (by rw [he]; simp)
  rw [he, List.nodup_append] at hn
  rw [he, List.pairwise_append] at hs
  rw [pairMass_eq_pairRisk v m l hn.1]
  apply le_trans _ (h v hv.1 hv.2)
  apply pairRisk_mono _ (fun x hx => (mem_filter.mp hx).2.1.le)
  intro x hx
  have hx' := List.mem_toFinset.mp hx
  have ha := (hmem x).mp (by rw [he]; simp [hx'])
  exact mem_filter.mpr ⟨ha.1, ha.2, hs.2.2 x hx' v (by simp), hn.2.2 x hx' v (by simp)⟩

end Wavefront.Sweep

/-!
## Weighted extraction from an arbitrary board law

The score can be chosen after the marginal estimates have been proved.
Each objective has its own witness. The same law works for all objectives.
-/

namespace Wavefront.Sweep

open JointScan Finset

/-- Some legal outcome in the support attains at least the mean of any payoff. -/
theorem score_witness {n : ℕ} (D : BoardLaw n) (f : Finset Point → ℝ) :
    ∃ S ∈ D.support, Legal n S ∧ (∑ T ∈ D.support, D.prob T * f T) ≤ f S := by
  have hn : D.support.Nonempty := by
    by_contra he
    have := D.normalized
    simp [Finset.not_nonempty_iff_eq_empty.mp he] at this
  obtain ⟨S, hS, hmax⟩ := exists_max_image D.support f hn
  refine ⟨S, hS, D.legal S hS, ?_⟩
  calc
    _ ≤ ∑ T ∈ D.support, D.prob T * f S :=
      sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (hmax T hT) (D.nonneg T hT))
    _ = _ := by rw [← sum_mul, D.normalized, one_mul]

/-- The expected score on any finite set is the sum of its weighted marginals. -/
theorem weighted_mean {n : ℕ} (D : BoardLaw n) (G : Finset Point) (w : Point → ℝ) :
    (∑ S ∈ D.support, D.prob S * (∑ v ∈ G, if v ∈ S then w v else 0)) =
      ∑ v ∈ G, w v * marginal D v := by
  simp only [marginal, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro S _
  by_cases hv : v ∈ S <;> simp [hv, mul_comm]

/-- A simultaneous lower bound on point marginals supplies a legal outcome
for each nonnegative linear objective, with no restriction on score magnitudes. -/
theorem weighted_witness {n : ℕ} (D : BoardLaw n) (G : Finset Point) (w m : Point → ℝ) (τ : ℝ)
    (hw : ∀ v ∈ G, 0 ≤ w v) (hm : ∀ v ∈ G, (1-τ) * m v ≤ marginal D v) :
    ∃ S ∈ D.support, Legal n S ∧
      (1-τ) * (∑ v ∈ G, w v * m v) ≤ ∑ v ∈ G, if v ∈ S then w v else 0 := by
  obtain ⟨S, hS, hs, hmean⟩ :=
    score_witness D (fun T => ∑ v ∈ G, if v ∈ T then w v else 0)
  rw [weighted_mean] at hmean
  refine ⟨S, hS, hs, le_trans ?_ hmean⟩
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hm v hv) (hw v hv)

/-- Unit scores on a chosen set of sites give a cardinality guarantee. -/
theorem card_witness {n : ℕ} (D : BoardLaw n) (G : Finset Point) (m : Point → ℝ) (τ : ℝ)
    (hm : ∀ v ∈ G, (1-τ) * m v ≤ marginal D v) :
    ∃ S ∈ D.support, Legal n S ∧ (1-τ) * (∑ v ∈ G, m v) ≤ (S.card : ℝ) := by
  obtain ⟨S, hS, hs, hw⟩ := weighted_witness D G (fun _ => 1) m τ
    (fun _ _ => zero_le_one) hm
  refine ⟨S, hS, hs, ?_⟩
  have hcount : ((G ∩ S).card : ℝ) ≤ S.card := by
    exact_mod_cast card_le_card (show G ∩ S ⊆ S from inter_subset_right)
  apply le_trans _ hcount
  simpa using hw

end Wavefront.Sweep

namespace Wavefront.Sweep

open JointScan JointScan.Paper Finset

/-- Only the prefix at this particular site is constrained. A site may
have no such certificate, without invalidating the estimates elsewhere. -/
def Eligible (R : ℝ) (m : Point → ℝ) (L : List Point) (v : Point) : Prop :=
  ∃ l t : List Point, L = l ++ v :: t ∧ PairFamilyBound.pairMass v m l ≤ R

theorem Eligible.mono {R R' : ℝ} {m : Point → ℝ} {L : List Point} {v : Point}
    (h : Eligible R m L v) (hle : R ≤ R') : Eligible R' m L v := by
  obtain ⟨l,t,he,hp⟩ := h
  exact ⟨l,t,he,hp.trans hle⟩

end Wavefront.Sweep

namespace Wavefront.Sweep

open JointScan JointScan.Paper Finset Filter
open scoped Topology Classical

/-- Site and line bounds in grid units. Off-board weights are irrelevant. -/
structure Capacity (B A : ℝ) (n : ℕ) (m : Point → ℝ) : Prop where
  site : ∀ x ∈ board n, 0 ≤ m x ∧ m x ≤ B / (n:ℝ)
  line : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → lineMass n m a b ≤ A

/-- Zero-weight sites may occur anywhere or be omitted altogether. -/
structure Schedule (n : ℕ) (m : Point → ℝ) (L : List Point) (R : ℝ) : Prop where
  nodup : L.Nodup
  inside : ∀ x ∈ L, x ∈ board n
  good : ∀ v ∈ board n, 0 < m v → Eligible R m L v

variable {B A ρ τ η R R' : ℝ} {n : ℕ} {m : Point → ℝ} {L : List Point}

theorem Schedule.mono (h : Schedule n m L R) (hle : R ≤ R') : Schedule n m L R' :=
  ⟨h.nodup,h.inside,fun v hv hp => (h.good v hv hp).mono hle⟩

/-- Accept an existing proof about list prefixes. No sorting convention is required. -/
theorem schedule_of_prefix (hn : L.Nodup) (hi : ∀ x ∈ L, x ∈ board n)
    (hc : ∀ x ∈ board n, 0 < m x → x ∈ L)
    (hr : ∀ (v : Point) (l t : List Point), L = l ++ v :: t → 0 < m v →
      PairFamilyBound.pairMass v m l ≤ R) : Schedule n m L R := by
  refine ⟨hn,hi,fun v hv hp => ?_⟩
  obtain ⟨l,t,he⟩ := List.append_of_mem (hc v hv hp)
  exact ⟨l,t,he,hr v l t he hp⟩

/-- Any linearly ordered clock works. Charging all the other sites with the
same clock value is a sufficient certificate that avoids reasoning about ties. -/
theorem schedule_of_clock {α : Type*} [LinearOrder α] (time : Point → α)
    (h : ∀ v ∈ board n, 0 < m v →
      pairRisk v m ((board n).filter (fun x => 0 < m x ∧ time x ≤ time v ∧ x ≠ v)) ≤ R) :
    ∃ L, Schedule n m L R := by
  obtain ⟨L,hn,hi,hr⟩ := clock_order_of_pairRisk n m time R h
  exact ⟨L,schedule_of_prefix hn (fun x hx => ((hi x).mp hx).1)
    (fun x hx hp => (hi x).mpr ⟨hx,hp⟩) (fun v l t he _ => hr v l t he)⟩

/-- Take the largest height that could carry unit mass in the limit.
For any higher integer h there is a uniform gap B/h < 1. -/
noncomputable def cutoff (B : ℝ) := ⌊B⌋₊

noncomputable def exponent (ρ : ℝ) := min (1/10) ((1-ρ)/2)

/-- Recover the two public certificates from the original height-3 interface. -/
theorem of_admissible {ε δ : ℝ} (h : OrderedSweep.Admissible B ε δ n m L) :
    Capacity B (2-δ) n m ∧ Schedule n m L ((1-2*ε)*Real.log n) :=
  ⟨⟨fun x hx => ⟨h.nonneg x,h.cap x hx⟩, h.line⟩,
    schedule_of_prefix h.nodup h.onBoard (fun x hx _ => (h.mem x).mpr hx)
      (fun v l t he _ => h.prefixRisk v l t he)⟩

end Wavefront.Sweep

/-!
## Sweep with a variable height cutoff

The original criterion uses height 3. Here `H` can be any natural number.
The scan, compensation rules, line ledgers, moments and path semantics
come from JointScan. This section isolates the estimates that mention the
specific policy. No data from a particular board construction is used.

* `line_chance_budget` controls the total charge along one line.
* `criterion_moment` bounds mixed moments, with optional line deletions.
* `line_failure_superpoly` and `cancel_union` separate the two stopping tests.
-/

namespace Wavefront.Sweep.Core

open JointScan JointScan.Paper JointScan.Mixed Finset Filter Topology
open scoped Classical

/-- Cap the compensated weights at n^(1-ε), and monitor both the line and
pair tests using the same cutoff as the compensation rule. -/
noncomputable def policy (H n : ℕ) (ε : ℝ) (m : Point → ℝ) : Policy := by
  classical
  let K := (n:ℝ) ^ (1-ε)
  exact ⟨H,K,fun past => decide (breaches n ε m (noCancel H K) past)⟩

private theorem criterion_test (H : ℕ) (n : ℕ) (ε : ℝ) (m : Point → ℝ) (e : Visit) (past : List Visit)
    (h : ¬occurred (policy H n ε m) past) :
    (policy H n ε m).cancel (e::past) = true ↔ breaches n ε m (policy H n ε m) (e::past) := by
  classical
  let P := policy H n ε m
  change decide (breaches n ε m (quiet P) (e::past)) = true ↔ breaches n ε m P (e::past)
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,w,hw,hn,hb⟩
    rw [← quiet_pairTrace P v w e past h] at hb
    exact ⟨v,hv,w,hw,hn,hb⟩
  · rintro ⟨v,hv,w,hw,hn,hb⟩
    rw [quiet_pairTrace P v w e past h] at hb
    exact ⟨v,hv,w,hw,hn,hb⟩

private theorem pairTrace_before_breach (H : ℕ) {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hne : v ≠ w)
    (h : List Visit) (hc : ¬occurred (policy H n ε m) h) :
    pairTrace (policy H n ε m) v w h ≤ (n:ℝ)^(-ε/2) := by
  cases h with
  | nil => exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  | cons e past =>
    have hp : ¬occurred (policy H n ε m) past := fun b => hc (Or.inr b)
    have hnext : ¬breaches n ε m (policy H n ε m) (e::past) :=
      fun b => hc (Or.inl ((criterion_test H n ε m e past hp).mpr b))
    exact le_of_not_gt (fun b => hnext ⟨v,hv,w,hw,hne,Or.inr b⟩)

private theorem pairIncrement_le (P : Policy) (v w : Point) (e : Visit) (h : List Visit)
    (hp : 0 ≤ e.chance) : pairIncrement P v w e h ≤ e.chance := by
  unfold pairIncrement
  split
  · exact le_rfl
  · exact hp

/-- Once a breach has occurred every later turn is skipped. Hence the
overshoot is at most the single last probability, even when the identity
of the failing pair changes between paths. -/
private theorem pairTrace_overshoot (H : ℕ) {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hne : v ≠ w) (β : ℝ) (hβ : 0 ≤ β)
    (hK : 1 < (policy H n ε m).limit) (order : List Point)
    (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * (policy H n ε m).limit ≤ β)
    (o : State n) (path : Path (paperRule (policy H n ε m) m) order (initial n) o) :
    pairTrace (policy H n ε m) v w o.history ≤ (n:ℝ)^(-ε/2) + β := by
  let P := policy H n ε m
  have run (order : List Point) (s o : State n) (pth : Path (paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * P.limit ≤ β)
      (hs : pairTrace P v w s.history ≤ (n:ℝ)^(-ε/2) + β) :
      pairTrace P v w o.history ≤ (n:ℝ)^(-ε/2) + β := by
    induction pth with
    | nil => exact hs
    | @cons x tail s s' o step rest ih =>
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      have cb (p : Chance) (d : Decision) (hp : paperRule P m s x = some p) :
          pairTrace P v w (⟨x,p.val,d⟩ :: s.history) ≤ (n:ℝ)^(-ε/2) + β := by
        have hquiet : ¬occurred P s.history := by
          intro h
          have := every_later_trial_skipped P m s h x
          simp [this] at hp
        have hc := pairTrace_before_breach H ε m v w hv hw hne s.history hquiet
        have hm' := hm x (List.mem_cons_self ..)
        have h1 := (pairIncrement_le P v w (⟨x,p.val,d⟩ : Visit) s.history p.property.1).trans
          ((trial_chance_le P m hK hm'.1 hp).trans hm'.2)
        exact add_le_add hc h1
      cases step with
      | skip h => simpa [pairTrace,pairIncrement] using hs
      | failure p hp => exact cb p .failure hp
      | success p hp _ => exact cb p .success hp
  exact run order (initial n) o path hm (by
    simp only [initial,pairTrace]
    exact add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ)

private theorem lineTrace_before_breach (H : ℕ) {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w)
    (hC : 0 ≤ lineMass n m v w + 1/Real.log n) (past : List Visit)
    (hc : ¬occurred (policy H n ε m) past) :
    (lineTrace H v w past).S ≤ lineMass n m v w + 1/Real.log n := by
  cases past with
  | nil => exact hC
  | cons e past =>
    have ht : ¬occurred (policy H n ε m) past := fun b => hc (Or.inr b)
    have hnb := fun b => hc (Or.inl ((criterion_test H n ε m e past ht).mpr b))
    exact le_of_not_gt (fun b => hnb ⟨v,hv,w,hw,hn,Or.inl b⟩)

private theorem snoc_path {n : ℕ} {rule : Rule n} {pre : List Point} {x : Point} {s o u : State n}
    (h : Path rule pre s o) (step : Step rule x o u) : Path rule (pre ++ [x]) s u := by
  induction h with
  | nil => exact .cons step (.nil _)
  | cons hs _ ih => exact .cons hs (ih step)

/-- Every on-line trial sees F bounded by 2/δ where the previous S
threshold stays δ below two on a short line or one on a long line. -/
private theorem pretrial_factor_bound (H : ℕ) {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w x : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w) (hc : col v w x)
    (δ : ℝ) (hd : 0 < δ) (hC : 0 ≤ lineMass n m v w + 1/Real.log n)
    (hs : lineHeight v w ≤ H → lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (hl : H < lineHeight v w → lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (hK : 1 < (policy H n ε m).limit) (hm : ∀ y ∈ board n, 0 ≤ m y ∧
      m y * (policy H n ε m).limit ≤ 1/2) (pre : List Point) (hboard : ∀ y ∈ pre, y ∈ board n)
    (s : State n) (reach : Path (paperRule (policy H n ε m) m) pre (initial n) s)
    (p : Chance) (hg : paperRule (policy H n ε m) m s x = some p) :
    1/2 ≤ (lineTrace H v w s.history).F ∧ (lineTrace H v w s.history).F ≤ 2/δ ∧
    (lineTrace H v w s.history).S ≤ lineMass n m v w + 1/Real.log n := by
  let P := policy H n ε m
  have hr := line_ratios P m v w hn hK pre (fun y hy => hm y (hboard y hy)) s reach
  have hq : ¬occurred P s.history := by
    intro h
    have he := every_later_trial_skipped P m s h x
    change paperRule P m s x = some p at hg
    simp [he] at hg
  have ht := lineTrace_before_breach H ε m v w hv hw hn hC s.history hq
  have hj := trial_unsaturated P m hn hc s p hg
  have hf := path_fresh reach trivial
  have hp := path_half hK hm reach hboard (by simp [Half,initial])
  have hf' := unsaturated_factor H v w s.history hf hp
  have hpos : 1/2 ≤ (lineTrace H v w s.history).F := by
    rcases (show occupation v w s.history = 0 ∨ occupation v w s.history = 1 by omega) with hz|hz
    · linarith [hf'.1 hz]
    · linarith [hf'.2 hz]
  exact ⟨hpos, factor_upper hd hr (by linarith : 0 < (lineTrace H v w s.history).F) hj
    (fun h => by linarith [hs h]) (fun h => by linarith [hl h]), ht⟩

/-- Equation (7) for the actual line-trial probabilities. The line factor
in the mixed-moment fee is controlled by its pre-trial bound, and the sum
contains the final, possibly threshold-crossing trial. -/
theorem line_chance_budget (H : ℕ) {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w) (δ β : ℝ)
    (hd : 0 < δ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hC : 0 ≤ lineMass n m v w + 1/Real.log n)
    (hs : lineHeight v w ≤ H → lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (hl : H < lineHeight v w → lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (hK : 1 < (policy H n ε m).limit) (hm : ∀ y ∈ board n,
      0 ≤ m y ∧ m y * (policy H n ε m).limit ≤ β) (order : List Point) (hboard : ∀ y ∈ order, y ∈ board n)
    (o : State n) (path : Path (paperRule (policy H n ε m) m) order (initial n) o) :
    Mixed.total (Mixed.lineChance v w) o.history ≤ (2/δ)*(lineMass n m v w + 1/Real.log n + 2*β) := by
  classical
  let P := policy H n ε m
  let charge := Mixed.total (Mixed.lineChance v w)
  let C := 2/δ
  let budget := lineMass n m v w + 1/Real.log n + 2*β
  let ok (h : List Visit) := charge h ≤ C*(lineTrace H v w h).S ∧ (lineTrace H v w h).S ≤ budget
  have hhalf (y) (hy : y ∈ board n) := And.intro (hm y hy).1 ((hm y hy).2.trans hβ.2)
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hboard : ∀ y ∈ order, y ∈ board n) (pre : List Point) (hbpre : ∀ y ∈ pre, y ∈ board n)
      (reach : Path (paperRule P m) pre (initial n) s)
      (h₀ : ok s.history) : ok o.history := by
    induction path generalizing pre with
    | nil => exact h₀
    | @cons x tail s s' o step rest ih =>
      have hx := hboard x (List.mem_cons_self ..)
      have cb (p : Chance) (d : Decision) (htr : d ≠ .skipped) (hg : paperRule P m s x = some p) :
          ok (⟨x,p.val,d⟩ :: s.history) := by
        by_cases hc : col v w x
        · obtain ⟨hf,hupper,hpre⟩ := pretrial_factor_bound H ε m v w x hv hw hn hc δ hd hC hs hl hK
            hhalf pre hbpre s reach p hg
          have hpos : 0 < (lineTrace H v w s.history).F := by linarith
          have hstep : p.val/(lineTrace H v w s.history).F ≤ 2*β := by
            have htry := (trial_chance_le P m hK (hm x hx).1 hg).trans (hm x hx).2
            apply (div_le_iff₀ hpos).mpr
            linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*β by linarith [hβ.1])]
          have hinc : p.val ≤ C*(p.val/(lineTrace H v w s.history).F) := by
            rw [← mul_div_assoc,le_div_iff₀ hpos]
            dsimp [C]
            simpa only [mul_comm p.val] using mul_le_mul_of_nonneg_right hupper p.property.1
          simpa [ok,budget,charge,Mixed.total,Mixed.lineChance,lineTrace,htr,hc,mul_add]
            using And.intro (add_le_add h₀.1 hinc) (add_le_add hpre hstep)
        · simpa [ok,charge,Mixed.total,Mixed.lineChance,lineTrace,htr,hc] using h₀
      apply ih (fun y hy => hboard y (List.mem_cons_of_mem _ hy)) (pre ++ [x])
        (fun y hy => by rcases List.mem_append.mp hy with h|h
                        · exact hbpre y h
                        · simpa only [List.mem_singleton.mp h] using hx)
        (snoc_path reach step)
      cases step with
      | skip => simpa [ok,charge,Mixed.total,lineTrace] using h₀
      | failure p hg => exact cb p .failure (by decide) hg
      | success p hg _ => exact cb p .success (by decide) hg
  have start : ok (initial n).history := by
    simp [ok,charge,Mixed.total,lineTrace,initial]
    exact add_nonneg hC (mul_nonneg (by norm_num) hβ.1)
  have he := run order (initial n) o path hboard [] (by simp) (.nil _) start
  exact he.1.trans (mul_le_mul_of_nonneg_left he.2 (by dsimp [C];positivity))

private def restricted {n : ℕ} (active : State n → Point → Prop) (A : Finset Point)
    (s : State n) (x : Point) : Prop := active s x ∧ x ∈ A

private theorem restricted_at {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (A : Finset Point) (s : State n) (x : Point) (hx : x ∈ A) :
    compensatedRule (restricted active A) m raw s x = compensatedRule active m raw s x := by
  classical
  unfold compensatedRule probabilityRule restricted
  split_ifs <;> first | rfl | tauto

private theorem restricted_scan {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (A : Finset Point) (order : List Point)
    (h : ∀ x ∈ order, x ∈ A) (s : State n) :
    scan (compensatedRule (restricted active A) m raw) order s =
      scan (compensatedRule active m raw) order s := by
  classical
  induction order generalizing s with
  | nil => rfl
  | cons x tail ih =>
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [scan, scan]
    simp only [restricted_at active m raw A s x (h x (List.mem_cons_self ..)),hh]

/-- On the actual cancellation-controlled board scan, every pair pays the
off-line tolerance and one possible overshoot. Its joining line is charged
only when both observables retain factors there. -/
theorem criterion_moment (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ x, 0 ≤ m x)
    (S required take : Finset Point) (hS : S ⊆ board n) (hpos : ∀ i ∈ take, 0 < m i)
    (mask : Mask) (htake : ∀ i ∈ take, ∀ x, mask i x = false)
    (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β)
    (onLine : Finset Point → Bool) (bound : Finset Point → ℝ)
    (allow : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ x, Paper.col v w x →
      mask v x = false → mask w x = false → onLine {v,w} = true)
    (hline : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → onLine {v,w} = true →
      ∀ o : State n, Path (Paper.paperRule (policy H n ε m) m) order (initial n) o →
        total (lineChance v w) o.history ≤ bound {v,w}) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (fun o => terminal S required take m (masked (policy H n ε m) mask) o.history) ≤
      Real.exp (4 * ∑ u ∈ S.powersetCard 2, ((n:ℝ)^(-ε/2) + β +
        if onLine u then bound u else 0)) := by
  classical
  let P := policy H n ε m
  let A : State n → Point → Prop := restricted (Paper.enabled P m) (board n)
  have he := restricted_scan (Paper.enabled P m) m (Paper.raw P) (board n) order hboard (initial n)
  change (scan (compensatedRule (Paper.enabled P m) m (Paper.raw P)) order (initial n)).expect _ ≤ _
  rw [← he]
  apply moment A S required take m (Paper.raw P) (masked P mask) hm hpos (masked_bounds P mask)
  · intro i hi h x
    simp [masked,htake i hi]
  · intro s x p hp
    by_cases hx : x ∈ board n
    · rw [show A = restricted (Paper.enabled P m) (board n) from rfl,restricted_at _ _ _ _ _ _ hx] at hp
      exact ((Paper.trial_chance_le P m small.1 (hm x) hp).trans (hcap x hx)).trans hhalf
    · unfold A restricted compensatedRule probabilityRule at hp
      split at hp
      next h => exact (hx h.1.1.2).elim
      next => contradiction
  · intro o ho pair hpair
    rw [show A = restricted (Paper.enabled P m) (board n) from rfl,he] at ho
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hpair
    obtain ⟨v,w,hne,rfl⟩ := card_eq_two.mp hcard
    have hv : v ∈ S := hsub (by simp)
    have hw : w ∈ S := hsub (by simp)
    have c := charged_pair P m small mask S take v w (hS hv) (hS hw) (onLine {v,w})
      (allow v hv w hw hne) order o path
    refine c.trans (add_le_add (pairTrace_overshoot H ε m v w (hS hv) (hS hw) hne β hβ
      small.1 order (fun x hx => ⟨hm x,hcap x (hboard x hx)⟩) o path) ?_)
    cases hc : onLine {v,w}
    · simp
    · simpa using hline v hv w hw hne hc o path

private theorem product_lineTerm (P : Paper.Policy) (m : Point → ℝ) (a b : Point)
    (U : Finset Point) (h : List Visit) :
    (∏ i ∈ U, lineTerm P m a b i h) =
      terminal U U ∅ m (masked P (omitCarrier a b)) h * ∏ i ∈ U, m i := by
  rw [terminal,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  cases ht : tried i h <;> simp [lineTerm,terminalObs,observable,hi,ht]

/-- Fixed-line high moment after deleting this line from every variable.
The sole pathwise input on the line terms is their pointwise bound b. -/
private theorem line_sum_moment (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (S : Finset Point) (hS : S ⊆ board n) (hcol : ∀ i ∈ S, Paper.col a b i)
    (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β) (k : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ o ∈ (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).support id,
      ∀ i ∈ S, 0 ≤ lineTerm (policy H n ε m) m a b i o.history ∧
        lineTerm (policy H n ε m) m a b i o.history ≤ B) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (fun o => (∑ i ∈ S, lineTerm (policy H n ε m) m a b i o.history)^k) ≤
      Real.exp (4*(k.choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*((∑ i ∈ S, m i) + k*B)^k := by
  classical
  let P := policy H n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let δ := (n:ℝ)^(-ε/2)+β
  have hδ : 0 ≤ δ := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ
  apply sum_moment T S (fun i o => lineTerm P m a b i o.history) m k hB (Real.exp_pos _).le
    (fun i _ => hm i) ht
  intro U hu hk
  have allow : ∀ v ∈ U, ∀ w ∈ U, v ≠ w → ∀ x, Paper.col v w x →
      omitCarrier a b v x = false → omitCarrier a b w x = false → false = true := by
    intro v hv w hw hne x hx hm _
    have h := carrier_of_two (hcol v (hu hv)) (hcol w (hu hw)) hne hx
    simp [omitCarrier,h] at hm
  have hh := criterion_moment H ε m small hm U U ∅ (hu.trans hS) (by simp) (omitCarrier a b)
    (by simp) order hboard β hβ hhalf hcap (fun _ => false) (fun _ => 0) allow (by simp)
  have he : T.expect (fun o => terminal U U ∅ m (masked P (omitCarrier a b)) o.history) ≤
      Real.exp (4 * (U.card.choose 2 : ℝ)*δ) := by
    simpa [T,P,δ,card_powersetCard,mul_assoc,mul_add] using hh
  have hrw : (fun o : State n => ∏ i ∈ U, lineTerm P m a b i o.history) =
      (fun o => terminal U U ∅ m (masked P (omitCarrier a b)) o.history * ∏ i ∈ U, m i) := by
    funext o
    exact product_lineTerm ..
  rw [hrw,Tree.expect_scale]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hm i)
  apply he.trans (Real.exp_le_exp.mpr ?_)
  have hc : (U.card.choose 2 : ℝ) ≤ k.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 hk
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hδ

private theorem share_sum {n : ℕ} (P : Policy) (a b : Point) (h : List Visit)
    (hb : ∀ e ∈ h, e.point ∈ board n) :
    (∑ i ∈ (board n).filter (Paper.col a b), share P a b i h) = (Paper.lineTrace P.H a b h).S := by
  classical
  induction h with
  | nil => simp [share,Paper.lineTrace]
  | cons e past ih =>
    have ih' := ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))
    simp only [share,sum_add_distrib,ih']
    by_cases hd : e.result = .skipped
    · simp [hd,Paper.lineTrace]
    · have hboard := hb e (List.mem_cons_self ..)
      by_cases hc : Paper.col a b e.point <;> simp [hd,Paper.lineTrace,hc,hboard]

/-- Equation (118) for the actual cancellation test S, including the
last increment that triggers cancellation. The sitewise bound 2β and
every mixed-moment hypothesis have been discharged on the same scan. -/
private theorem lineTrace_moment (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (hab : a ≠ b) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β) (k : ℕ) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (fun o => (Paper.lineTrace (policy H n ε m).H a b o.history).S ^ k) ≤
      Real.exp (4*(k.choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*
        (Paper.lineMass n m a b + k*(2*β))^k := by
  classical
  let P := policy H n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let S := (board n).filter (Paper.col a b)
  have hS (i : Point) (hi : i ∈ S) : Paper.col a b i := (mem_filter.mp hi).2
  have hc (o : State n) (ho : o ∈ T.support id) (i : Point) (hi : i ∈ S) :=
    path_lineTerm P m a b i hab (hS i hi) β hβ hhalf small.1 order
      (fun x hx => ⟨hm x,hcap x (hboard x hx)⟩) o (path_of_support _ _ _ _ ho)
  have high := line_sum_moment H ε m small hm a b S (filter_subset _ _) hS order hboard
    β hβ hhalf hcap k (2*β) (by linarith) (fun o ho i hi => (hc o ho i hi).2)
  apply le_trans (expect_mono_support T ?_) high
  intro o ho
  have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
  have hb (e : Visit) (he : e ∈ o.history) : e.point ∈ board n := by
    have hh := List.mem_map_of_mem (f := Visit.point) he
    rw [path.history_points] at hh
    exact hboard _ (by simpa [initial] using hh)
  have equal : (Paper.lineTrace P.H a b o.history).S = ∑ i ∈ S, lineTerm P m a b i o.history := by
    rw [←share_sum P a b o.history hb]
    apply sum_congr rfl
    intro i hi
    exact (hc o ho i hi).1.symm
  exact le_of_eq (congrArg (fun z : ℝ => z^k) equal)

/-- Markov's inequality at any positive threshold for a single actual
running line test, with no probabilistic premises. Taking an even power
keeps it applicable to every real-valued integrand. -/
private theorem lineTrace_tail (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (hab : a ≠ b) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (fun o => if t < (Paper.lineTrace (policy H n ε m).H a b o.history).S then (1:ℝ) else 0) ≤
      Real.exp (4*((2*k).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*
        ((Paper.lineMass n m a b + (2*k:ℕ)*(2*β))/t)^(2*k) := by
  classical
  let T := scan (Paper.paperRule (policy H n ε m) m) order (initial n)
  let Y := fun o : State n => (Paper.lineTrace (policy H n ε m).H a b o.history).S
  have high := lineTrace_moment H ε m small hm a b hab order hboard β hβ hhalf hcap (2*k)
  have he := probability_le T (fun o => t < Y o) (fun o => Y o ^ (2*k))
    (pow_pos ht (2*k)) (fun o _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (fun o _ hh => pow_le_pow_left₀ ht.le hh.le _) high
  simpa only [div_pow,mul_div_assoc,T,Y] using he

private theorem log_six_decay {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.log (n:ℝ)^6 * (n:ℝ)^(-d)) atTop (𝓝 0) := by
  have H := (isLittleO_log_rpow_rpow_atTop (6:ℝ) hd).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change Real.log (n:ℝ)^(6:ℝ) / (n:ℝ)^d = _
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.rpow_natCast]
  rfl

private theorem choose_two_bound (j : ℕ) : (j.choose 2 : ℝ) ≤ (j:ℝ)^2 := by
  exact_mod_cast (show j.choose 2 ≤ j^2 by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left j (Nat.sub_le _ _)))

private theorem small_ratio {L M j β : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M ∧ M ≤ 2)
    (hj : 0 ≤ j) (hβ : 0 ≤ β) (hsmall : 4*j*β*L ≤ 1) :
    0 ≤ (M+j*(2*β))/(M+1/L) ∧ (M+j*(2*β))/(M+1/L) ≤ Real.exp (-(1/(6*L))) := by
  have hLp : 0 < L := by linarith
  have hM0 := hM.1
  have ht : 0 < M+1/L := by positivity
  have hstep : j*(2*β) ≤ 1/(2*L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ht3 : M+1/L ≤ 3 := by
    have := (div_le_one hLp).mpr hL
    linarith [hM.2]
  have hgap : (1/(6*L))*(M+1/L) ≤ 1/(2*L) := by
    calc
      _ ≤ (1/(6*L))*3 := mul_le_mul_of_nonneg_left ht3 (by positivity)
      _ = _ := by field_simp; ring
  refine ⟨div_nonneg (by positivity) ht.le,le_trans ?_ (Real.add_one_le_exp (-(1/(6*L))))⟩
  apply (div_le_iff₀ ht).mpr
  have htwo : 1/L = 2*(1/(2*L)) := by field_simp
  nlinarith only [hgap,hstep,htwo]

private theorem powers_scale {L M d β A : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hLA : 6*(A+1) ≤ L) (hM : 0 ≤ M ∧ M ≤ 2)
    (hδ : 0 ≤ d) (hβ : 0 ≤ β) (hcost : L^6*(d+β) ≤ 1/128) :
    let k := ⌈L^3⌉₊
    Real.exp (4*((2*k).choose 2 : ℝ)*(d+β))*((M+(2*k:ℕ)*(2*β))/(M+1/L))^(2*k) ≤
      Real.exp (L * (-A)) := by
  let k := ⌈L^3⌉₊
  let j := 2*k
  change Real.exp (4*(j.choose 2 : ℝ)*(d+β))*((M+(j:ℝ)*(2*β))/(M+1/L))^j ≤ _
  have hLp : 0 < L := by linarith
  have hcube : 1 ≤ L^3 := one_le_pow₀ hL
  have hk₁ : L^3 ≤ (k:ℝ) := Nat.le_ceil _
  have hk₂ : (k:ℝ) < L^3+1 := Nat.ceil_lt_add_one (by positivity)
  have hj : 2*L^3 ≤ (j:ℝ) ∧ (j:ℝ) ≤ 4*L^3 := by
    simp only [j,Nat.cast_mul,Nat.cast_ofNat]; constructor <;> linarith
  have hδβ := add_nonneg hδ hβ
  have hj2 : (j:ℝ)^2 ≤ (4*L^3)^2 := by gcongr; exact hj.2
  have hcoeff : 4*(j.choose 2:ℝ)*(d+β) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right ((choose_two_bound j).trans hj2) hδβ
    nlinarith only [h,hcost]
  have hL₄ : L^4 ≤ L^6 := pow_le_pow_right₀ hL (by omega)
  have hcβ : L^4*β ≤ 1/128 :=
    (mul_le_mul hL₄ (le_add_of_nonneg_left hδ) hβ (by positivity)).trans hcost
  have hsmall : 4*(j:ℝ)*β*L ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hj.2 (mul_nonneg hβ hLp.le)
    nlinarith only [h,hcβ]
  have hratio := small_ratio hL hM (Nat.cast_nonneg j) hβ hsmall
  have hpow := pow_le_pow_left₀ hratio.1 hratio.2 j
  rw [←Real.exp_nat_mul] at hpow
  have hscale : 1 + (j:ℝ)*(-(1/(6*L))) ≤ L*(-A) := by
    have hlarge := mul_le_mul_of_nonneg_right hLA (show 0 ≤ L^2 by positivity)
    have hlinear := mul_nonneg (sub_nonneg.mpr hL) hLp.le
    have hdivide : 1+A*L ≤ (j:ℝ)/(6*L) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hj.1,hlarge,hlinear,hcube]
    calc
      _ = 1 - (j:ℝ)/(6*L) := by ring
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.exp 1 * Real.exp ((j:ℝ)*(-(1/(6*L)))) :=
      mul_le_mul (Real.exp_le_exp.mpr hcoeff) hpow (pow_nonneg hratio.1 _) (Real.exp_pos _).le
    _ ≤ _ := by rw [←Real.exp_add]; exact Real.exp_le_exp.mpr hscale

/-- Uniform superpolynomial probability of exceeding a single line's
cancellation threshold. The threshold on n depends only on ε, C and A,
and the law may vary arbitrarily with n subject to its deterministic
site-probability and line-mass limits. -/
theorem line_failure_superpoly (H : ℕ) (ε C A : ℝ) (he : 0 < ε) (_hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ)
      (_ : Paper.Small (policy H n ε m) m n) (_ : ∀ i, 0 ≤ m i)
      (a b : Point) (_ : a ≠ b) (_ : Paper.lineMass n m a b ≤ 2)
      (order : List Point) (_ : ∀ x ∈ order, x ∈ board n)
      (β : ℝ) (_ : 0 ≤ β) (_ : β ≤ 1/2) (_ : β ≤ C*(n:ℝ)^(-ε))
      (_ : ∀ x ∈ board n, m x*(policy H n ε m).limit ≤ β),
      (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
        (fun o => if Paper.lineMass n m a b + 1/Real.log n <
          (Paper.lineTrace (policy H n ε m).H a b o.history).S then (1:ℝ) else 0) ≤
        (n:ℝ)^(-A) := by
  classical
  have hn := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd := log_six_decay (show 0 < ε/2 by linarith)
  have he' := (log_six_decay he).const_mul C
  have hboth := hd.add he'
  have hc : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ)^6 * (n:ℝ)^(-(ε/2)) +
        C*(Real.log (n:ℝ)^6*(n:ℝ)^(-ε)) < 1/128 :=
    hboth.eventually_lt_const (by norm_num)
  filter_upwards [hn.eventually_ge_atTop 1,hn.eventually_ge_atTop (6*(A+1)),hc,
    eventually_gt_atTop (0:ℕ)] with n hL hLA hc hn
  change 1 ≤ Real.log (n:ℝ) at hL
  change 6*(A+1) ≤ Real.log (n:ℝ) at hLA
  intro m small hm a b hab hm2 order hb β hβ hh hu hcap
  let L := Real.log (n:ℝ)
  let M := Paper.lineMass n m a b
  have hm0 : 0 ≤ M := sum_nonneg fun i _ => hm i
  have hcost : L^6 * ((n:ℝ)^(-ε/2)+β) ≤ 1/128 := by
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ L^6 by positivity)
    dsimp [L] at hu' ⊢
    rw [neg_div]
    nlinarith only [hc,hu']
  have ht : 0 < M+1/L := by
    have hpos : 0 < L := by linarith
    positivity
  have h := lineTrace_tail H ε m small hm a b hab order hb β hβ hh hcap ⌈L^3⌉₊ (M+1/L) ht
  apply h.trans
  refine (powers_scale hA hL hLA ⟨hm0,hm2⟩ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ hcost).trans_eq ?_
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]

private theorem quiet_afterwards (H : ℕ) {n : ℕ} (ε : ℝ) (m : Point → ℝ)
    (x : Point) (h : List Visit) :
    Paper.breaches n ε m (policy H n ε m) (⟨x,0,.skipped⟩::h) ↔
      Paper.breaches n ε m (policy H n ε m) h := by
  classical
  simp [Paper.breaches,Paper.lineTrace,Paper.pairTrace,Paper.pairIncrement]

private theorem terminal_breach (H : ℕ) {n : ℕ} (ε : ℝ) (m : Point → ℝ) (order : List Point) (o : State n)
    (path : Path (Paper.paperRule (policy H n ε m) m) order (initial n) o)
    (hc : Paper.occurred (policy H n ε m) o.history) :
    Paper.breaches n ε m (policy H n ε m) o.history := by
  let P := policy H n ε m
  let I := fun s : State n => Paper.occurred P s.history → Paper.breaches n ε m P s.history
  have init : I (initial n) := by simp [I,initial,Paper.occurred]
  apply path.invariant init ?_ hc
  intro x s s' he hs
  by_cases earlier : Paper.occurred P s.history
  · have stop := Paper.every_later_trial_skipped P m s earlier x
    cases he with
    | skip => exact fun _ => (quiet_afterwards H ε m x _).mpr (hs earlier)
    | failure p hp | success p hp _ =>
      change Paper.paperRule P m s x = some p at hp
      rw [stop] at hp
      contradiction
  · have child (e : Visit) (hit : Paper.occurred P (e::s.history)) :
        Paper.breaches n ε m P (e::s.history) := by
      exact (criterion_test H n ε m e s.history earlier).mp (hit.resolve_right earlier)
    cases he <;> exact child _

/-- Union bound on the actual stopping event, allowing the witnessing
ordered pair or line to depend on the terminal history. -/
theorem cancel_union (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (order : List Point) (B : ℝ) (hB : 0 ≤ B)
    (line : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b →
      (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
        (fun o => if Paper.lineMass n m a b+1/Real.log n <
          (Paper.lineTrace (policy H n ε m).H a b o.history).S then (1:ℝ) else 0) ≤ B)
    (pair : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b →
      (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
        (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace (policy H n ε m) a b o.history then (1:ℝ) else 0) ≤ B) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (fun o => Paper.cancelIndicator (policy H n ε m) o.history) ≤ 2*(n:ℝ)^4*B := by
  classical
  let P := policy H n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let D := ((board n) ×ˢ (board n)).filter (fun z => z.1 ≠ z.2)
  let f := fun (o : State n) (p : Point × Point) => if Paper.lineMass n m p.1 p.2+1/Real.log n <
      (Paper.lineTrace P.H p.1 p.2 o.history).S then (1:ℝ) else 0
  let g := fun (o : State n) (p : Point × Point) => if (n:ℝ)^(-ε/2) <
      Paper.pairTrace P p.1 p.2 o.history then (1:ℝ) else 0
  have nonneg (o : State n) (p : Point × Point) : 0 ≤ f o p+g o p := by
    dsimp [f,g]; split_ifs <;> norm_num
  have hpoint (o : State n) (ho : o ∈ T.support id) :
      Paper.cancelIndicator P o.history ≤ ∑ p ∈ D, (f o p + g o p) := by
    by_cases hc : Paper.occurred P o.history
    · obtain ⟨a,ha,b,hb,hne,hit⟩ := terminal_breach H ε m order o (path_of_support _ _ _ _ ho) hc
      have hp : (a,b) ∈ D := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hne⟩
      apply le_trans _ (single_le_sum (s:=D) (fun i _ => nonneg o i) hp)
      rw [Paper.cancelIndicator,ite_eq_left hc]
      rcases hit with h|h
      · simp only [f,g,P,ite_eq_left h]; split <;> norm_num
      · simp only [f,g,P,ite_eq_left h]; split <;> norm_num
    · simp [Paper.cancelIndicator,hc,sum_nonneg fun p _ => nonneg o p]
  calc
    _ ≤ T.expect (fun o => ∑ p ∈ D, (f o p+g o p)) := expect_mono_support T hpoint
    _ = ∑ p ∈ D, (T.expect (fun o => f o p) + T.expect (fun o => g o p)) := by
      rw [Tree.expect_sum]; apply sum_congr rfl; intro p _; exact T.expect_add _ _
    _ ≤ ∑ _p ∈ D, (B+B) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have hx := mem_product.mp h1
      exact add_le_add (line _ hx.1 _ hx.2 h2) (pair _ hx.1 _ hx.2 h2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcard : D.card ≤ n^4 := by
        apply (card_le_card (filter_subset _ _)).trans
        simp [board,pow_succ,mul_assoc]
      have hh := mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ (n:ℝ)^4 by exact_mod_cast hcard)
        (add_nonneg hB hB)
      linarith

end Wavefront.Sweep.Core

/-!
## Mixed moments with any cutoff

The same estimate applies to a list of distinct labels with or without
additional ledger weights. The unrooted bound controls the pair test.
One extra weight gives the rooted estimate used for retirement.
-/

namespace Wavefront.Sweep.Core

open JointScan JointScan.Mixed JointScan.Mixed.Groups Finset
open scoped Classical

/-- Distinct labels may be accompanied by any disjoint set of saved weights.
The bound uses the number of sites in the union. Zero-mass trials contribute
zero in expectation even on a tree with zero-probability branches. -/
theorem weighted_moment (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (l : List Tag) (hnd : (ids l).Nodup) (extra : Finset Point)
    (hdj : Disjoint extra (SiteSet l)) (hboard : extra ∪ SiteSet l ⊆ board n)
    (r : ℕ) (hk : (extra ∪ SiteSet l).card ≤ r)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n)
    (β B : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hB : 0 ≤ B)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β)
    (hline : ∀ a ∈ extra ∪ SiteSet l, ∀ b ∈ extra ∪ SiteSet l, a ≠ b →
      ∀ o : State n, Path (Paper.paperRule (policy H n ε m) m) order (initial n) o →
        total (lineChance a b) o.history ≤ B) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (fun o => (∏ v ∈ extra, (Paper.ledger (policy H n ε m) v o.history).weight) *
        eval (amplitude o.history) l) ≤
      Real.exp (4*(r.choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β+B)) * eval (fun t => m t.site) l := by
  let P := policy H n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let U := SiteSet l
  let V := Taken l
  have hVU : V ⊆ U := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mp ht).1)
  by_cases hpos : ∀ t ∈ l, 0 < m t.site
  · have noMask : masked P (fun _ _ => false) = Paper.raw P := by funext i h x; simp [masked]
    have cor := criterion_moment H ε m small hm (extra ∪ U) U V hboard
      (fun i hi => by
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hVU hi))
        exact hpos t ht) (fun _ _ => false) (by simp) order hb β hβ.1 hβ.2 hcap
      (fun _ => true) (fun _ => B) (by simp) (fun a ha b hb' hn _ => hline a ha b hb' hn)
    have hd := Nat.choose_le_choose 2 hk
    have cc : 0 ≤ (n:ℝ)^(-ε/2)+β+B := add_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _) hβ.1) hB
    have hc : T.expect (fun o => terminal (extra ∪ U) U V m (Paper.raw P) o.history) ≤
        Real.exp (4*(r.choose 2:ℝ)*((n:ℝ)^(-ε/2)+β+B)) := by
      rw [←noMask]
      apply cor.trans (Real.exp_le_exp.mpr ?_)
      simp only [ite_true,sum_const,card_powersetCard,nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right
        (show (((extra ∪ U).card.choose 2:ℕ):ℝ) ≤ r.choose 2 by exact_mod_cast hd) cc
      linarith
    have hw : 0 ≤ eval (fun t => m t.site) l := by
      rw [eval_sites _ m hnd]
      exact prod_nonneg fun i _ => hm i
    calc
      _ ≤ T.expect (fun o => terminal (extra ∪ U) U V m (Paper.raw P) o.history *
          eval (fun t => m t.site) l) := by
        apply expect_mono_support
        intro o ho
        apply le_of_eq
        have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
        let F := fun i => terminalObs U V m (Paper.raw P) i o.history
        have hf (t : Tag) (ht : t ∈ l) : amplitude o.history t = F t.site * m t.site := by
          have hmem : t.site ∈ U := List.mem_toFinset.mpr (List.mem_map_of_mem ht)
          have hiff := taken_iff hnd ht
          have hmne := (hpos t ht).ne'
          cases hp : t.pick
          · have hnot : t.site ∉ V := fun hh => (by simpa [hp] using hiff.mp hh : False)
            simp [amplitude,hp,F,terminal_chance (Paper.enabled P m) m (Paper.raw P) U V t.site
              hmem hnot hmne order o path,hmne]
          · simp [amplitude,hp,F,terminal_selection U V m (Paper.raw P) t.site (hiff.mpr hp),ite_mul,hmne]
        have hroot : (∏ v ∈ extra, F v) = ∏ v ∈ extra, (Paper.ledger P v o.history).weight := by
          apply prod_congr rfl
          intro v hv
          have hr : v ∉ U := disjoint_left.mp hdj hv
          have hnV : v ∉ V := fun h => hr (hVU h)
          simp [F,terminalObs,observable,hr,hnV,Paper.weight_eq]
        change (∏ v ∈ extra, (Paper.ledger P v o.history).weight) * eval (amplitude o.history) l =
          (∏ v ∈ extra ∪ U, F v) * eval (fun t => m t.site) l
        rw [eval_congr _ _ _ hf,eval_mul,eval_sites _ F hnd,prod_union hdj,hroot]
        exact (mul_assoc ..).symm
      _ = T.expect (fun o => terminal (extra ∪ U) U V m (Paper.raw P) o.history) *
          eval (fun t => m t.site) l := T.expect_scale _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hw
  · push Not at hpos
    obtain ⟨t,ht,hz⟩ := hpos
    have hm0 := le_antisymm hz (hm t.site)
    rw [eval_zero _ ht hm0,mul_zero]
    let f := fun o : State n => if t.site ∈ o.sites then (1:ℝ) else 0
    have hz : T.expect f = 0 := by
      change (scan (Paper.paperRule P m) order (initial n)).expect
        (fun o => if t.site ∈ o.sites then 1 else 0) = 0
      rw [←marginal_as_expect]
      change marginal (boardLaw (compensatedRule (Paper.enabled P m) m (Paper.raw P)) order) t.site = _
      rw [compensated_marginal]
      simp [hm0,Tree.expect_const]
    apply le_of_eq (null_payoff T f _ (fun o => by simp [f];split <;> norm_num) hz ?_)
    intro o ho hf
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    have hh := balance_on_path (Paper.enabled P m) m (Paper.raw P) t.site order o path
    have hnot : t.site ∉ o.sites := by simpa [f] using hf
    have hns : t.site ∉ Paper.selected o.history :=
      fun h => hnot ((Paper.terminal_coherent P m small order o path).selected_eq ▸ h)
    simp [hm0] at hh
    have he := eval_zero (amplitude o.history) ht (by simp [amplitude,hns,hh])
    simp [he]

private theorem label_sites {n : ℕ} (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n) :
    SiteSet l ⊆ board n := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact hl t ht

private theorem label_card {l : List Tag} (hnd : (ids l).Nodup) :
    (SiteSet l).card = l.length := by
  rw [SiteSet, List.toFinset_card_of_nodup hnd]
  exact List.length_map _

theorem distinct_moment (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (order : List Point) (hb : ∀ i ∈ order, i ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β)
    (tol : (n:ℝ)^(-ε/2) ≤ 1)
    (hC : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → Paper.lineHeight v w ≤ H →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → H < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n) (hnd : (ids l).Nodup) (K : ℕ) (hk : l.length ≤ K) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (fun o => eval (amplitude o.history) l) ≤
        Real.exp (4*(K.choose 2:ℝ)*(2+6/δ)) * eval (fun t => m t.site) l := by
  have hU : (∅ : Finset Point) ∪ SiteSet l ⊆ board n := by
    simpa using label_sites l hl
  have hc : ((∅ : Finset Point) ∪ SiteSet l).card ≤ K := by
    simpa [label_card hnd] using hk
  have hlb : ∀ a ∈ (∅ : Finset Point) ∪ SiteSet l, ∀ b ∈ (∅ : Finset Point) ∪ SiteSet l,
      a ≠ b → ∀ o : State n, Path (Paper.paperRule (policy H n ε m) m) order (initial n) o →
        total (lineChance a b) o.history ≤ 6/δ := by
    intro a ha b hb' hn o hp
    have h₁ := hU ha
    have h₂ := hU hb'
    have hs := short a h₁ b h₂ hn
    have hlong := long a h₁ b h₂ hn
    have h := line_chance_budget H ε m a b h₁ h₂ hn δ β hd hβ
      (hC a h₁ b h₂ hn) hs hlong small.1 (fun i hi => ⟨hm i, hcap i hi⟩) order hb o hp
    have hmass : Paper.lineMass n m a b + 1/Real.log n + 2*β ≤ 3 := by
      by_cases h : Paper.lineHeight a b ≤ H
      · linarith [hs h,hβ.2]
      · linarith [hlong (by omega),hβ.2]
    exact h.trans ((mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 2/δ)).trans_eq (by ring))
  have h := weighted_moment H ε m small hm l hnd ∅ (by simp) hU K hc order hb β (6/δ)
    hβ (by positivity) hcap hlb
  simp only [prod_empty, one_mul] at h
  have hw : 0 ≤ eval (fun t => m t.site) l := by
    rw [eval_sites _ m hnd]
    exact prod_nonneg fun i _ => hm i
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hw
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [hβ.2]

/-- All probabilistic estimates for the pair cancellation test are reduced
to the explicit finite sum of old/new site prices for a single witness
group. In particular its bound is never conditioned on preceding trials. -/
theorem pair_moment (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (order : List Point) (hb : ∀ i ∈ order, i ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β)
    (tol : (n:ℝ)^(-ε/2) ≤ 1)
    (hC : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → Paper.lineHeight v w ≤ H →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → H < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (u w : Point) (k : ℕ) {G : ℝ} (hG : 0 ≤ G)
    (cost : ∀ old ⊆ board n, old.card ≤ 3*k →
      ∑ g ∈ atoms n H u w, extension (cap β) m old (labels g) ≤ G) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (fun o => (Paper.pairTrace (policy H n ε m) u w o.history)^k) ≤
        Real.exp (4*((3*k).choose 2:ℝ)*(2+6/δ)) * G^k := by
  classical
  let P := policy H n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  have high := grouped_moment T (atoms n H u w) labels (board n) (fun t o => amplitude o.history t)
    m (cap β) k 3 (J := Real.exp (4*((3*k).choose 2:ℝ)*(2+6/δ)))
    (Real.exp_pos _).le hG (fun _ hg => labels_sites hg) (fun g _ => labels_length g)
    (fun i _ => hm i) (fun t _ => by cases h : t.pick <;> simp [cap,h,hβ.1]) ?_ ?_ cost
  · apply le_trans (expect_mono_support T ?_) high
    intro o ho
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    have hf := Paper.path_half small.1 (fun i hi => ⟨hm i,(hcap i hi).trans hβ.2⟩) path hb
      (by simp [initial,Paper.Half])
    have hn := trace_nonneg P u w o.history hf
    have h := witness_domination P m small u w order hb o path
    rw [witness_expansion] at h
    exact pow_le_pow_left₀ hn h k
  · intro o ho t ht
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    cases h : t.pick
    · simpa [amplitude,cap,h] using probability_cap P m t.site β hβ.1 small.1
        ⟨hm t.site,hcap t.site ht⟩ order o path
    · simp [amplitude,cap,h]
      split <;> norm_num
  · intro l hl hn hk
    exact distinct_moment H ε m small hm order hb β δ hβ hd hcap tol hC short long l hl hn (3*k) hk

/-- Mixed-moment estimate with the extra unmasked, unretired factor Z_v.
Every site in the label list is distinct and different from v. -/
theorem rooted_distinct (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (v : Point) (hv : v ∈ board n) (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n)
    (hne : v ∉ ids l) (hnd : (ids l).Nodup) (r : ℕ) (hk : l.length ≤ r)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n)
    (β B : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hB : 0 ≤ B)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β)
    (hline : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
      ∀ o : State n, Path (Paper.paperRule (policy H n ε m) m) order (initial n) o →
        total (lineChance a b) o.history ≤ B) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (rootedPay (policy H n ε m) v l) ≤
      Real.exp (4*((r+1).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β+B)) * eval (fun t => m t.site) l := by
  have hr : v ∉ SiteSet l := fun h => hne (List.mem_toFinset.mp h)
  have he : ({v} : Finset Point) ∪ SiteSet l = insert v (SiteSet l) := by simp
  have hb' : ({v} : Finset Point) ∪ SiteSet l ⊆ board n := by
    rw [he]
    exact insert_subset hv (label_sites l hl)
  have hk' : (({v} : Finset Point) ∪ SiteSet l).card ≤ r+1 := by
    rw [he,card_insert_of_notMem hr,label_card hnd]
    omega
  have h := weighted_moment H ε m small hm l hnd {v} (by simp [hr]) hb' (r+1) hk'
    order hb β B hβ hB hcap (by rw [he]; exact hline)
  simp only [prod_singleton] at h
  exact h

theorem rooted_word (H : ℕ) {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (policy H n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (v : Point) (hv : v ∈ board n) (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n)
    (hne : v ∉ ids l) (r : ℕ) (hk : l.length ≤ r)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n)
    (β B : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hB : 0 ≤ B)
    (hcap : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ β)
    (hline : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
      ∀ o : State n, Path (Paper.paperRule (policy H n ε m) m) order (initial n) o →
        total (lineChance a b) o.history ≤ B) :
    (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
      (rootedPay (policy H n ε m) v l) ≤
      Real.exp (4*((r+1).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β+B)) * extension (fun _ => 1) m ∅ l := by
  let l' := newTags ∅ l
  have hi : SiteSet l' ⊆ SiteSet l := by
    rintro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (newTags_mem ht).1)
  have hz : v ∉ ids l' := fun hh => hne (List.mem_toFinset.mp (hi (List.mem_toFinset.mpr hh)))
  have hs := Finset.insert_subset_insert v hi
  have hd := rooted_distinct H ε m small hm v hv l' (fun t ht => hl t (newTags_mem ht).1) hz
    (newTags_nodup l ∅) r ((newTags_length l ∅).trans hk) order hb β B hβ hB hcap
    (fun a ha b hb' => hline a (hs ha) b (hs hb'))
  rw [newTags_mass]
  apply le_trans _ hd
  apply expect_mono_support
  intro o ho
  have path := path_of_support (Paper.paperRule (policy H n ε m) m) order (initial n) o ho
  apply mul_le_mul_of_nonneg_left (eval_le_newTags _ _ _ ?_)
    (Paper.weight_nonneg _ _ _ (Paper.terminal_coherent _ _ small _ _ path).valid)
  intro t ht
  by_cases hp : t.pick = true
  · simp [amplitude,hp]; split <;> norm_num
  · have hh := probability_cap (policy H n ε m) m t.site β hβ.1 small.1
      ⟨hm _,hcap _ (hl t ht)⟩ order o path
    simpa [amplitude,hp] using And.intro hh.1 (hh.2.trans (by linarith [hβ.2] : β ≤ 1))

end Wavefront.Sweep.Core

namespace Wavefront.Sweep

open JointScan JointScan.Paper Finset

namespace Core

/-- Conditions for the scan with a prescribed cutoff. No risk, coverage
or lower bound on total mass is needed for the cancellation estimates. -/
structure Bounds (H : ℕ) (B δ : ℝ) (n : ℕ) (m : Point → ℝ) (order : List Point) : Prop where
  nodup : order.Nodup
  onBoard : ∀ x ∈ order, x ∈ board n
  nonneg : ∀ x, 0 ≤ m x
  cap : ∀ x ∈ board n, m x ≤ B / (n : ℝ)
  line : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → lineMass n m a b ≤ 2 - δ
  long : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → H < lineHeight a b → lineMass n m a b ≤ 1 - δ

noncomputable def process (H n : ℕ) (ε : ℝ) (m : Point → ℝ) (order : List Point) :=
  scan (paperRule (policy H n ε m) m) order (initial n)

noncomputable def law (H n : ℕ) (ε : ℝ) (m : Point → ℝ) (order : List Point) : BoardLaw n :=
  boardLaw (paperRule (policy H n ε m) m) order

end Core
end Wavefront.Sweep

/-! ## Cancellation for a fixed arbitrary cutoff

Only the cost of a short direction depends on the cutoff. The factor
three in the number of labels per witness is independent of it.
-/
namespace Wavefront.Sweep.Core
open JointScan JointScan.Mixed JointScan.Mixed.Groups JointScan.Paper.Pencils Finset Filter
open OrderedSweep (line_mass_height)
open scoped Classical Topology

variable (H : ℕ)

namespace Cancellation

private theorem markPrice_nonneg (m : Point → ℝ) (hm : ∀ i, 0 ≤ m i) (old : Finset Point)
    (j : Option Point) : 0 ≤ markPrice m old j := by
  cases j <;> simp only [markPrice]
  · norm_num
  · split <;> first | exact zero_le_one | exact hm _

private theorem choice_cost_bound {n : ℕ} {B : ℝ} {m : Point → ℝ} (hn : 0 < n)
    (hB : 0 < B) (hm : ∀ i, 0 ≤ m i) (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (u w i : Point) (hu : u ∈ board n)
    (hi : i ∈ board n) (hui : u ≠ i) (old : Finset Point) :
    ∑ j ∈ choices n H u w i, markPrice m old j ≤
      (old.card + (H:ℝ) + 2*B:ℝ) * charge (oldDirs u old) u i := by
  classical
  let E := oldDirs u old
  let W := witnessSites n u w i
  have h₀ := (charge_bounds E u i).1
  have hmass := (line_mass_height hn hB hcap u i hu hi hui)
  have markLine : (∑ j ∈ W, m j) ≤ Paper.lineMass n m u i := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hb,_,_,_,hc⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hb,hc⟩
    · exact fun j _ _ => hm j
  have hline : (∑ j ∈ W, m j) ≤ (2*B)*charge E u i := by
    apply markLine.trans (hmass.trans _)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (invHeight_le_charge _ _ _) (by positivity)
  by_cases hh : Paper.lineHeight u i ≤ H
  · simp only [choices,ite_eq_left hh,sum_singleton,markPrice]
    have hpos : (0:ℝ) < Paper.lineHeight u i := by exact_mod_cast Paper.height_positive hui
    have hhi : (Paper.lineHeight u i:ℝ) ≤ H := by exact_mod_cast hh
    have hsmall : 1 ≤ (H:ℝ)*invHeight u i := by
      rw [invHeight,←div_eq_mul_inv]
      exact (le_div_iff₀ hpos).2 (by linarith)
    exact hsmall.trans (mul_le_mul (by have := (Nat.cast_nonneg old.card : 0 ≤ (old.card:ℝ)); linarith : (H:ℝ) ≤ old.card + (H:ℝ) + 2*B)
      (invHeight_le_charge _ _ _) (by unfold invHeight; positivity) (by positivity))
  · simp only [choices,ite_eq_right hh]
    rw [sum_image (by intro a _ b _ he; exact Option.some.inj he)]
    change (∑ j ∈ W, if j ∈ old then (1:ℝ) else m j) ≤ _
    by_cases hold : oldJoin u i old
    · have hcharge : charge E u i = 1 := hit_charge hui hold
      rw [hcharge,mul_one] at hline ⊢
      have hpoint (j : Point) : (if j ∈ old then (1:ℝ) else m j) ≤ (if j ∈ old then 1 else 0)+m j := by
        split_ifs <;> linarith [hm j]
      apply (sum_le_sum (fun j _ => hpoint j)).trans
      rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hc : (W.filter (· ∈ old)).card ≤ old.card :=
        card_le_card (fun j hj => (mem_filter.mp hj).2)
      have hc' : ((W.filter (· ∈ old)).card:ℝ) ≤ old.card := by exact_mod_cast hc
      linarith
    · have no (j : Point) (hj : j ∈ W) : j ∉ old := by
        obtain ⟨_,hju,_,_,hc⟩ := mem_filter.mp hj
        exact fun ho => hold ⟨j,ho,hju.symm,hc⟩
      have hplain : (∑ j ∈ W, if j ∈ old then (1:ℝ) else m j) = ∑ j ∈ W, m j :=
        sum_congr rfl (fun j hj => ite_eq_right (no j hj))
      rw [hplain]
      exact hline.trans (mul_le_mul_of_nonneg_right (by have := (Nat.cast_nonneg old.card : 0 ≤ (old.card:ℝ)); linarith) h₀)

private theorem extension_cost_bound {n : ℕ} {B : ℝ} {m : Point → ℝ} (hn : 0 < n)
    (hB : 0 < B) (hm : ∀ i, 0 ≤ m i) (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (u w : Point) (hu : u ∈ board n)
    (hw : w ∈ board n) (β : ℝ) (hβ : 0 ≤ β) (old : Finset Point) :
    ∑ g ∈ atoms n H u w, extension (cap β) m old (labels g) ≤
      (old.card + (H:ℝ) + 2*B:ℝ)^2 * (β*old.card + (B/(n:ℝ))*
        ∑ i ∈ Paper.Pencils.offLine n u w,
          charge (oldDirs u old) u i * charge (oldDirs w old) w i) := by
  classical
  let S := Mixed.offLine n u w
  let z (p i : Point) := charge (oldDirs p old) p i
  let c : ℝ := old.card + (H:ℝ) + 2*B
  let bound : ℝ := B/(n:ℝ)
  have gc : 0 ≤ c := by dsimp [c]; positivity
  have gb : 0 ≤ bound := by dsimp [bound]; positivity
  rw [expand_extension]
  have point (i : Point) (hi : i ∈ S) :
      (if i ∈ old then β else m i) *
        ((∑ j ∈ choices n H u w i, markPrice m old j) *
          (∑ j ∈ choices n H w u i, markPrice m old j)) ≤
      c^2*((if i ∈ old then β else 0) + bound*(z u i*z w i)) := by
    obtain ⟨hib,hc⟩ := mem_filter.mp hi
    have hui : u ≠ i := by rintro rfl; exact hc (by simp [Paper.col])
    have hwi : w ≠ i := by rintro rfl; exact hc (by simp [Paper.col,mul_comm])
    have h₁ := choice_cost_bound H hn hB hm hcap u w i hu hib hui old
    have h₂ := choice_cost_bound H hn hB hm hcap w u i hw hib hwi old
    have hpair := mul_le_mul h₁ h₂ (sum_nonneg (fun j _ => markPrice_nonneg m hm old j))
      (mul_nonneg gc (charge_bounds _ _ _).1)
    change _ ≤ (c*z u i)*(c*z w i) at hpair
    by_cases ho : i ∈ old
    · simp only [ite_eq_left ho]
      have zu := charge_bounds (oldDirs u old) u i
      have zw := charge_bounds (oldDirs w old) w i
      change 0 ≤ z u i ∧ z u i ≤ 1 at zu
      change 0 ≤ z w i ∧ z w i ≤ 1 at zw
      apply (mul_le_mul_of_nonneg_left hpair hβ).trans
      have prod := mul_le_mul zu.2 zw.2 zw.1 (zero_le_one' ℝ)
      have hcap : z u i*z w i ≤ 1 := by simpa using prod
      have hn := mul_nonneg gb (mul_nonneg zu.1 zw.1)
      nlinarith [mul_le_mul_of_nonneg_left hcap (mul_nonneg hβ (sq_nonneg c)),
        mul_nonneg (sq_nonneg c) hn]
    · simp only [ite_eq_right ho,zero_add]
      apply (mul_le_mul_of_nonneg_left hpair (hm i)).trans
      have hcap := hcap i hib
      change m i ≤ bound at hcap
      have hzu : 0 ≤ z u i := (charge_bounds (oldDirs u old) u i).1
      have hzw : 0 ≤ z w i := (charge_bounds (oldDirs w old) w i).1
      nlinarith [mul_le_mul_of_nonneg_right hcap (mul_nonneg (sq_nonneg c) (mul_nonneg hzu hzw))]
  apply (sum_le_sum point).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul]
  change c^2*(_+bound*_) ≤ c^2*(_+bound*_)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
  have hS : S = Paper.Pencils.offLine n u w := by ext i; simp [S,Mixed.offLine,Paper.Pencils.offLine]
  rw [←hS]
  apply add_le_add _ (le_refl _)
  have hc : (S.filter (· ∈ old)).card ≤ old.card := card_le_card (fun i hi => (mem_filter.mp hi).2)
  simpa only [mul_comm β] using mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
    ((S.filter (· ∈ old)).card:ℝ) ≤ old.card) hβ

/-- For a fixed number of labels the extension cost decays uniformly in the roots. -/
private noncomputable def extensionCoeff (B : ℝ) (K : ℕ) : ℝ :=
  ((K:ℝ) + (H:ℝ) + 2*B)^2 * (B*K + B*overlapConstant (2*K))

private theorem extension_decay {n : ℕ} {B ε : ℝ} {m : Point → ℝ} (hn : 0 < n)
    (hB : 0 < B) (he : ε ≤ 1/10) (hm : ∀ i, 0 ≤ m i)
    (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (u w : Point) (hu : u ∈ board n) (hw : w ∈ board n)
    (K : ℕ) (old : Finset Point) (hK : old.card ≤ K) :
    ∑ g ∈ atoms n H u w, extension (cap (B*(n:ℝ)^(-ε))) m old (labels g) ≤
      extensionCoeff H B K * (n:ℝ)^(-ε) := by
  let β := B*(n:ℝ)^(-ε)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hr : (old.card:ℝ) ≤ K := by exact_mod_cast hK
  have hdirs (p : Point) : (oldDirs p old).card ≤ 2*K := (oldDirs_card p old).trans (by omega)
  have h := overlap_power n (2*K) hn u w hu hw _ _ (hdirs u) (hdirs w)
  let Z := ∑ i ∈ Paper.Pencils.offLine n u w,
    charge (oldDirs u old) u i * charge (oldDirs w old) w i
  have hz : 0 ≤ Z := sum_nonneg (fun i _ =>
    mul_nonneg (charge_bounds (oldDirs u old) u i).1 (charge_bounds (oldDirs w old) w i).1)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : B/(n:ℝ)*Z ≤ B*overlapConstant (2*K)*(n:ℝ)^(-ε) := by
    change Z/(n:ℝ) ≤ _ at h
    calc
      _ = B*(Z/(n:ℝ)) := by ring
      _ ≤ B*(overlapConstant (2*K)*(n:ℝ)^(-(1/10:ℝ))) :=
        mul_le_mul_of_nonneg_left h hB.le
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by unfold overlapConstant; positivity)
        exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  apply (extension_cost_bound H hn hB hm hcap u w hu hw β hβ old).trans
  change ((old.card:ℝ) + (H:ℝ) + 2*B)^2 * (β*old.card + B/(n:ℝ)*Z) ≤ _
  calc
    _ ≤ ((K:ℝ) + (H:ℝ) + 2*B)^2 * (β*K + B*overlapConstant (2*K)*(n:ℝ)^(-ε)) := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) (by linarith) _
      · exact add_le_add (mul_le_mul_of_nonneg_left hr hβ) hp
      · positivity
      · positivity
    _ = _ := by unfold extensionCoeff β; ring

private noncomputable def pairCoeff (B δ : ℝ) (r : ℕ) : ℝ :=
  Real.exp (4*((3*r).choose 2:ℝ)*(2+6/(δ/2))) * (extensionCoeff H B (3*r))^r

/-- A fixed high moment controls the failure probability of a single pair test. -/
private theorem pair_tail {n : ℕ} {B ε δ : ℝ} {m : Point → ℝ} (hn : 0 < n)
    (hB : 0 < B) (he : ε ≤ 1/10) (hd : 0 < δ)
    (hm : ∀ i, 0 ≤ m i) (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (small : Paper.Small (policy H n ε m) m n)
    (half : 0 ≤ B*(n:ℝ)^(-ε) ∧ B*(n:ℝ)^(-ε) ≤ 1/2)
    (scaled : ∀ x ∈ board n, m x * (policy H n ε m).limit ≤ B*(n:ℝ)^(-ε))
    (tol : (n:ℝ)^(-ε/2) ≤ 1) (hlog : 0 ≤ 1/Real.log n ∧ 1/Real.log n ≤ δ/2)
    (all : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → Paper.lineMass n m a b ≤ 2-δ)
    (long : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → H < Paper.lineHeight a b →
      Paper.lineMass n m a b ≤ 1-δ)
    (u w : Point) (hu : u ∈ board n) (hw : w ∈ board n)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n) (r : ℕ) :
    let P := policy H n ε m
    (scan (Paper.paperRule P m) order (initial n)).expect
      (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace P u w o.history then (1:ℝ) else 0) ≤
      pairCoeff H B δ r * (n:ℝ)^(-ε*r/2) := by
  classical
  let P := policy H n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let d := (n:ℝ)^(-ε/2)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd' : 0 < d := Real.rpow_pos_of_pos hn' _
  have g : 0 ≤ extensionCoeff H B (3*r)*(n:ℝ)^(-ε) := by
    unfold extensionCoeff overlapConstant
    positivity
  have high := pair_moment H ε m small hm order hb (B*(n:ℝ)^(-ε)) (δ/2) half
    (by positivity) scaled tol (fun _ _ _ _ _ => add_nonneg (sum_nonneg fun i _ => hm i) hlog.1)
    (fun v hv z hz hne _ => by linarith [all v hv z hz hne, hlog.2])
    (fun v hv z hz hne h => by linarith [long v hv z hz hne h, hlog.2])
    u w r g (fun old _ hcard => extension_decay H hn hB he hm hcap u w hu hw (3*r) old hcard)
  have prob := probability_le T (fun o => d < Paper.pairTrace P u w o.history)
    (fun o => (Paper.pairTrace P u w o.history)^r) (pow_pos hd' r)
    (fun o ho => pow_nonneg (trace_nonneg P u w o.history (Paper.path_half small.1
      (fun x hx => ⟨hm x,(scaled x hx).trans half.2⟩)
      (path_of_support (Paper.paperRule P m) order (initial n) o ho) hb (by simp [initial,Paper.Half]))) _)
    (fun _ _ hh => pow_le_pow_left₀ hd'.le hh.le _) high
  refine prob.trans_eq ?_
  unfold pairCoeff
  dsimp only [d]
  rw [mul_pow,←Real.rpow_natCast ((n:ℝ)^(-ε)),←Real.rpow_natCast ((n:ℝ)^(-ε/2)),
    ←Real.rpow_mul hn'.le,←Real.rpow_mul hn'.le]
  have hdiv : (n:ℝ)^(-ε*(r:ℝ))/(n:ℝ)^(-ε/2*(r:ℝ)) = (n:ℝ)^(-ε*(r:ℝ)/2) := by
    rw [←Real.rpow_sub hn']; congr 1; ring
  change _ = _ * (n:ℝ)^(-ε*(r:ℝ)/2)
  rw [←hdiv]
  ring

end Cancellation

/-- Uniform probability of a global cancellation. The size threshold is independent
of both the input masses and the deterministic visiting order. -/
theorem cancellation_bound {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point),
      (∀ x ∈ order, x ∈ board n) → (∀ x, 0 ≤ m x) →
      (∀ x ∈ board n, m x ≤ B / (n:ℝ)) →
      (∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → Paper.lineMass n m a b ≤ 2-δ) →
      (∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → H < Paper.lineHeight a b →
        Paper.lineMass n m a b ≤ 1-δ) →
      (scan (Paper.paperRule (policy H n ε m) m) order (initial n)).expect
        (fun o => Paper.cancelIndicator (policy H n ε m) o.history) ≤
          (n:ℝ)^(-(2:ℝ)) := by
  obtain ⟨r, hr⟩ := exists_nat_ge (16/ε)
  have heA : 1 + (-ε*r/2) ≤ -(7:ℝ) := by
    have := (div_le_iff₀ he).mp hr
    linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hβ := ((tendsto_rpow_neg_atTop he).comp hn).const_mul B
  have hlog : Tendsto (fun n : ℕ => 1 / Real.log (n:ℝ)) atTop (𝓝 0) := by
    simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hn)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hβ.eventually_lt_const (show B*0 < (1:ℝ)/2 by simp),
    ((tendsto_rpow_atTop (show 0 < 1-ε by linarith)).comp hn).eventually_gt_atTop 1,
    hlog.eventually_le_const (by positivity : 0 < δ/2),
    hn.eventually_ge_atTop (Cancellation.pairCoeff H B δ r),
    line_failure_superpoly H ε B 7 he hB.le (by norm_num)] with n hn2 hhalf hK hlog' hC hL
  intro m order hb hm hcap hall hlong
  have hn0 : 0 < n := by omega
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn2
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hnpos : 0 < (n:ℝ) := by linarith
  let β := B*(n:ℝ)^(-ε)
  have hh : 0 ≤ β ∧ β ≤ 1/2 := ⟨by dsimp [β]; positivity, hhalf.le⟩
  have scaled (x : Point) (hx : x ∈ board n) :
      m x * (policy H n ε m).limit ≤ β := by
    change m x * (n:ℝ)^(1-ε) ≤ β
    apply (mul_le_mul_of_nonneg_right (hcap x hx) (by positivity)).trans_eq
    rw [sub_eq_add_neg,Real.rpow_add hnpos,Real.rpow_one]
    dsimp [β]
    field_simp
  have small : Paper.Small (policy H n ε m) m n :=
    ⟨hK,fun x hx => ⟨hm x,(scaled x hx).trans_lt (by linarith [hh.2])⟩⟩
  have tol : (n:ℝ)^(-ε/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hln : 0 ≤ 1/Real.log (n:ℝ) ∧ 1/Real.log (n:ℝ) ≤ δ/2 :=
    ⟨div_nonneg zero_le_one (Real.log_nonneg hn1),hlog'⟩
  have bound := cancel_union H ε m order ((n:ℝ)^(-(7:ℝ))) (by positivity)
    (fun a ha b hb' hne => hL m small hm a b hne (by linarith [hall a ha b hb' hne])
      order hb β hh.1 hh.2 le_rfl scaled)
    (fun u hu w hw _ => by
      apply (Cancellation.pair_tail H hn0 hB he' hd hm hcap small hh scaled tol hln hall hlong
        u w hu hw order hb r).trans
      calc
        _ ≤ (n:ℝ)*(n:ℝ)^(-ε*r/2) := mul_le_mul_of_nonneg_right hC (by positivity)
        _ = (n:ℝ)^(1+(-ε*r/2)) := by rw [Real.rpow_add hnpos,Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 heA)
  refine bound.trans ?_
  have hscale : 2*(n:ℝ)^4 ≤ (n:ℝ)^5 := by
    calc
      _ ≤ (n:ℝ)*(n:ℝ)^4 := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right hscale (by positivity)).trans_eq
  rw [←Real.rpow_natCast (n:ℝ) 5,←Real.rpow_add hnpos]
  norm_num

end Wavefront.Sweep.Core

/-! ## Uniform line budgets, retirement and tagged words -/
namespace Wavefront.Sweep.Core

open JointScan JointScan.Paper JointScan.Mixed JointScan.Mixed.Groups Finset Filter
open scoped Topology Classical

open OrderedSweep.Words
open OrderedSweep (line_mass_height)
variable {H : ℕ}

theorem cap_covers {B ε δ : ℝ} {n : ℕ} (hn : 0 < n) {m : Point → ℝ} {order : List Point}
    (h : Bounds H B δ n m order) (x : Point) (hx : x ∈ board n) :
    m x * (policy H n ε m).limit ≤ capBound B ε n := by
  have hp : (0 : ℝ) < n := by positivity
  change m x * (n : ℝ)^(1-ε) ≤ _
  apply (mul_le_mul_of_nonneg_right (h.cap x hx) (Real.rpow_nonneg hp.le _)).trans_eq
  rw [capBound, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  field_simp

theorem eventually_small {B ε δ : ℝ} (_hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Bounds H B δ n m order →
      Small (policy H n ε m) m n ∧ ∀ x ∈ board n, 0 ≤ m x ∧ m x * (policy H n ε m).limit ≤ 1/2 := by
  have hlim := (tendsto_rpow_atTop (show 0 < 1-ε by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_gt_atTop 1,
    (cap_zero B he).eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with n hn hlim hcap
  intro m order h
  have hh (x : Point) (hx : x ∈ board n) := (cap_covers (ε := ε) hn h x hx).trans hcap
  exact ⟨⟨hlim, fun x hx => ⟨h.nonneg x, (hh x hx).trans_lt (by norm_num)⟩⟩,
    fun x hx => ⟨h.nonneg x, hh x hx⟩⟩

/-- Inverse-height and absolute bounds for the same line on any realization. -/
theorem line_budget {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Bounds H B δ n m order →
      ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → ∀ o : State n,
      Path (paperRule (policy H n ε m) m) order (initial n) o →
      total (lineChance v w) o.history ≤
        coeff δ * (2*B/(lineHeight v w : ℝ) + 1/Real.log n + 2*capBound B ε n) ∧
      total (lineChance v w) o.history ≤ coeff δ * 3 := by
  filter_upwards [eventually_gt_atTop 0, log_atTop.eventually_gt_atTop 0,
    inv_log_zero.eventually_le_const (show 0 < δ/2 by positivity),
    (cap_zero B he).eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_small (H := H) (δ := δ) hB he he'] with n hn hlog hrecip hcap hsmall
  intro m order h v hv w hw hne o hp
  have hβ : 0 ≤ capBound B ε n := by unfold capBound; positivity
  have hC : 0 ≤ lineMass n m v w + 1/Real.log n :=
    add_nonneg (sum_nonneg (fun x _ => h.nonneg x)) (by positivity)
  have hs : lineMass n m v w + 1/Real.log n ≤ 2-δ/2 := by
    linarith only [h.line v hv w hw hne, hrecip]
  have hh := line_chance_budget H ε m v w hv hw hne (δ/2) (capBound B ε n)
    (by positivity) ⟨hβ,hcap⟩ hC (fun _ => hs)
    (fun hlong => by linarith only [h.long v hv w hw hne hlong, hrecip])
    (hsmall m order h).1.1 (fun x hx => ⟨h.nonneg x, cap_covers (ε := ε) hn h x hx⟩)
    order h.onBoard o hp
  have hu := line_mass_height hn hB h.cap v w hv hw hne
  constructor
  · exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left hu _) _) (coeff_pos hd).le)
  · exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hs,hcap,hd]) (coeff_pos hd).le)

/-- Retirement requires a large risk on that path. The estimate is simultaneous
for all admissible orders and mass functions at each sufficiently large side. -/
theorem retirement_threshold {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Bounds H B δ n m order →
      ∀ v ∈ board n, ∀ o : State n, Path (paperRule (policy H n ε m) m) order (initial n) o →
      (ledger (policy H n ε m) v o.history).phase = .retired →
      (1-3*ε/2)*Real.log n ≤ riskAt v o.history := by
  let C := (((2*H+1)^2:ℕ) : ℝ) * (coeff δ * 3)
  have hth : Tendsto (fun n : ℕ => (1-capBound B ε n)*(1-ε)-C/Real.log n)
      atTop (𝓝 (1-ε)) := by
    have ha := ((tendsto_const_nhds (x := (1:ℝ))).sub (cap_zero B he)).mul_const (1-ε)
    simpa [div_eq_mul_inv,Function.comp_def] using
      ha.sub ((tendsto_inv_atTop_zero.comp log_atTop).const_mul C)
  filter_upwards [line_budget (H := H) hB he he' hd, eventually_small (H := H) (δ := δ) hB he he',
    hth.eventually_const_lt (show 1-3*ε/2 < 1-ε by linarith), log_atTop.eventually_gt_atTop 0,
    (cap_zero B he).eventually_lt_const zero_lt_one, eventually_gt_atTop 0]
    with n hlines hsmall hth hlog hcap hn
  intro m order h v hv o hp hret
  have hb (e : Visit) (he' : e ∈ o.history) : e.point ∈ board n := by
    have hh := List.mem_map_of_mem (f := Visit.point) he'
    rw [hp.history_points] at hh
    exact h.onBoard _ (by simpa [initial] using hh)
  have hs := (hsmall m order h).1
  have hss := short_budget (H := H) v o.history hb (terminal_coherent _ _ hs _ o hp).valid
    (coeff δ * 3) (mul_nonneg (coeff_pos hd).le (by norm_num))
    (fun w hw hne => (hlines m order h v hv w hw hne o hp).2)
  have hr := retired_risk_threshold (policy H n ε m) m v hv (capBound B ε n) hcap hs
    (cap_covers (ε := ε) hn h) order h.onBoard o hp hret
  change (1-capBound B ε n)*Real.log ((n:ℝ)^(1-ε))-shortAt H v o.history ≤ _ at hr
  rw [Real.log_rpow (by positivity : 0 < (n:ℝ))] at hr
  have hh := mul_le_mul_of_nonneg_right hth.le hlog.le
  rw [sub_mul _ (C / Real.log n), div_mul_cancel₀ _ hlog.ne', mul_assoc] at hh
  dsimp only [C] at hh
  linarith only [hh,hss,hr]

/-- Uniform mixed-moment bounds for a fixed word length. When the joining
lines have large primitive height, the multiplicative constant approaches one. -/
theorem word_bounds {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ)
    (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (m : Point → ℝ) (order : List Point), Bounds H B δ n m order →
    ∀ v ∈ board n, ∀ l : List Tag, (∀ t ∈ l, t.site ∈ board n) →
      v ∉ ids l → l.length ≤ r →
      (process H n ε m order).expect (rootedPay (policy H n ε m) v l) ≤
        C * extension (fun _ => 1) m ∅ l ∧
      (SweepApplication.SeparatedWord D v l →
        (process H n ε m order).expect (rootedPay (policy H n ε m) v l) ≤
          (1+η)*extension (fun _ => 1) m ∅ l) := by
  let A : ℝ := 4*((r+1).choose 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfar : Tendsto (fun D : ℕ => coeff δ * (2*B/(D : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2*B)).const_mul (coeff δ)
  have hDlim : Tendsto (fun D : ℕ => Real.exp (A*(coeff δ * (2*B/(D : ℝ))))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (A*0)).comp (hfar.const_mul A)
  obtain ⟨D,hD,heD⟩ := ((eventually_gt_atTop 0).and
    (hDlim.eventually_lt_const (show 1 < 1+η by linarith))).exists
  have hnoise : Tendsto (fun n : ℕ => (n:ℝ)^(-ε/2)) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_div] using
      (tendsto_rpow_neg_atTop (show 0 < ε/2 by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hcoeff : Tendsto (fun n : ℕ =>
      Real.exp (A*((n:ℝ)^(-ε/2)+capBound B ε n+farCost B ε δ D n))) atTop
      (𝓝 (Real.exp (A*(coeff δ*(2*B/(D : ℝ)))))) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
      (((hnoise.add (cap_zero B he)).add (far_limit B δ he D)).const_mul A)
  refine ⟨D, Real.exp (A*(2+coeff δ*3)), Real.exp_pos _, ?_⟩
  filter_upwards [hcoeff.eventually_lt_const heD, line_budget (H := H) hB he he' hd,
      eventually_small (H := H) (δ := δ) hB he he', (cap_zero B he).eventually_le_const
        (by norm_num : (0:ℝ)<1/2), hnoise.eventually_le_const zero_lt_one,
      log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0]
      with n hcoeff hlines hsmall hcap hnoise hlog hn
  intro m order h v hv l hl hne hklen
  have hsub : insert v (SiteSet l) ⊆ board n := by
    apply insert_subset hv
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hl _ ht
  have hβ : 0 ≤ capBound B ε n := by unfold capBound; positivity
  have hmass : 0 ≤ extension (fun _ => 1) m ∅ l := by
    rw [newTags_product]; exact prod_nonneg fun i _ => h.nonneg i
  have hb (L : ℝ) (hL : 0 ≤ L)
      (hbound : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
        ∀ o : State n, Path (paperRule (policy H n ε m) m) order (initial n) o →
          total (lineChance a b) o.history ≤ L) :
      (process H n ε m order).expect (rootedPay (policy H n ε m) v l) ≤
        Real.exp (A*((n:ℝ)^(-ε/2)+capBound B ε n+L)) * extension (fun _ => 1) m ∅ l :=
    rooted_word H ε m (hsmall m order h).1 h.nonneg v hv l hl hne r hklen order
      h.onBoard (capBound B ε n) L ⟨hβ,hcap⟩ hL (cap_covers (ε := ε) hn h) hbound
  constructor
  · refine (hb (coeff δ*3) (mul_nonneg (coeff_pos hd).le (by norm_num))
      (fun a ha b hb' hab o hp => (hlines m order h _ (hsub ha) _ (hsub hb') hab o hp).2)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hmass
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hA
    linarith only [hcap,hnoise]
  · intro hsep
    have hL : 0 ≤ farCost B ε δ D n := by
      unfold farCost
      exact mul_nonneg (coeff_pos hd).le (by positivity)
    apply (hb (farCost B ε δ D n) hL ?_).trans (mul_le_mul_of_nonneg_right hcoeff.le hmass)
    intro a ha b hb' hab o hp
    apply (hlines m order h _ (hsub ha) _ (hsub hb') hab o hp).1.trans
    have hH : (D : ℝ) ≤ lineHeight a b := by exact_mod_cast (hsep a ha b hb' hab).le
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*B)
      (by exact_mod_cast hD : 0 < (D:ℝ)) hH
    exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left hdiv _) _) (coeff_pos hd).le

end Wavefront.Sweep.Core

namespace Wavefront.Sweep.Core

variable {H : ℕ}

open JointScan JointScan.Paper JointScan.Mixed.Groups Finset Filter
open PairWords SplitMomentSum
open scoped Classical Topology

section Moments

variable {B ε δ : ℝ} {n : ℕ} {m : Point → ℝ} {order : List Point}

/- Each site is charged once in a word of pairs, even when it occurs in
several factors. The random factors depend on the scan through its history. -/
private noncomputable def pairFee (m : Point → ℝ) (l : List Pair) (q : Pair) : ℝ :=
  OrderedSweep.Exc.productCost m (seen l) q

private theorem price_eq (m : Point → ℝ) (l : List Pair) (hne : ∀ q ∈ l, q.1 ≠ q.2) :
    price (pairFee m) l = ∏ z ∈ seen l, m z := by
  induction l with
  | nil => simp [seen, price]
  | cons q l ih =>
    have hq := hne q (by simp)
    rw [price, ih (fun t ht => hne t (by simp [ht]))]
    by_cases h1 : q.1 ∈ seen l <;> by_cases h2 : q.2 ∈ seen l <;>
      simp [seen, pairFee, OrderedSweep.Exc.productCost, OrderedSweep.Exc.cost, h1, h2, hq, mul_assoc]

private noncomputable def term (q : Pair) (o : State n) : ℝ :=
  amplitude o.history ⟨q.1,true⟩ * amplitude o.history ⟨q.2,false⟩

private theorem term_payoff (l : List Pair) (o : State n) :
    payoff term l o = eval (amplitude o.history) (tags l) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [payoff, tags, eval, term, ih, mul_assoc]

private theorem prior_valid (h : Bounds H B δ n m order) (v : Point)
    {q : Pair} (hq : q ∈ priorPairs order v) : AdmissiblePair n v q := by
  have ⟨ha,hb,hc⟩ := prior_endpoints order v q.1 q.2 hq
  have ⟨hab,hav,hbv⟩ := prior_distinct v order h.nodup hq
  exact ⟨h.onBoard _ ha, h.onBoard _ hb, hav.symm, hbv.symm, hab, hc⟩

private theorem prior_bound (h : Bounds H B δ n m order) {v : Point} (ok : Eligible ((1-2*ε)*Real.log n) m order v) :
    (∑ q ∈ priorPairs order v, m q.1 * m q.2) ≤ (1-2*ε) * Real.log n := by
  obtain ⟨l,t,he,hp⟩ := ok
  have hn := h.nodup
  rw [he] at hn ⊢
  rw [prior_mass_eq hn]
  exact hp

private theorem regular_bound (h : Bounds H B δ n m order) {v : Point} (ok : Eligible ((1-2*ε)*Real.log n) m order v)
    (D : ℕ) (l : List Pair) :
    (∑ q ∈ (priorPairs order v).filter (fun q => ¬flag v D l q), pairFee m l q) ≤
      (1-2*ε) * Real.log n := by
  apply le_trans _ (prior_bound h ok)
  calc
    _ = ∑ q ∈ (priorPairs order v).filter (fun q => ¬flag v D l q), m q.1 * m q.2 := by
      apply sum_congr rfl
      intro q hq
      have hf := (mem_filter.mp hq).2
      have h₁ : q.1 ∉ seen l := fun he => hf (Or.inl (Or.inl he))
      have h₂ : q.2 ∉ seen l := fun he => hf (Or.inr (Or.inl he))
      simp [pairFee, OrderedSweep.Exc.productCost, OrderedSweep.Exc.cost, h₁, h₂]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun q _ _ =>
      mul_nonneg (h.nonneg q.1) (h.nonneg q.2))

private theorem exceptional_bound (hn : 0 < n) (hB : 0 < B) (hd : 0 < δ)
    (h : Bounds H B δ n m order) {v : Point} (hv : v ∈ board n)
    (D r : ℕ) (l : List Pair) (hl : admissible (priorPairs order v) l) (hlen : l.length ≤ r) :
    (∑ q ∈ (priorPairs order v).filter (flag v D l), pairFee m l q) ≤ OrderedSweep.Exc.budget B (2*r) D := by
  have hs : seen l ⊆ board n := seen_subset l (fun q hq =>
    ⟨(prior_valid h v (hl q hq)).board_left, (prior_valid h v (hl q hq)).board_right⟩)
  have hx := OrderedSweep.Exc.exceptional_extension hn hB h.nonneg h.cap
    (fun a ha b hb hab => (h.line a ha b hb hab).trans (sub_le_self _ hd.le))
    v hv (seen l) hs D (priorPairs order v) (fun q hq => by
      have a := prior_valid h v hq
      exact ⟨a.board_left, a.board_right, a.root_left, a.root_right, a.line⟩)
  apply le_trans _ (hx.trans (OrderedSweep.Exc.budget_mono hB D ((seen_card l).trans (Nat.mul_le_mul_left 2 hlen))))
  apply le_of_eq (sum_congr _ (fun _ _ => rfl))
  ext q
  simp [flag]

private noncomputable def saved (P : Policy) (v : Point) (o : State n) :=
  (ledger P v o.history).weight

private theorem risk_expansion (h : Bounds H B δ n m order)
    (hs : Small (policy H n ε m) m n) (v : Point) (o : State n)
    (ho : o ∈ (process H n ε m order).support id) :
    riskAt v o.history = ∑ q ∈ priorPairs order v, term q o := by
  have hp := path_of_support (paperRule (policy H n ε m) m) order (initial n) o ho
  have he := (terminal_coherent (policy H n ε m) m hs _ o hp).selected_eq
  rw [risk_on_path _ v _ h.nodup o hp, he]
  rfl

private theorem moment_bound (hn : 0 < n) (hB : 0 < B) (hd : 0 < δ)
    (h : Bounds H B δ n m order) (hs : Small (policy H n ε m) m n)
    {v : Point} (hv : v ∈ board n) (ok : Eligible ((1-2*ε)*Real.log n) m order v)
    (D r : ℕ) (η C : ℝ)
    (hη : 0 < η) (hC : 0 ≤ C) (hR : 0 ≤ (1-2*ε) * Real.log n)
    (words : ∀ l : List Tag, (∀ t ∈ l, t.site ∈ board n) → v ∉ ids l → l.length ≤ 2*r →
      (process H n ε m order).expect (rootedPay (policy H n ε m) v l) ≤
        C * extension (fun _ => 1) m ∅ l ∧
      (SweepApplication.SeparatedWord D v l →
        (process H n ε m order).expect (rootedPay (policy H n ε m) v l) ≤
          (1+η) * extension (fun _ => 1) m ∅ l)) :
    let R := (1-2*ε) * Real.log n
    (process H n ε m order).expect (fun o => saved (policy H n ε m) v o * (riskAt v o.history)^r) ≤
      (1+η)*R^r + C*((R + OrderedSweep.Exc.budget B (2*r) D)^r - R^r) := by
  let R := (1-2*ε) * Real.log n
  have hx := SplitMomentSum.moment (process H n ε m order) (priorPairs order v) term
    (saved (policy H n ε m) v) (pairFee m) (flag v D) r (1+η) C R (OrderedSweep.Exc.budget B (2*r) D)
    (by linarith) hC hR (OrderedSweep.Exc.budget_nonneg hB _ _)
    (fun l q => mul_nonneg (OrderedSweep.Exc.cost_nonneg h.nonneg _ _) (OrderedSweep.Exc.cost_nonneg h.nonneg _ _))
    (by
      intro l hl hlen
      have hpair (q) (hq : q ∈ l) : AdmissiblePair n v q := prior_valid h v (hl q hq)
      have hseen : seen l ⊆ (board n).erase v := seen_subset l (fun q hq =>
        ⟨mem_erase.mpr ⟨(hpair q hq).root_left.symm,(hpair q hq).board_left⟩,
         mem_erase.mpr ⟨(hpair q hq).root_right.symm,(hpair q hq).board_right⟩⟩)
      have hsite (t : Tag) (ht : t ∈ tags l) : t.site ∈ board n := by
        apply (erase_subset _ _).trans' hseen
        rw [←tag_sites]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem ht)
      have hnot : v ∉ ids (tags l) := by
        intro hh
        have hmem : v ∈ seen l := by rw [←tag_sites]; exact List.mem_toFinset.mpr hh
        exact notMem_erase v _ (hseen hmem)
      have he := words (tags l) hsite hnot (by rw [tags_length, hlen])
      have hprice : extension (fun _ => 1) m ∅ (tags l) = price (pairFee m) l := by
        rw [newTags_product, sdiff_empty, tag_sites, price_eq m l (fun q hq => (hpair q hq).distinct)]
      have hpay : (fun o : State n => saved (policy H n ε m) v o * payoff term l o) =
          rootedPay (policy H n ε m) v (tags l) := by
        funext o
        rw [term_payoff]
        rfl
      rw [hpay]
      rw [hprice] at he
      by_cases hdirty : dirty (flag v D) l
      · rw [ite_eq_left hdirty, mul_comm (price (pairFee m) l) C]
        exact he.1
      · rw [ite_eq_right hdirty, mul_comm (price (pairFee m) l) (1+η)]
        apply he.2
        change ∀ a ∈ insert v (ids (tags l)).toFinset, ∀ b ∈ insert v (ids (tags l)).toFinset,
          a ≠ b → _
        rw [tag_sites]
        exact clean_heights v D l (fun q hq =>
          ⟨(hpair q hq).root_left, (hpair q hq).distinct, (hpair q hq).line⟩) hdirty)
    (fun l _ _ => regular_bound h ok D l)
    (fun l hl hh => exceptional_bound hn hB hd h hv D r l hl hh.le)
  apply le_trans _ hx
  apply expect_le_of_support
  intro o ho
  exact le_of_eq (by rw [risk_expansion h hs v o ho])

end Moments

end Wavefront.Sweep.Core

namespace Wavefront.Sweep.Core

variable {H : ℕ}

open JointScan JointScan.Paper Finset Filter
open scoped Classical Topology

/-! ## Retirement

The order enters the regular part of the moment estimate only through the
prefix bound. The exceptional part is bounded independently of the side.
Taking the side large for each fixed moment, then choosing the moment for
the desired precision, gives a uniform bound on the mass lost at one site.
-/

private theorem risk_moments {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε)
    (he' : ε ≤ 1/10) (hd : 0 < δ) (r : ℕ) {d : ℝ} (hd' : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Bounds H B δ n m order →
      ∀ v ∈ board n, Eligible ((1-2*ε)*Real.log n) m order v →
        (process H n ε m order).expect
        (fun o => saved (policy H n ε m) v o * (riskAt v o.history)^r) ≤
          ((1-2*ε)*Real.log n)^r + d*(Real.log n)^r := by
  let a := 1-2*ε
  have ha : 0 < a := by unfold a; linarith
  let η := d / (2*(a^r+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,C,hC,hwords⟩ := word_bounds (H := H) hB he he' hd (2*r) hη
  let E := OrderedSweep.Exc.budget B (2*r) D
  have h0 : Tendsto (fun n : ℕ => E / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop OrderedSweep.Words.log_atTop
  have hlim : Tendsto (fun n : ℕ =>
      (1+η)*a^r + C*((a + E / Real.log n)^r - a^r)) atTop (𝓝 ((1+η)*a^r)) := by
    simpa using (tendsto_const_nhds (x := (1+η)*a^r)).add
      ((((tendsto_const_nhds (x := a)).add h0).pow r).sub_const (a^r) |>.const_mul C)
  have hstrict : (1+η)*a^r < a^r+d := by
    have hh : η*(2*(a^r+1)) = d := by unfold η; field_simp
    linarith
  filter_upwards [hlim.eventually_lt_const hstrict, hwords, eventually_small (H := H) (δ := δ) hB he he',
    eventually_gt_atTop 0, OrderedSweep.Words.log_atTop.eventually_gt_atTop 0] with n happ hw hs hn hlog
  intro m order h v hv ok
  have hf := moment_bound hn hB hd h (hs m order h).1 hv ok D r η C hη hC.le
    (mul_nonneg ha.le hlog.le) (hw m order h v hv)
  apply hf.trans
  have hh := mul_le_mul_of_nonneg_right happ.le (pow_nonneg hlog.le r)
  have heq : a*Real.log n+E = (a+E/Real.log n)*Real.log n := by field_simp
  change (1+η)*(a*Real.log n)^r + C*((a*Real.log n+E)^r-(a*Real.log n)^r) ≤
    (a*Real.log n)^r + d*(Real.log n)^r
  rw [heq, mul_pow, mul_pow]
  linarith only [hh]

private theorem risk_nonneg (v : Point) (past : List Visit) (h : valid past) : 0 ≤ riskAt v past := by
  induction past with
  | nil => exact le_rfl
  | cons e past ih =>
    apply add_nonneg (ih ((valid_cons _ _).mp h).2)
    split
    · exact le_rfl
    · unfold pairRiskCharge;split
      · exact mul_nonneg (h e (List.mem_cons_self ..)).1 (Nat.cast_nonneg _)
      · exact le_rfl

private noncomputable def retiredUnit {n : ℕ} (P : Policy) (v : Point) (o : State n) : ℝ :=
  if (ledger P v o.history).phase = .retired then (ledger P v o.history).weight else 0

private theorem retirement_bound {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε)
    (he' : ε ≤ 1/10) (hd : 0 < δ) {e : ℝ} (he0 : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Bounds H B δ n m order →
      ∀ v ∈ board n, Eligible ((1-2*ε)*Real.log n) m order v →
        (process H n ε m order).expect (retiredUnit (policy H n ε m) v) < e := by
  let a := 1-2*ε
  let c := 1-3*ε/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hc : 0 < c := by unfold c; linarith
  have hac : a < c := by unfold a c; linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hc.le) ((div_lt_one hc).mpr hac)
  obtain ⟨r,hre⟩ := (hpow.eventually_lt_const he0).exists
  rw [div_pow] at hre
  have hgap := (div_lt_iff₀ (pow_pos hc r)).mp hre
  let d := (e*c^r-a^r)/2
  have hd' : 0 < d := by unfold d; linarith
  filter_upwards [risk_moments (H := H) hB he he' hd r hd', retirement_threshold (H := H) hB he he' hd,
      OrderedSweep.Words.log_atTop.eventually_gt_atTop 0, eventually_small (H := H) (δ := δ) hB he he']
      with n hm hret hl hs
  intro m order h v hv ok
  let P := policy H n ε m
  have hM := hm m order h v hv ok
  have hMk : (process H n ε m order).expect (retiredUnit P v) * (c*Real.log n)^r ≤
      (process H n ε m order).expect (fun o => saved P v o * (riskAt v o.history)^r) := by
    rw [← Tree.expect_scale]
    apply expect_le_of_support
    intro o ho
    have hp := path_of_support (paperRule P m) order (initial n) o ho
    have hg := (terminal_coherent P m (hs m order h).1 _ o hp).valid
    have hZ := Paper.weight_nonneg P v o.history hg
    unfold retiredUnit saved
    split
    next hh =>
      have hthreshold := hret m order h v hv o hp hh
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc.le hl.le) hthreshold r) hZ
    next => simpa only [zero_mul] using mul_nonneg hZ (pow_nonneg (risk_nonneg v _ hg) r)
  have hlarge := hMk.trans hM
  change _ ≤ (a*Real.log n)^r + d*(Real.log n)^r at hlarge
  rw [mul_pow, mul_pow, ← add_mul, ← mul_assoc] at hlarge
  have hcancel := (mul_le_mul_iff_left₀ (pow_pos hl r)).mp hlarge
  apply (mul_lt_mul_iff_left₀ (pow_pos hc r)).mp
  change (process H n ε m order).expect (retiredUnit P v) * c^r < e * c^r
  dsimp [d] at hcancel
  linarith

end Wavefront.Sweep.Core

namespace Wavefront.Sweep.Core

variable {H : ℕ}

open JointScan JointScan.Paper Finset Filter
open scoped Classical Topology

/-! ## Expected loss and extraction of a legal set -/

section Loss

variable {B ε δ : ℝ} {n : ℕ} {m : Point → ℝ} {order : List Point}

/-- Each omitted site's lost mass is controlled by its retirement and by the
single global cancellation event. Coverage is needed here to rule out a
site that was never visited. -/
private theorem site_estimate (h : Bounds H B δ n m order)
    (hs : Small (policy H n ε m) m n)
    (half : ∀ x ∈ board n, 0 ≤ m x ∧ m x * (policy H n ε m).limit ≤ 1/2)
    {v : Point} (hv : v ∈ board n) :
    let P := policy H n ε m
    let T := process H n ε m order
    let lost := T.expect (fun o => if tried v o.history then 0 else
      stoppedWeight (untilTrial (raw P) v) o.history * m v)
    0 ≤ lost ∧ (v ∈ order → lost ≤ (T.expect (retiredUnit P v) +
      T.expect (fun o => cancelIndicator P o.history) * (2*P.limit)) * m v) := by
  let P := policy H n ε m
  let T := process H n ε m order
  have path (o : State n) (ho : o ∈ T.support id) :=
    path_of_support (paperRule P m) order (initial n) o ho
  constructor
  · apply le_trans (le_of_eq (Tree.expect_const T 0).symm)
    apply expect_le_of_support
    intro o ho
    have hg := (terminal_coherent P m hs order o (path o ho)).valid
    rw [weight_eq]
    split
    · exact le_rfl
    · exact mul_nonneg (Paper.weight_nonneg P v _ hg) (h.nonneg v)
  · intro hm
    rw [← Tree.expect_scale, ← Tree.expect_add, ← Tree.expect_scale]
    apply expect_le_of_support
    intro o ho
    have hp := path o ho
    have hg := (terminal_coherent P m hs order o hp).valid
    have hw := Paper.weight_nonneg P v o.history hg
    have hr : 0 ≤ retiredUnit P v o := by
      unfold retiredUnit
      split <;> first | exact hw | exact le_rfl
    have hc : 0 ≤ cancelIndicator P o.history * (2*P.limit) := by
      have hK : 1 < P.limit := hs.1
      unfold cancelIndicator
      split <;> positivity
    rw [weight_eq]
    by_cases ht : tried v o.history = true
    · rw [ite_eq_left ht]
      exact mul_nonneg (add_nonneg hr hc) (h.nonneg v)
    rw [ite_eq_right ht]
    apply mul_le_mul_of_nonneg_right _ (h.nonneg v)
    by_cases hz : (ledger P v o.history).weight = 0
    · exact hz.trans_le (add_nonneg hr hc)
    rcases skipped_nonzero P m hs order v hv hm o hp
      (Bool.eq_false_iff.mpr ht) hz with hret | hcancel
    · change _ ≤ retiredUnit P v o + _
      rw [retiredUnit, ite_eq_left hret]
      exact le_add_of_nonneg_right hc
    · have hhalf := path_half hs.1 half hp h.onBoard (by simp [initial, Half])
      apply le_trans _ (le_add_of_nonneg_left hr)
      rw [cancelIndicator, ite_eq_left (cancelled_implies_occurred P v _ hcancel), one_mul]
      exact weight_le_two_limit P v _ hs.1 hhalf

/-- Per-site deficit equals the stopped weight on paths that skipped that site. -/
private theorem deficit_eq (P : Policy) (v : Point) :
    let T := scan (paperRule P m) order (initial n)
    m v - marginal (boardLaw (n := n) (paperRule P m) order) v =
      T.expect (fun o => if tried v o.history then 0 else
        stoppedWeight (untilTrial (raw P) v) o.history * m v) := by
  let T := scan (paperRule P m) order (initial n)
  let f := fun o : State n => stoppedWeight (untilTrial (raw P) v) o.history * m v
  have hmean : T.expect f = m v := by
    dsimp only [T,f]
    rw [Tree.expect_scale, stoppedWeight_mean _ _ (denominator P m v)]
    simp [initial,stoppedWeight]
  dsimp only
  rw [paperRule, compensated_marginal]
  nth_rw 1 [← hmean]
  change T.expect f - T.expect (fun o => if tried v o.history then f o else 0) =
    T.expect (fun o => if tried v o.history then 0 else f o)
  rw [← Tree.expect_sub]
  congr 1
  funext o
  by_cases hh : tried v o.history = true <;> simp [hh]

/-- A single law simultaneously approximates every eligible site, including
when other sites have uncontrolled prefix risks or are never scanned. -/
theorem local_marginals (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Bounds H B δ n m order →
      ∀ v ∈ board n, marginal (law H n ε m order) v ≤ m v ∧
        (Eligible ((1-2*ε)*Real.log n) m order v →
          (1-τ) * m v ≤ marginal (law H n ε m order) v) := by
  have hdecay : Tendsto (fun n : ℕ => 2 * (n : ℝ)^(-(1+ε))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < 1+ε by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  have ht : 0 < τ/2 := by positivity
  filter_upwards [eventually_gt_atTop 0, eventually_small (H := H) (δ := δ) hB he he',
    retirement_bound (H := H) hB he he' hd ht, cancellation_bound H hB he he' hd,
    hdecay.eventually_le_const ht] with n hn hs hr hc hscale
  intro m order h
  let P := policy H n ε m
  let T := process H n ε m order
  have hcancel : T.expect (fun o => cancelIndicator P o.history) * (2*P.limit) ≤ τ/2 := by
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlim : P.limit = (n:ℝ)^(1-ε) := rfl
    rw [hlim]
    apply (mul_le_mul_of_nonneg_right
      (hc m order h.onBoard h.nonneg h.cap h.line h.long) (by positivity)).trans
    apply le_trans _ hscale
    rw [← mul_assoc, mul_comm _ (2:ℝ), mul_assoc, ← Real.rpow_add hpos]
    exact le_of_eq (by ring_nf)
  intro v hv
  have hsite := site_estimate h (hs m order h).1 (hs m order h).2 (v := v) hv
  have hdef := deficit_eq (n := n) (m := m) (order := order) P v
  change m v - marginal (law H n ε m order) v =
    T.expect (fun o => if tried v o.history then 0 else
      stoppedWeight (untilTrial (raw P) v) o.history * m v) at hdef
  refine ⟨sub_nonneg.mp (hsite.1.trans_eq hdef.symm), fun ok => ?_⟩
  have hret := hr m order h v hv ok
  obtain ⟨l,t,hlt,_⟩ := ok
  have hupper := hsite.2 (by rw [hlt]; simp)
  have hc : T.expect (retiredUnit P v) +
      T.expect (fun o => cancelIndicator P o.history) * (2*P.limit) ≤ τ :=
    (add_le_add hret.le hcancel).trans_eq (by ring)
  have hsub := hdef.trans_le (hupper.trans (mul_le_mul_of_nonneg_right hc (h.nonneg v)))
  linarith only [hsub]

end Loss
end Wavefront.Sweep.Core

/-! ## Automatic parameters and the local selection theorem -/

namespace Wavefront.Sweep

open JointScan JointScan.Paper Finset Filter
open scoped Topology Classical

variable {B A ρ τ R : ℝ} {n : ℕ} {m : Point → ℝ} {L : List Point}

private noncomputable def slack (B : ℝ) : ℝ := (1 - B / ((cutoff B : ℝ)+1)) / 2

/-- The probability distribution used by the public theorems. Values of
m outside the grid may be arbitrary, so we take its nonnegative part. -/
noncomputable def law (B ρ : ℝ) (n : ℕ) (m : Point → ℝ) (L : List Point) : BoardLaw n :=
  Core.law (cutoff B) n (exponent ρ) (fun x => max (m x) 0) L

private theorem slack_pos (B : ℝ) : 0 < slack B := by
  have hh : B / ((cutoff B : ℝ)+1) < 1 :=
    (div_lt_one (by positivity)).mpr (Nat.lt_floor_add_one B)
  exact half_pos (sub_pos.mpr hh)

private theorem bounded (hB : 0 < B) (h : Capacity B A n m) (hn : 0 < n)
    (hs : B / (n:ℝ) ≤ slack B) (hd : L.Nodup) (hi : ∀ x ∈ L, x ∈ board n) :
    Core.Bounds (cutoff B) B (min (2-A) (slack B)) n (fun x => max (m x) 0) L := by
  have cap (x : Point) (hx : x ∈ board n) : max (m x) 0 ≤ B / (n:ℝ) :=
    max_le (h.site x hx).2 (by positivity)
  refine ⟨hd,hi,fun _ => le_max_right _ _,cap,?_,?_⟩
  · intro a ha b hb hab
    have hh := h.line a ha b hb hab
    suffices he : lineMass n (fun x => max (m x) 0) a b = lineMass n m a b by
      rw [he]
      linarith only [hh,min_le_left (2-A) (slack B)]
    exact sum_congr rfl fun v hv => max_eq_left (h.site v (mem_filter.mp hv).1).1
  · intro a _ b _ hab hh
    have ht : (cutoff B:ℝ) + 1 ≤ lineHeight a b := by exact_mod_cast hh
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (lineMass_tally _ a b hab (B / (n:ℝ)) (by positivity) cap).trans
    calc
      _ ≤ ((n:ℝ)/((cutoff B:ℝ)+1)+1) * (B/n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact add_le_add_left (div_le_div_of_nonneg_left hn'.le (by positivity) ht) _
      _ = B/((cutoff B:ℝ)+1) + B/n := by field_simp
      _ ≤ _ := by
        have hmin := min_le_right (2-A) (slack B)
        unfold slack at *
        linarith only [hs,hmin]

private theorem restrict_eligible (h : Capacity B A n m) (hd : L.Nodup)
    (hi : ∀ x ∈ L, x ∈ board n) {v : Point} (hv : Eligible R m L v) :
    Eligible R (fun x => max (m x) 0) L v := by
  obtain ⟨l,t,he,hp⟩ := hv
  rw [he,List.nodup_append] at hd
  refine ⟨l,t,he,le_trans (le_of_eq ?_) hp⟩
  rw [pairMass_eq_pairRisk _ _ _ hd.1,pairMass_eq_pairRisk _ _ _ hd.1]
  have ok (x : Point) (hx : x ∈ l.toFinset) : max (m x) 0 = m x :=
    max_eq_left (h.site x (hi x (by rw [he]; simp [List.mem_toFinset.mp hx]))).1
  unfold pairRisk
  congr 1
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  simp only [pairProduct,ok x hx,ok y hy]

/-- The size threshold is independent of the order, weights, chosen
site, and any objective. The lower estimate is local to the site's
prefix. No risk control at any other site is required. -/
theorem marginals (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (L : List Point),
      Capacity B A n m → L.Nodup → (∀ x ∈ L, x ∈ board n) →
      ∀ v ∈ board n, marginal (law B ρ n m L) v ≤ m v ∧
        (Eligible (ρ * Real.log n) m L v →
          (1-τ) * m v ≤ marginal (law B ρ n m L) v) := by
  have he : 0 < exponent ρ := lt_min (by norm_num) (half_pos (sub_pos.mpr hρ))
  have hs : 0 < min (2-A) (slack B) := lt_min (sub_pos.mpr hA) (slack_pos B)
  have he' : exponent ρ ≤ 1/10 := min_le_left _ _
  have hr : ρ ≤ 1-2*exponent ρ := by
    unfold exponent
    linarith only [min_le_right (1/10:ℝ) ((1-ρ)/2)]
  have hc := Core.local_marginals (H := cutoff B) hB he he' hs hτ
  filter_upwards [eventually_gt_atTop 0, hc,
    (tendsto_const_div_atTop_nhds_zero_nat B).eventually_le_const (slack_pos B)]
    with n hn hu hb
  intro m L h hd hi v hv
  have hp := hu _ L (bounded hB h hn hb hd hi) v hv
  rw [max_eq_left (h.site v hv).1] at hp
  refine ⟨hp.1,fun ok => hp.2 ?_⟩
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact (restrict_eligible h hd hi ok).mono (mul_le_mul_of_nonneg_right hr hl)

end Wavefront.Sweep

/-! ## Applications -/

namespace Wavefront.Sweep

open JointScan JointScan.Paper Finset Filter
open scoped Topology Classical

variable {B A ρ τ η : ℝ}

theorem marginal_nonneg {n : ℕ} (D : BoardLaw n) (v : Point) : 0 ≤ marginal D v :=
  sum_nonneg (fun S hS => mul_nonneg (D.nonneg S hS) (by split <;> norm_num))

/-- Nonnegative scores may vary with the board. A certificate is needed
only at scored sites of positive mass. Every other site may still appear
in the scan. Each choice of score has its own legal witness. -/
theorem weighted_sweep (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (L : List Point),
      Capacity B A n m → L.Nodup → (∀ x ∈ L, x ∈ board n) →
      ∀ G ⊆ board n, (∀ v ∈ G, 0 < m v → Eligible (ρ * Real.log n) m L v) →
        ∀ w : Point → ℝ, (∀ v ∈ G, 0 ≤ w v) →
        ∃ S ∈ (law B ρ n m L).support, Legal n S ∧
          (1-τ) * (∑ v ∈ G, w v * m v) ≤ ∑ v ∈ G, if v ∈ S then w v else 0 := by
  filter_upwards [marginals hB hA hρ hτ] with n hu
  intro m L h hd hi G hG hgood w hw
  apply weighted_witness _ G w m τ hw
  intro v hv
  rcases (h.site v (hG hv)).1.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]; exact marginal_nonneg _ _
  · exact (hu m L h hd hi v (hG hv)).2 (hgood v hv hp)

/-- A fixed distribution keeps almost all mass on any certified subset.
Outside it the full target mass is charged as an error. In particular,
uncertified sites of total mass o(n) preserve the asymptotic coefficient. -/
theorem loss_with_exceptions (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (L : List Point),
      Capacity B A n m → L.Nodup → (∀ x ∈ L, x ∈ board n) →
      ∀ G ⊆ board n, (∀ v ∈ G, 0 < m v → Eligible (ρ * Real.log n) m L v) →
        let loss := (∑ x ∈ board n, m x) - (law B ρ n m L).mean
        0 ≤ loss ∧ loss ≤ (∑ x ∈ board n \ G, m x) + τ * ∑ x ∈ G, m x := by
  filter_upwards [marginals hB hA hρ hτ] with n hu
  intro m L h hd hi G hG hgood
  have hm := hu m L h hd hi
  dsimp only
  rw [← sum_marginals, ← sum_sub_distrib]
  refine ⟨sum_nonneg (fun v hv => sub_nonneg.mpr (hm v hv).1),?_⟩
  rw [← sum_sdiff hG, mul_sum]
  apply add_le_add (sum_le_sum (fun v _ => sub_le_self _ (marginal_nonneg _ _)))
  apply sum_le_sum
  intro v hv
  rcases (h.site v (hG hv)).1.eq_or_lt with hz | hp
  · rw [← hz, mul_zero, zero_sub]
    exact neg_nonpos.mpr (marginal_nonneg _ _)
  · linarith only [(hm v (hG hv)).2 (hgood v hv hp)]

/-- Uniform relative error. No positive lower bound on the total mass is needed. -/
theorem relative_loss (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1) (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (L : List Point),
      Capacity B A n m → Schedule n m L (ρ * Real.log n) →
      let mass := ∑ x ∈ board n, m x
      0 ≤ mass - (law B ρ n m L).mean ∧ mass - (law B ρ n m L).mean ≤ τ * mass := by
  filter_upwards [loss_with_exceptions hB hA hρ hτ] with n hu
  intro m L h hs
  simpa using hu m L h hs.nodup hs.inside (board n) (Subset.refl _) hs.good

theorem loss_bound (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (L : List Point),
      Capacity B A n m → Schedule n m L (ρ * Real.log n) →
      let mass := ∑ x ∈ board n, m x
      0 ≤ mass - (law B ρ n m L).mean ∧ mass - (law B ρ n m L).mean ≤ η * n := by
  filter_upwards [eventually_gt_atTop 0,relative_loss hB hA hρ (div_pos hη hB)] with n hn hu
  intro m L h hs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmass : (∑ x ∈ board n, m x) ≤ B*n := by
    apply (sum_le_sum (fun x hx => (h.site x hx).2)).trans
    simp only [board, sum_const, nsmul_eq_mul, card_product, card_range, Nat.cast_mul]
    exact le_of_eq (by field_simp)
  refine ⟨(hu _ _ h hs).1,(hu _ _ h hs).2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left hmass (div_pos hη hB).le).trans_eq
  field_simp

/-- Uniform ordered sweep. No restriction on grid divisibility, support
size, or deterministic order beyond its risk certificate. -/
theorem ordered_sweep (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (L : List Point),
      Capacity B A n m → Schedule n m L (ρ * Real.log n) →
      ∃ S : Finset Point, Legal n S ∧ (∑ x ∈ board n, m x) - η*n ≤ (S.card:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,loss_bound hB hA hρ (half_pos hη)] with n hn hu
  intro m L h hs
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := (hu m L h hs).2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hη) hn')
  obtain ⟨S,hS,hsize⟩ := (law B ρ n m L).witness
    (show (∑ x ∈ board n, m x) - η*n < _ by linarith only [ht])
  exact ⟨S,hS,hsize.le⟩

/-- Clock version with no list in the statement. A chart, a phase number
or a lexicographic key may serve as the clock. Equal times are charged
conservatively in the hypothesis, even if the implementation breaks ties. -/
theorem clock_sweep {α : Type*} [LinearOrder α]
    (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (time : Point → α), Capacity B A n m →
      (∀ v ∈ board n, 0 < m v →
        pairRisk v m ((board n).filter (fun x => 0 < m x ∧ time x ≤ time v ∧ x ≠ v))
          ≤ ρ * Real.log n) →
      ∃ S : Finset Point, Legal n S ∧ (∑ x ∈ board n, m x) - η*n ≤ (S.card:ℝ) := by
  filter_upwards [ordered_sweep hB hA hρ hη] with n hu
  intro m time h hr
  obtain ⟨L,hs⟩ := schedule_of_clock time hr
  exact hu m L h hs

/-- Along any family of instances of diverging side length the expected
shortfall is little-o of that side. The indexing filter need not be atTop. -/
theorem expected_loss_vanishes {ι : Type*} {F : Filter ι}
    (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1)
    (side : ι → ℕ) (masses : ι → Point → ℝ) (orders : ι → List Point)
    (diverges : Tendsto side F atTop)
    (h : ∀ᶠ i in F, Capacity B A (side i) (masses i) ∧
      Schedule (side i) (masses i) (orders i) (ρ * Real.log (side i))) :
    Tendsto (fun i => ((∑ v ∈ board (side i), masses i v) -
      (law B ρ (side i) (masses i) (orders i)).mean) / (side i : ℝ)) F (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [h, diverges.eventually (loss_bound hB hA hρ zero_lt_one)] with i hi hb
    exact hl.trans_le (div_nonneg (hb _ _ hi.1 hi.2).1 (Nat.cast_nonneg _))
  · intro e he
    filter_upwards [h, diverges.eventually (eventually_gt_atTop 0),
      diverges.eventually (loss_bound hB hA hρ (half_pos he))] with i hi hn hb
    have hp : 0 < (side i : ℝ) := by exact_mod_cast hn
    exact (div_lt_iff₀ hp).mpr
      ((hb _ _ hi.1 hi.2).2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp))

/-- Absorb uniform discretization errors in the line load, ordered risk and
total mass. Every fixed coefficient below the asymptotic mass is attained. -/
theorem density {B A ρ M C c : ℝ}
    (hB : 0 < B) (hA : A < 2) (hρ : ρ < 1) (hc : c < M)
    (inputs : ∀ᶠ n : ℕ in atTop, ∃ (m : Point → ℝ) (L : List Point),
      Capacity B (A + C / n) n m ∧ Schedule n m L (ρ * Real.log n + C) ∧
        M*n - C ≤ ∑ x ∈ board n, m x) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset Point, Legal n S ∧ c*n ≤ (S.card:ℝ) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have line := hn.const_mul_atTop (show 0 < (2-A)/2 by linarith)
  have risk := hl.const_mul_atTop (show 0 < (1-ρ)/2 by linarith)
  have mass := hn.const_mul_atTop (show 0 < (M-c)/2 by linarith)
  have sweep := ordered_sweep hB (show (A+2)/2 < 2 by linarith) (show (ρ+1)/2 < 1 by linarith)
    (show 0 < (M-c)/2 by linarith)
  filter_upwards [inputs, hn.eventually_gt_atTop 0, line.eventually_ge_atTop C,
    risk.eventually_ge_atTop C, mass.eventually_ge_atTop C, sweep] with n hin hn' ha hr hm hs
  obtain ⟨m,L,hcap,horder,htot⟩ := hin
  have hline : A + C / (n:ℝ) ≤ (A+2)/2 := by
    have := (div_le_iff₀ hn').mpr ha
    linarith
  have hrisk : ρ * Real.log n + C ≤ (ρ+1)/2 * Real.log n := by
    change C ≤ (1-ρ)/2 * Real.log n at hr
    linarith
  obtain ⟨S,hlegal,hsize⟩ := hs m L
    ⟨hcap.site, fun a ha b hb hab => (hcap.line a ha b hb hab).trans hline⟩ (horder.mono hrisk)
  exact ⟨S,hlegal,le_trans (by linarith only [hm,htot]) hsize⟩

end Wavefront.Sweep

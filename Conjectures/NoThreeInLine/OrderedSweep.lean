import Conjectures.NoThreeInLine.DensityGain.JointScanActualWord
import Conjectures.NoThreeInLine.DensityGain.JointScanCancellation
import Conjectures.NoThreeInLine.DensityGain.PairWordGeometry

/-!
# A compensated scan in any predetermined order

The order and the masses may change with the side length. All the hypotheses
in `Admissible` concern the input, before any trials are run. The cutoff at
primitive height 3 comes from `JointScan.Paper.criterion`. The two capacity
bounds leave a fixed positive margin for the short and long lines.
-/

namespace Wavefront.OrderedSweep

open JointScan JointScan.Paper Finset Filter

/-- Visit every site exactly once. For a prefix ending immediately before
`v`, count each collinear pair of earlier sites once, with its product mass. -/
structure Admissible (B ε δ : ℝ) (n : ℕ) (m : Point → ℝ) (order : List Point) : Prop where
  nodup : order.Nodup
  mem : ∀ x, x ∈ order ↔ x ∈ board n
  nonneg : ∀ x, 0 ≤ m x
  cap : ∀ x ∈ board n, m x ≤ B / (n : ℝ)
  line : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → lineMass n m a b ≤ 2 - δ
  long : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → 3 < lineHeight a b → lineMass n m a b ≤ 1 - δ
  prefixRisk : ∀ (v : Point) (l t : List Point), order = l ++ v :: t →
    PairFamilyBound.pairMass v m l ≤ (1 - 2 * ε) * Real.log n

theorem Admissible.onBoard {B ε δ : ℝ} {n : ℕ} {m : Point → ℝ} {order : List Point}
    (h : Admissible B ε δ n m order) : ∀ x ∈ order, x ∈ board n :=
  fun x hx => (h.mem x).mp hx

noncomputable def process (n : ℕ) (ε : ℝ) (m : Point → ℝ) (order : List Point) :=
  scan (paperRule (criterion n ε m) m) order (initial n)

/-- Distribution of the legal sets returned by this particular scan. -/
noncomputable def law (n : ℕ) (ε : ℝ) (m : Point → ℝ) (order : List Point) : BoardLaw n :=
  boardLaw (paperRule (criterion n ε m) m) order

end Wavefront.OrderedSweep

/-! The cost of exceptional pairs is bounded uniformly in the grid side and sweep order.
Only the pointwise cap, the line capacity and the number of earlier endpoints enter. -/
namespace Wavefront.OrderedSweep.Exc
open JointScan JointScan.Paper JointScan.Paper.Pencils Finset
open ExceptionalPairMass (bad)
open scoped Classical

noncomputable def cost (m : Point → ℝ) (old : Finset Point) (x : Point) : ℝ :=
  if x ∈ old then 1 else m x

theorem cost_nonneg {m : Point → ℝ} (hm : ∀ x, 0 ≤ m x) (old : Finset Point) (x : Point) : 0 ≤ cost m old x := by
  unfold cost; split_ifs
  · norm_num
  · exact hm x

private theorem cost_sum {m : Point → ℝ} (hm : ∀ x, 0 ≤ m x) (old S : Finset Point) :
    (∑ x ∈ S, cost m old x) ≤ (∑ x ∈ S, m x)+old.card := by
  calc
    _ ≤ ∑ x ∈ S, (m x + if x ∈ old then (1:ℝ) else 0) := by
      apply sum_le_sum; intro x _
      unfold cost
      split_ifs <;> linarith [hm x]
    _ = (∑ x ∈ S, m x) + ((S ∩ old).card:ℝ) := by simp [sum_add_distrib]
    _ ≤ _ := by
      gcongr
      exact inter_subset_right

private theorem low_card (n D : ℕ) (a : Point) (ha : a ∈ board n) :
    ((board n).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)).card ≤
      (2*D+1)^2*(n+1) := by
  have he := exceptional_count n a ha (square D)
  apply (card_le_card (t := (board n).filter (fun x => Pencils.prim a x ∈ square D)) _).trans
  · simpa only [square,card_product,side_card,pow_two] using he
  · intro x hx
    obtain ⟨hb,hax,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb,mem_square ((height_eq hax).symm.trans_le hd)⟩

private theorem low_mass {n : ℕ} {m : Point → ℝ} {B : ℝ} (hn : 0 < n) (hB : 0 < B)
    (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ)) (D : ℕ) (a : Point) (ha : a ∈ board n) :
    (∑ x ∈ (board n).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D), m x)
      ≤ 2*B*(2*(D:ℝ)+1)^2 := by
  let S := (board n).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)
  have hc : (S.card:ℝ) ≤ (2*(D:ℝ)+1)^2*((n:ℝ)+1) := by exact_mod_cast low_card n D a ha
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _x ∈ S, B/(n:ℝ) := sum_le_sum (fun x hx => hcap x (mem_filter.mp hx).1)
    _ = (S.card:ℝ)*(B/(n:ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).2
      linear_combination B * (2*(D:ℝ)+1)^2 * hn'

private theorem union_bound {α : Type*} [DecidableEq α] (S T : Finset α) (m : α → ℝ)
    (hm : ∀ a, 0 ≤ m a) : (∑ a ∈ S ∪ T, m a) ≤ (∑ a ∈ S, m a) + ∑ a ∈ T, m a := by
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := m)
  linarith [sum_nonneg (s := S ∩ T) (fun a _ => hm a)]

private theorem cover_bound {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (L : α → Finset β) (m : β → ℝ) (hm : ∀ b, 0 ≤ m b) :
    (∑ b ∈ A.biUnion L, m b) ≤ ∑ a ∈ A, ∑ b ∈ L a, m b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (union_bound _ _ m hm).trans (add_le_add_right ih _)

private theorem bad_mass {n : ℕ} {m : Point → ℝ} {B : ℝ} (hn : 0 < n) (hB : 0 < B)
    (hm : ∀ x, 0 ≤ m x) (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (v : Point) (hv : v ∈ board n) (old : Finset Point) (ho : old ⊆ board n) (D : ℕ) :
    (∑ x ∈ (board n).filter (fun x => bad old v x D), cost m old x) ≤
      (B+1)*old.card+(old.card+1)*(2*B*(2*(D:ℝ)+1)^2) := by
  let anchors := insert v old
  let L (a : Point) := (board n).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)
  let G := (board n).filter (fun x => bad old v x D)
  have hsub : G ⊆ old ∪ anchors.biUnion L := by
    intro x hx
    obtain ⟨hb,hh⟩ := mem_filter.mp hx
    rcases hh with h | ⟨a,ha,hh⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hb,hh⟩⟩)
  have hu : (∑ x ∈ G, m x) ≤
      (∑ x ∈ old, m x) + ∑ a ∈ anchors, ∑ x ∈ L a, m x := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hm x)).trans
    exact (union_bound _ _ _ hm).trans
      (add_le_add_right (cover_bound anchors L _ hm) _)
  have ho' : (∑ x ∈ old, m x) ≤ old.card * B := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have bound (x : Point) (hx : x ∈ old) : m x ≤ B :=
      (hcap x (ho hx)).trans (div_le_self hB.le hn')
    simpa using sum_le_sum bound
  have hL : (∑ a ∈ anchors, ∑ x ∈ L a, m x) ≤
      (old.card+1)*(2*B*(2*(D:ℝ)+1)^2) := by
    apply (sum_le_sum (g := fun _ => 2*B*(2*(D:ℝ)+1)^2) (fun a ha => low_mass hn hB hcap D a
      ((mem_insert.mp ha).elim (fun h => h ▸ hv) (fun h => ho h)))).trans
    rw [sum_const,nsmul_eq_mul]
    gcongr
    exact_mod_cast card_insert_le v old
  have ht := cost_sum hm old G
  linarith only [ht, hu, ho', hL]

noncomputable def budget (B : ℝ) (M D : ℕ) : ℝ :=
  2*(2+M)*((B+1)*(M:ℝ)+(M+1)*(2*B*(2*(D:ℝ)+1)^2))

theorem budget_nonneg {B : ℝ} (hB : 0 < B) (M D : ℕ) : 0 ≤ budget B M D := by
  unfold budget
  positivity

theorem budget_mono {B : ℝ} (hB : 0 < B) (D : ℕ) {a b : ℕ} (h : a ≤ b) :
    budget B a D ≤ budget B b D := by
  unfold budget
  gcongr

noncomputable def productCost (m : Point → ℝ) (old : Finset Point) (p : Point × Point) :=
  cost m old p.1 * cost m old p.2

private theorem line_bound {n : ℕ} {m : Point → ℝ} (hm : ∀ x, 0 ≤ m x)
    {v x : Point} (h : lineMass n m v x ≤ 2) (old : Finset Point) :
    (∑ y ∈ (board n).filter (col v x), cost m old y) ≤ 2+old.card := by
  exact (cost_sum hm ..).trans (add_le_add_left h _)

private theorem first_bad {n : ℕ} {m : Point → ℝ} {B : ℝ} (hn : 0 < n) (hB : 0 < B)
    (hm : ∀ x, 0 ≤ m x) (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (hline : ∀ v ∈ board n, ∀ x ∈ board n, v ≠ x → lineMass n m v x ≤ 2)
    (v : Point) (hv : v ∈ board n)
    (old : Finset Point) (ho : old ⊆ board n) (D : ℕ) (A : Finset (Point × Point))
    (hA : ∀ q ∈ A, q.1 ∈ board n ∧ q.2 ∈ board n ∧ v ≠ q.1 ∧ col v q.1 q.2) :
    (∑ q ∈ A.filter (fun q => bad old v q.1 D), productCost m old q) ≤
      (2+old.card)*((B+1)*old.card+(old.card+1)*(2*B*(2*(D:ℝ)+1)^2)) := by
  let grid := board n
  let G := grid.filter (fun x => bad old v x D ∧ v ≠ x)
  let T := (G ×ˢ grid).filter (fun q => col v q.1 q.2)
  have hsub : A.filter (fun q => bad old v q.1 D) ⊆ T := by
    intro q hq
    obtain ⟨h,hb⟩ := mem_filter.mp hq
    obtain ⟨hx,hy,hn,hc⟩ := hA q h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,hb,hn⟩,hy⟩,hc⟩
  have hcheap : (∑ q ∈ T, productCost m old q) =
      ∑ x ∈ G, cost m old x * ∑ y ∈ grid.filter (col v x), cost m old y := by
    simp only [T,sum_filter,sum_product,productCost,mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp
  have hnon := cost_nonneg hm old
  have hG : G ⊆ grid.filter (fun x => bad old v x D) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  calc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => mul_nonneg (hnon q.1) (hnon q.2))
    _ = _ := hcheap
    _ ≤ ∑ x ∈ G, cost m old x * (2+old.card) := sum_le_sum (fun x hx =>
      mul_le_mul_of_nonneg_left (line_bound hm (hline v hv x (mem_filter.mp hx).1 (mem_filter.mp hx).2.2) old) (hnon x))
    _ = (2+old.card)*(∑ x ∈ G, cost m old x) := by rw [←sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hG (fun x _ _ => hnon x)).trans (bad_mass hn hB hm hcap v hv old ho D))
      (by positivity)

theorem exceptional_extension {n : ℕ} {m : Point → ℝ} {B : ℝ} (hn : 0 < n) (hB : 0 < B)
    (hm : ∀ x, 0 ≤ m x) (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (hline : ∀ v ∈ board n, ∀ x ∈ board n, v ≠ x → lineMass n m v x ≤ 2)
    (v : Point) (hv : v ∈ board n)
    (old : Finset Point) (ho : old ⊆ board n) (D : ℕ) (A : Finset (Point × Point))
    (hA : ∀ q ∈ A, q.1 ∈ board n ∧ q.2 ∈ board n ∧
      v ≠ q.1 ∧ v ≠ q.2 ∧ col v q.1 q.2) :
    (∑ q ∈ A.filter (fun q => bad old v q.1 D ∨ bad old v q.2 D), productCost m old q) ≤
      budget B old.card D := by
  let R := A.filter (fun q => bad old v q.1 D)
  let S := A.filter (fun q => bad old v q.2 D)
  have hr := first_bad hn hB hm hcap hline v hv old ho D A (fun q h =>
    ⟨(hA q h).1,(hA q h).2.1,(hA q h).2.2.1,(hA q h).2.2.2.2⟩)
  have hs := first_bad hn hB hm hcap hline v hv old ho D (A.image Prod.swap) (by
    intro r hr'
    obtain ⟨z,hz,he⟩ := mem_image.mp hr'
    subst r
    exact ⟨(hA z hz).2.1,(hA z hz).1,(hA z hz).2.2.2.1,col_swap (hA z hz).2.2.2.2⟩)
  have he : (A.image Prod.swap).filter (fun q => bad old v q.1 D) = S.image Prod.swap := by
    ext q
    simp only [S,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hb⟩
      exact ⟨t,⟨ht,hb⟩,rfl⟩
    · rintro ⟨t,⟨ht,hb⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,hb⟩
  have hinj : ∀ x ∈ S, ∀ y ∈ S, Prod.swap x = Prod.swap y → x = y :=
    fun _ _ _ _ he => Prod.swap_injective he
  rw [he,sum_image hinj] at hs
  have hsym (q : Point × Point) : productCost m old q.swap = productCost m old q := mul_comm _ _
  simp_rw [hsym] at hs
  have hu : A.filter (fun q => bad old v q.1 D ∨ bad old v q.2 D) = R ∪ S := by
    ext q
    simp [R,S,and_or_left]
  rw [hu]
  have hI := sum_union_inter (s₁ := R) (s₂ := S) (f := productCost m old)
  have h0 := sum_nonneg (s := R ∩ S) (fun q _ =>
    mul_nonneg (cost_nonneg hm old q.1) (cost_nonneg hm old q.2))
  change (∑ q ∈ R, productCost m old q) ≤ _ at hr
  change 0 ≤ ∑ q ∈ R ∩ S, productCost m old q at h0
  calc
    _ ≤ (∑ q ∈ R, productCost m old q) + ∑ q ∈ S, productCost m old q := by linarith only [hI,h0]
    _ ≤ _ := add_le_add hr hs
    _ = _ := by unfold budget; ring

end Wavefront.OrderedSweep.Exc

namespace Wavefront.OrderedSweep
open JointScan JointScan.Mixed JointScan.Mixed.Groups JointScan.Paper.Pencils Finset Filter
open scoped Classical Topology

/-- A pointwise bound on a grid gives a uniform inverse-height bound on line mass. -/
theorem line_mass_height {n : ℕ} {B : ℝ} {m : Point → ℝ} (hn : 0 < n) (hB : 0 < B)
    (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ)) (v w : Point) (hv : v ∈ board n)
    (hw : w ∈ board n) (hne : v ≠ w) :
    Paper.lineMass n m v w ≤ (2*B)/(Paper.lineHeight v w:ℝ) := by
  have hd : 0 < (Paper.lineHeight v w : ℝ) := by exact_mod_cast Paper.height_positive hne
  have hs : (Paper.lineHeight v w : ℝ) ≤ n := by exact_mod_cast Paper.height_le_side v w hv hw
  apply (Paper.lineMass_tally m v w hne (B / (n:ℝ)) (by positivity) hcap).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs hB.le]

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
    ∑ j ∈ choices n 3 u w i, markPrice m old j ≤
      (old.card + 3 + 2*B:ℝ) * charge (oldDirs u old) u i := by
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
  by_cases hh : Paper.lineHeight u i ≤ 3
  · simp only [choices,ite_eq_left hh,sum_singleton,markPrice]
    have hpos : (0:ℝ) < Paper.lineHeight u i := by exact_mod_cast Paper.height_positive hui
    have hhi : (Paper.lineHeight u i:ℝ) ≤ 3 := by exact_mod_cast hh
    have hsmall : 1 ≤ 3*invHeight u i := by
      rw [invHeight,←div_eq_mul_inv]
      exact (le_div_iff₀ hpos).2 (by linarith)
    exact hsmall.trans (mul_le_mul (by have := (Nat.cast_nonneg old.card : 0 ≤ (old.card:ℝ)); linarith : (3:ℝ) ≤ old.card + 3 + 2*B)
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
    ∑ g ∈ atoms n 3 u w, extension (cap β) m old (labels g) ≤
      (old.card + 3 + 2*B:ℝ)^2 * (β*old.card + (B/(n:ℝ))*
        ∑ i ∈ Paper.Pencils.offLine n u w,
          charge (oldDirs u old) u i * charge (oldDirs w old) w i) := by
  classical
  let S := Mixed.offLine n u w
  let z (p i : Point) := charge (oldDirs p old) p i
  let c : ℝ := old.card + 3 + 2*B
  let bound : ℝ := B/(n:ℝ)
  have gc : 0 ≤ c := by dsimp [c]; positivity
  have gb : 0 ≤ bound := by dsimp [bound]; positivity
  rw [expand_extension]
  have point (i : Point) (hi : i ∈ S) :
      (if i ∈ old then β else m i) *
        ((∑ j ∈ choices n 3 u w i, markPrice m old j) *
          (∑ j ∈ choices n 3 w u i, markPrice m old j)) ≤
      c^2*((if i ∈ old then β else 0) + bound*(z u i*z w i)) := by
    obtain ⟨hib,hc⟩ := mem_filter.mp hi
    have hui : u ≠ i := by rintro rfl; exact hc (by simp [Paper.col])
    have hwi : w ≠ i := by rintro rfl; exact hc (by simp [Paper.col,mul_comm])
    have h₁ := choice_cost_bound hn hB hm hcap u w i hu hib hui old
    have h₂ := choice_cost_bound hn hB hm hcap w u i hw hib hwi old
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
  ((K:ℝ) + 3 + 2*B)^2 * (B*K + B*overlapConstant (2*K))

private theorem extension_decay {n : ℕ} {B ε : ℝ} {m : Point → ℝ} (hn : 0 < n)
    (hB : 0 < B) (he : ε ≤ 1/10) (hm : ∀ i, 0 ≤ m i)
    (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (u w : Point) (hu : u ∈ board n) (hw : w ∈ board n)
    (K : ℕ) (old : Finset Point) (hK : old.card ≤ K) :
    ∑ g ∈ atoms n 3 u w, extension (cap (B*(n:ℝ)^(-ε))) m old (labels g) ≤
      extensionCoeff B K * (n:ℝ)^(-ε) := by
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
  apply (extension_cost_bound hn hB hm hcap u w hu hw β hβ old).trans
  change ((old.card:ℝ) + 3 + 2*B)^2 * (β*old.card + B/(n:ℝ)*Z) ≤ _
  calc
    _ ≤ ((K:ℝ) + 3 + 2*B)^2 * (β*K + B*overlapConstant (2*K)*(n:ℝ)^(-ε)) := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) (by linarith) _
      · exact add_le_add (mul_le_mul_of_nonneg_left hr hβ) hp
      · positivity
      · positivity
    _ = _ := by unfold extensionCoeff β; ring

private noncomputable def pairCoeff (B δ : ℝ) (r : ℕ) : ℝ :=
  Real.exp (4*((3*r).choose 2:ℝ)*(2+6/(δ/2))) * (extensionCoeff B (3*r))^r

/-- A fixed high moment controls the failure probability of a single pair test. -/
private theorem pair_tail {n : ℕ} {B ε δ : ℝ} {m : Point → ℝ} (hn : 0 < n)
    (hB : 0 < B) (he : ε ≤ 1/10) (hd : 0 < δ)
    (hm : ∀ i, 0 ≤ m i) (hcap : ∀ x ∈ board n, m x ≤ B / (n:ℝ))
    (small : Paper.Small (Paper.criterion n ε m) m n)
    (half : 0 ≤ B*(n:ℝ)^(-ε) ∧ B*(n:ℝ)^(-ε) ≤ 1/2)
    (scaled : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ B*(n:ℝ)^(-ε))
    (tol : (n:ℝ)^(-ε/2) ≤ 1) (hlog : 0 ≤ 1/Real.log n ∧ 1/Real.log n ≤ δ/2)
    (all : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → Paper.lineMass n m a b ≤ 2-δ)
    (long : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → 3 < Paper.lineHeight a b →
      Paper.lineMass n m a b ≤ 1-δ)
    (u w : Point) (hu : u ∈ board n) (hw : w ∈ board n)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n) (r : ℕ) :
    let P := Paper.criterion n ε m
    (scan (Paper.paperRule P m) order (initial n)).expect
      (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace P u w o.history then (1:ℝ) else 0) ≤
      pairCoeff B δ r * (n:ℝ)^(-ε*r/2) := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let d := (n:ℝ)^(-ε/2)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd' : 0 < d := Real.rpow_pos_of_pos hn' _
  have g : 0 ≤ extensionCoeff B (3*r)*(n:ℝ)^(-ε) := by
    unfold extensionCoeff overlapConstant
    positivity
  have high := pair_moment ε m small hm order hb (B*(n:ℝ)^(-ε)) (δ/2) half
    (by positivity) scaled tol (fun _ _ _ _ _ => add_nonneg (sum_nonneg fun i _ => hm i) hlog.1)
    (fun v hv z hz hne _ => by linarith [all v hv z hz hne, hlog.2])
    (fun v hv z hz hne h => by linarith [long v hv z hz hne h, hlog.2])
    u w r g (fun old _ hcard => extension_decay hn hB he hm hcap u w hu hw (3*r) old hcard)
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
      (∀ a ∈ board n, ∀ b ∈ board n, a ≠ b → 3 < Paper.lineHeight a b →
        Paper.lineMass n m a b ≤ 1-δ) →
      (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
        (fun o => Paper.cancelIndicator (Paper.criterion n ε m) o.history) ≤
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
    hn.eventually_ge_atTop (Cancellation.pairCoeff B δ r),
    line_failure_superpoly ε B 7 he hB.le (by norm_num)] with n hn2 hhalf hK hlog' hC hL
  intro m order hb hm hcap hall hlong
  have hn0 : 0 < n := by omega
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn2
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hnpos : 0 < (n:ℝ) := by linarith
  let β := B*(n:ℝ)^(-ε)
  have hh : 0 ≤ β ∧ β ≤ 1/2 := ⟨by dsimp [β]; positivity, hhalf.le⟩
  have scaled (x : Point) (hx : x ∈ board n) :
      m x * (Paper.criterion n ε m).limit ≤ β := by
    change m x * (n:ℝ)^(1-ε) ≤ β
    apply (mul_le_mul_of_nonneg_right (hcap x hx) (by positivity)).trans_eq
    rw [sub_eq_add_neg,Real.rpow_add hnpos,Real.rpow_one]
    dsimp [β]
    field_simp
  have small : Paper.Small (Paper.criterion n ε m) m n :=
    ⟨hK,fun x hx => ⟨hm x,(scaled x hx).trans_lt (by linarith [hh.2])⟩⟩
  have tol : (n:ℝ)^(-ε/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hln : 0 ≤ 1/Real.log (n:ℝ) ∧ 1/Real.log (n:ℝ) ≤ δ/2 :=
    ⟨div_nonneg zero_le_one (Real.log_nonneg hn1),hlog'⟩
  have bound := cancel_union ε m order ((n:ℝ)^(-(7:ℝ))) (by positivity)
    (fun a ha b hb' hne => hL m small hm a b hne (by linarith [hall a ha b hb' hne])
      order hb β hh.1 hh.2 le_rfl scaled)
    (fun u hu w hw _ => by
      apply (Cancellation.pair_tail hn0 hB he' hd hm hcap small hh scaled tol hln hall hlong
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

end Wavefront.OrderedSweep

namespace Wavefront.OrderedSweep

open JointScan JointScan.Paper JointScan.Mixed JointScan.Mixed.Groups Finset Filter
open scoped Topology Classical

namespace Words

noncomputable def capBound (B ε : ℝ) (n : ℕ) := B * (n : ℝ) ^ (-ε)

theorem cap_zero (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (capBound B ε) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold capBound
  simpa [Function.comp_def] using h.const_mul B

theorem cap_covers {B ε δ : ℝ} {n : ℕ} (hn : 0 < n) {m : Point → ℝ} {order : List Point}
    (h : Admissible B ε δ n m order) (x : Point) (hx : x ∈ board n) :
    m x * (criterion n ε m).limit ≤ capBound B ε n := by
  have hp : (0 : ℝ) < n := by positivity
  change m x * (n : ℝ)^(1-ε) ≤ _
  apply (mul_le_mul_of_nonneg_right (h.cap x hx) (Real.rpow_nonneg hp.le _)).trans_eq
  rw [capBound, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  field_simp

end Words

open Words

theorem eventually_small {B ε δ : ℝ} (_hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
      Small (criterion n ε m) m n ∧ ∀ x ∈ board n, 0 ≤ m x ∧ m x * (criterion n ε m).limit ≤ 1/2 := by
  have hlim := (tendsto_rpow_atTop (show 0 < 1-ε by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_gt_atTop 1,
    (cap_zero B he).eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with n hn hlim hcap
  intro m order h
  have hh (x : Point) (hx : x ∈ board n) := (cap_covers hn h x hx).trans hcap
  exact ⟨⟨hlim, fun x hx => ⟨h.nonneg x, (hh x hx).trans_lt (by norm_num)⟩⟩,
    fun x hx => ⟨h.nonneg x, hh x hx⟩⟩

namespace Words

noncomputable def coeff (δ : ℝ) := 2 / (δ / 2)

theorem coeff_pos {δ : ℝ} (hd : 0 < δ) : 0 < coeff δ := by unfold coeff; positivity

theorem log_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem inv_log_zero : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) := by
  simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp log_atTop

/-- Inverse-height and absolute bounds for the same line on any realization. -/
theorem line_budget {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
      ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → ∀ o : State n,
      Path (paperRule (criterion n ε m) m) order (initial n) o →
      total (lineChance v w) o.history ≤
        coeff δ * (2*B/(lineHeight v w : ℝ) + 1/Real.log n + 2*capBound B ε n) ∧
      total (lineChance v w) o.history ≤ coeff δ * 3 := by
  filter_upwards [eventually_gt_atTop 0, log_atTop.eventually_gt_atTop 0,
    inv_log_zero.eventually_le_const (show 0 < δ/2 by positivity),
    (cap_zero B he).eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_small (δ := δ) hB he he'] with n hn hlog hrecip hcap hsmall
  intro m order h v hv w hw hne o hp
  have hβ : 0 ≤ capBound B ε n := by unfold capBound; positivity
  have hC : 0 ≤ lineMass n m v w + 1/Real.log n :=
    add_nonneg (sum_nonneg (fun x _ => h.nonneg x)) (by positivity)
  have hs : lineMass n m v w + 1/Real.log n ≤ 2-δ/2 := by
    linarith only [h.line v hv w hw hne, hrecip]
  have hh := line_chance_budget ε m v w hv hw hne (δ/2) (capBound B ε n)
    (by positivity) ⟨hβ,hcap⟩ hC (fun _ => hs)
    (fun hlong => by linarith only [h.long v hv w hw hne hlong, hrecip])
    (hsmall m order h).1.1 (fun x hx => ⟨h.nonneg x, cap_covers hn h x hx⟩)
    order h.onBoard o hp
  have hu := line_mass_height hn hB h.cap v w hv hw hne
  constructor
  · exact hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left hu _) _) (coeff_pos hd).le)
  · exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hs,hcap,hd]) (coeff_pos hd).le)

end Words

/-- Retirement requires a large risk on that path. The estimate is simultaneous
for all admissible orders and mass functions at each sufficiently large side. -/
theorem retirement_threshold {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
      ∀ v ∈ board n, ∀ o : State n, Path (paperRule (criterion n ε m) m) order (initial n) o →
      (ledger (criterion n ε m) v o.history).phase = .retired →
      (1-3*ε/2)*Real.log n ≤ riskAt v o.history := by
  let C := (49 : ℝ) * (coeff δ * 3)
  have hth : Tendsto (fun n : ℕ => (1-capBound B ε n)*(1-ε)-C/Real.log n)
      atTop (𝓝 (1-ε)) := by
    have ha := ((tendsto_const_nhds (x := (1:ℝ))).sub (cap_zero B he)).mul_const (1-ε)
    simpa [div_eq_mul_inv,Function.comp_def] using
      ha.sub ((tendsto_inv_atTop_zero.comp log_atTop).const_mul C)
  filter_upwards [line_budget hB he he' hd, eventually_small (δ := δ) hB he he',
    hth.eventually_const_lt (show 1-3*ε/2 < 1-ε by linarith), log_atTop.eventually_gt_atTop 0,
    (cap_zero B he).eventually_lt_const zero_lt_one, eventually_gt_atTop 0]
    with n hlines hsmall hth hlog hcap hn
  intro m order h v hv o hp hret
  have hb (e : Visit) (he' : e ∈ o.history) : e.point ∈ board n := by
    have hh := List.mem_map_of_mem (f := Visit.point) he'
    rw [hp.history_points] at hh
    exact h.onBoard _ (by simpa [initial] using hh)
  have hs := (hsmall m order h).1
  have hss := short_budget (H := 3) v o.history hb (terminal_coherent _ _ hs _ o hp).valid
    (coeff δ * 3) (mul_nonneg (coeff_pos hd).le (by norm_num))
    (fun w hw hne => (hlines m order h v hv w hw hne o hp).2)
  norm_num only at hss
  have hr := retired_risk_threshold (criterion n ε m) m v hv (capBound B ε n) hcap hs
    (cap_covers hn h) order h.onBoard o hp hret
  change (1-capBound B ε n)*Real.log ((n:ℝ)^(1-ε))-shortAt 3 v o.history ≤ _ at hr
  rw [Real.log_rpow (by positivity : 0 < (n:ℝ))] at hr
  have hh := mul_le_mul_of_nonneg_right hth.le hlog.le
  rw [sub_mul _ (C / Real.log n), div_mul_cancel₀ _ hlog.ne', mul_assoc] at hh
  dsimp only [C] at hh
  linarith only [hh,hss,hr]

namespace Words

noncomputable def farCost (B ε δ : ℝ) (D n : ℕ) :=
  coeff δ * (2*B/(D : ℝ) + 1/Real.log n + 2*capBound B ε n)

theorem far_limit (B δ : ℝ) {ε : ℝ} (he : 0 < ε) (D : ℕ) :
    Tendsto (farCost B ε δ D) atTop (𝓝 (coeff δ * (2*B/(D : ℝ)))) := by
  have h := ((inv_log_zero.const_add (2*B/(D:ℝ))).add ((cap_zero B he).const_mul 2)).const_mul
    (coeff δ)
  unfold farCost
  simpa using h

end Words

/-- Uniform mixed-moment bounds for a fixed word length. When the joining
lines have large primitive height, the multiplicative constant approaches one. -/
theorem word_bounds {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ)
    (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
    ∀ v ∈ board n, ∀ l : List Tag, (∀ t ∈ l, t.site ∈ board n) →
      v ∉ ids l → l.length ≤ r →
      (process n ε m order).expect (rootedPay (criterion n ε m) v l) ≤
        C * extension (fun _ => 1) m ∅ l ∧
      (SweepApplication.SeparatedWord D v l →
        (process n ε m order).expect (rootedPay (criterion n ε m) v l) ≤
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
  filter_upwards [hcoeff.eventually_lt_const heD, line_budget hB he he' hd,
      eventually_small (δ := δ) hB he he', (cap_zero B he).eventually_le_const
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
        ∀ o : State n, Path (paperRule (criterion n ε m) m) order (initial n) o →
          total (lineChance a b) o.history ≤ L) :
      (process n ε m order).expect (rootedPay (criterion n ε m) v l) ≤
        Real.exp (A*((n:ℝ)^(-ε/2)+capBound B ε n+L)) * extension (fun _ => 1) m ∅ l :=
    rooted_word ε m (hsmall m order h).1 h.nonneg v hv l hl hne r hklen order
      h.onBoard (capBound B ε n) L ⟨hβ,hcap⟩ hL (cap_covers hn h) hbound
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

end Wavefront.OrderedSweep

namespace Wavefront.OrderedSweep

open JointScan JointScan.Paper JointScan.Mixed.Groups Finset Filter
open PairWords SplitMomentSum
open scoped Classical Topology

section Moments

variable {B ε δ : ℝ} {n : ℕ} {m : Point → ℝ} {order : List Point}

/- Each site is charged once in a word of pairs, even when it occurs in
several factors. The random factors depend on the scan through its history. -/
private noncomputable def pairFee (m : Point → ℝ) (l : List Pair) (q : Pair) : ℝ :=
  Exc.productCost m (seen l) q

private theorem price_eq (m : Point → ℝ) (l : List Pair) (hne : ∀ q ∈ l, q.1 ≠ q.2) :
    price (pairFee m) l = ∏ z ∈ seen l, m z := by
  induction l with
  | nil => simp [seen, price]
  | cons q l ih =>
    have hq := hne q (by simp)
    rw [price, ih (fun t ht => hne t (by simp [ht]))]
    by_cases h1 : q.1 ∈ seen l <;> by_cases h2 : q.2 ∈ seen l <;>
      simp [seen, pairFee, Exc.productCost, Exc.cost, h1, h2, hq, mul_assoc]

private noncomputable def term (q : Pair) (o : State n) : ℝ :=
  amplitude o.history ⟨q.1,true⟩ * amplitude o.history ⟨q.2,false⟩

private theorem term_payoff (l : List Pair) (o : State n) :
    payoff term l o = eval (amplitude o.history) (tags l) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [payoff, tags, eval, term, ih, mul_assoc]

private theorem prior_valid (h : Admissible B ε δ n m order) (v : Point)
    {q : Pair} (hq : q ∈ priorPairs order v) : AdmissiblePair n v q := by
  have ⟨ha,hb,hc⟩ := prior_endpoints order v q.1 q.2 hq
  have ⟨hab,hav,hbv⟩ := prior_distinct v order h.nodup hq
  exact ⟨h.onBoard _ ha, h.onBoard _ hb, hav.symm, hbv.symm, hab, hc⟩

private theorem prior_bound (h : Admissible B ε δ n m order) {v : Point} (hv : v ∈ board n) :
    (∑ q ∈ priorPairs order v, m q.1 * m q.2) ≤ (1-2*ε) * Real.log n := by
  obtain ⟨l, t, he⟩ := List.append_of_mem ((h.mem v).mpr hv)
  have hn := h.nodup
  rw [he] at hn ⊢
  rw [prior_mass_eq hn]
  exact h.prefixRisk v l t he

private theorem regular_bound (h : Admissible B ε δ n m order) {v : Point} (hv : v ∈ board n)
    (D : ℕ) (l : List Pair) :
    (∑ q ∈ (priorPairs order v).filter (fun q => ¬flag v D l q), pairFee m l q) ≤
      (1-2*ε) * Real.log n := by
  apply le_trans _ (prior_bound h hv)
  calc
    _ = ∑ q ∈ (priorPairs order v).filter (fun q => ¬flag v D l q), m q.1 * m q.2 := by
      apply sum_congr rfl
      intro q hq
      have hf := (mem_filter.mp hq).2
      have h₁ : q.1 ∉ seen l := fun he => hf (Or.inl (Or.inl he))
      have h₂ : q.2 ∉ seen l := fun he => hf (Or.inr (Or.inl he))
      simp [pairFee, Exc.productCost, Exc.cost, h₁, h₂]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun q _ _ =>
      mul_nonneg (h.nonneg q.1) (h.nonneg q.2))

private theorem exceptional_bound (hn : 0 < n) (hB : 0 < B) (hd : 0 < δ)
    (h : Admissible B ε δ n m order) {v : Point} (hv : v ∈ board n)
    (D r : ℕ) (l : List Pair) (hl : admissible (priorPairs order v) l) (hlen : l.length ≤ r) :
    (∑ q ∈ (priorPairs order v).filter (flag v D l), pairFee m l q) ≤ Exc.budget B (2*r) D := by
  have hs : seen l ⊆ board n := seen_subset l (fun q hq =>
    ⟨(prior_valid h v (hl q hq)).board_left, (prior_valid h v (hl q hq)).board_right⟩)
  have hx := Exc.exceptional_extension hn hB h.nonneg h.cap
    (fun a ha b hb hab => (h.line a ha b hb hab).trans (sub_le_self _ hd.le))
    v hv (seen l) hs D (priorPairs order v) (fun q hq => by
      have a := prior_valid h v hq
      exact ⟨a.board_left, a.board_right, a.root_left, a.root_right, a.line⟩)
  apply le_trans _ (hx.trans (Exc.budget_mono hB D ((seen_card l).trans (Nat.mul_le_mul_left 2 hlen))))
  apply le_of_eq (sum_congr _ (fun _ _ => rfl))
  ext q
  simp [flag]

private noncomputable def saved (P : Policy) (v : Point) (o : State n) :=
  (ledger P v o.history).weight

private theorem risk_expansion (h : Admissible B ε δ n m order)
    (hs : Small (criterion n ε m) m n) (v : Point) (o : State n)
    (ho : o ∈ (process n ε m order).support id) :
    riskAt v o.history = ∑ q ∈ priorPairs order v, term q o := by
  have hp := path_of_support (paperRule (criterion n ε m) m) order (initial n) o ho
  have he := (terminal_coherent (criterion n ε m) m hs _ o hp).selected_eq
  rw [risk_on_path _ v _ h.nodup o hp, he]
  rfl

private theorem moment_bound (hn : 0 < n) (hB : 0 < B) (hd : 0 < δ)
    (h : Admissible B ε δ n m order) (hs : Small (criterion n ε m) m n)
    {v : Point} (hv : v ∈ board n) (D r : ℕ) (η C : ℝ)
    (hη : 0 < η) (hC : 0 ≤ C) (hR : 0 ≤ (1-2*ε) * Real.log n)
    (words : ∀ l : List Tag, (∀ t ∈ l, t.site ∈ board n) → v ∉ ids l → l.length ≤ 2*r →
      (process n ε m order).expect (rootedPay (criterion n ε m) v l) ≤
        C * extension (fun _ => 1) m ∅ l ∧
      (SweepApplication.SeparatedWord D v l →
        (process n ε m order).expect (rootedPay (criterion n ε m) v l) ≤
          (1+η) * extension (fun _ => 1) m ∅ l)) :
    let R := (1-2*ε) * Real.log n
    (process n ε m order).expect (fun o => saved (criterion n ε m) v o * (riskAt v o.history)^r) ≤
      (1+η)*R^r + C*((R + Exc.budget B (2*r) D)^r - R^r) := by
  let R := (1-2*ε) * Real.log n
  have hx := SplitMomentSum.moment (process n ε m order) (priorPairs order v) term
    (saved (criterion n ε m) v) (pairFee m) (flag v D) r (1+η) C R (Exc.budget B (2*r) D)
    (by linarith) hC hR (Exc.budget_nonneg hB _ _)
    (fun l q => mul_nonneg (Exc.cost_nonneg h.nonneg _ _) (Exc.cost_nonneg h.nonneg _ _))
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
      have hpay : (fun o : State n => saved (criterion n ε m) v o * payoff term l o) =
          rootedPay (criterion n ε m) v (tags l) := by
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
    (fun l _ _ => regular_bound h hv D l)
    (fun l hl hh => exceptional_bound hn hB hd h hv D r l hl hh.le)
  apply le_trans _ hx
  apply expect_le_of_support
  intro o ho
  exact le_of_eq (by rw [risk_expansion h hs v o ho])

end Moments

end Wavefront.OrderedSweep

namespace Wavefront.OrderedSweep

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
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
      ∀ v ∈ board n, (process n ε m order).expect
        (fun o => saved (criterion n ε m) v o * (riskAt v o.history)^r) ≤
          ((1-2*ε)*Real.log n)^r + d*(Real.log n)^r := by
  let a := 1-2*ε
  have ha : 0 < a := by unfold a; linarith
  let η := d / (2*(a^r+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,C,hC,hwords⟩ := word_bounds hB he he' hd (2*r) hη
  let E := Exc.budget B (2*r) D
  have h0 : Tendsto (fun n : ℕ => E / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Words.log_atTop
  have hlim : Tendsto (fun n : ℕ =>
      (1+η)*a^r + C*((a + E / Real.log n)^r - a^r)) atTop (𝓝 ((1+η)*a^r)) := by
    simpa using (tendsto_const_nhds (x := (1+η)*a^r)).add
      ((((tendsto_const_nhds (x := a)).add h0).pow r).sub_const (a^r) |>.const_mul C)
  have hstrict : (1+η)*a^r < a^r+d := by
    have hh : η*(2*(a^r+1)) = d := by unfold η; field_simp
    linarith
  filter_upwards [hlim.eventually_lt_const hstrict, hwords, eventually_small (δ := δ) hB he he',
    eventually_gt_atTop 0, Words.log_atTop.eventually_gt_atTop 0] with n happ hw hs hn hlog
  intro m order h v hv
  have hf := moment_bound hn hB hd h (hs m order h).1 hv D r η C hη hC.le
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
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
      ∀ v ∈ board n, (process n ε m order).expect (retiredUnit (criterion n ε m) v) < e := by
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
  filter_upwards [risk_moments hB he he' hd r hd', retirement_threshold hB he he' hd,
      Words.log_atTop.eventually_gt_atTop 0, eventually_small (δ := δ) hB he he']
      with n hm hret hl hs
  intro m order h v hv
  let P := criterion n ε m
  have hM := hm m order h v hv
  have hMk : (process n ε m order).expect (retiredUnit P v) * (c*Real.log n)^r ≤
      (process n ε m order).expect (fun o => saved P v o * (riskAt v o.history)^r) := by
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
  change (process n ε m order).expect (retiredUnit P v) * c^r < e * c^r
  dsimp [d] at hcancel
  linarith

end Wavefront.OrderedSweep

namespace Wavefront.OrderedSweep

open JointScan JointScan.Paper Finset Filter
open scoped Classical Topology

/-! ## Expected loss and extraction of a legal set -/

section Loss

variable {B ε δ : ℝ} {n : ℕ} {m : Point → ℝ} {order : List Point}

/-- Each omitted site's lost mass is controlled by its retirement and by the
single global cancellation event. Coverage is needed here to rule out a
site that was never visited. -/
private theorem site_estimate (h : Admissible B ε δ n m order)
    (hs : Small (criterion n ε m) m n)
    (half : ∀ x ∈ board n, 0 ≤ m x ∧ m x * (criterion n ε m).limit ≤ 1/2)
    {v : Point} (hv : v ∈ board n) :
    let P := criterion n ε m
    let T := process n ε m order
    let lost := T.expect (fun o => if tried v o.history then 0 else
      stoppedWeight (untilTrial (raw P) v) o.history * m v)
    0 ≤ lost ∧ lost ≤ (T.expect (retiredUnit P v) +
      T.expect (fun o => cancelIndicator P o.history) * (2*P.limit)) * m v := by
  let P := criterion n ε m
  let T := process n ε m order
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
  · rw [← Tree.expect_scale, ← Tree.expect_add, ← Tree.expect_scale]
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
    rcases skipped_nonzero P m hs order v hv ((h.mem v).mpr hv) o hp
      (Bool.eq_false_iff.mpr ht) hz with hret | hcancel
    · change _ ≤ retiredUnit P v o + _
      rw [retiredUnit, ite_eq_left hret]
      exact le_add_of_nonneg_right hc
    · have hhalf := path_half hs.1 half hp h.onBoard (by simp [initial, Half])
      apply le_trans _ (le_add_of_nonneg_left hr)
      rw [cancelIndicator, ite_eq_left (cancelled_implies_occurred P v _ hcancel), one_mul]
      exact weight_le_two_limit P v _ hs.1 hhalf

/-- Uniform relative error. The size threshold is chosen before the weights
and the permutation, and is shared by all admissible inputs. -/
theorem relative_loss (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
      let mass := ∑ x ∈ board n, m x
      0 ≤ mass - (law n ε m order).mean ∧ mass - (law n ε m order).mean ≤ τ * mass := by
  have hdecay : Tendsto (fun n : ℕ => 2 * (n : ℝ)^(-(1+ε))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < 1+ε by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  have ht : 0 < τ/2 := by positivity
  filter_upwards [eventually_gt_atTop 0, eventually_small (δ := δ) hB he he',
    retirement_bound hB he he' hd ht, cancellation_bound hB he he' hd,
    hdecay.eventually_le_const ht] with n hn hs hr hc hscale
  intro m order h
  let P := criterion n ε m
  let T := process n ε m order
  have hcancel : T.expect (fun o => cancelIndicator P o.history) * (2*P.limit) ≤ τ/2 := by
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlim : P.limit = (n:ℝ)^(1-ε) := rfl
    rw [hlim]
    apply (mul_le_mul_of_nonneg_right
      (hc m order h.onBoard h.nonneg h.cap h.line h.long) (by positivity)).trans
    apply le_trans _ hscale
    rw [← mul_assoc, mul_comm _ (2:ℝ), mul_assoc, ← Real.rpow_add hpos]
    exact le_of_eq (by ring_nf)
  have heq : (∑ x ∈ board n, m x) - (law n ε m order).mean =
      ∑ v ∈ board n, T.expect (fun o => if tried v o.history then 0 else
        stoppedWeight (untilTrial (raw P) v) o.history * m v) := by
    rw [← Tree.expect_sum]
    exact compensated_retirement_loss (enabled P m) m (raw P) order (denominator P m)
  have hsite := fun v hv => site_estimate h (hs m order h).1 (hs m order h).2 (v := v) hv
  dsimp only
  rw [heq, mul_sum]
  refine ⟨sum_nonneg (fun v hv => (hsite v hv).1), sum_le_sum ?_⟩
  intro v hv
  apply (hsite v hv).2.trans
  apply mul_le_mul_of_nonneg_right _ (h.nonneg v)
  exact (add_le_add (hr m order h v hv).le hcancel).trans_eq (by ring)

private theorem mass_le (hn : 0 < n) (h : Admissible B ε δ n m order) :
    (∑ x ∈ board n, m x) ≤ B * n := by
  apply (sum_le_sum h.cap).trans
  simp only [board, sum_const, nsmul_eq_mul, card_product, card_range, Nat.cast_mul]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact le_of_eq (by field_simp)

/-- A quantitative form of the ordered sweep theorem. For any positive
tolerance, the loss is at most that tolerance times the side, uniformly
over the input order and masses. -/
theorem loss_bound (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
      let mass := ∑ x ∈ board n, m x
      0 ≤ mass - (law n ε m order).mean ∧ mass - (law n ε m order).mean ≤ η * n := by
  filter_upwards [eventually_gt_atTop 0, relative_loss hB he he' hd (div_pos hη hB)] with n hn hu
  intro m order h
  refine ⟨(hu m order h).1, (hu m order h).2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (mass_le hn h) (div_pos hη hB).le).trans_eq
  field_simp

/-- For any sequence of board sizes tending to infinity, the difference
between target mass and expected cardinality is little-o of the side.
Both the order and the weight function may vary along the sequence. -/
theorem expected_loss_vanishes (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ)
    (side : ℕ → ℕ) (masses : ℕ → Point → ℝ) (orders : ℕ → List Point)
    (hside : Tendsto side atTop atTop)
    (inputs : ∀ᶠ k in atTop, Admissible B ε δ (side k) (masses k) (orders k)) :
    Tendsto (fun k => ((∑ v ∈ board (side k), masses k v) -
      (law (side k) ε (masses k) (orders k)).mean) / (side k : ℝ)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [inputs, hside.eventually (loss_bound hB he he' hd zero_lt_one)] with k h hb
    exact hl.trans_le (div_nonneg (hb _ _ h).1 (Nat.cast_nonneg _))
  · intro η hη
    filter_upwards [inputs, hside.eventually (eventually_gt_atTop 0),
      hside.eventually (loss_bound hB he he' hd (half_pos hη))] with k h hk hb
    have hpos : 0 < (side k : ℝ) := by exact_mod_cast hk
    exact (div_lt_iff₀ hpos).mpr ((hb _ _ h).2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hη) hpos))

/-- The ordered sweep theorem for the height-3 policy. For all sufficiently
large boards every admissible input gives a legal set of size at least
the prescribed total mass minus `η * n`. No particular front is assumed. -/
theorem ordered_sweep (hB : 0 < B) (he : 0 < ε) (he' : ε ≤ 1/10) (hd : 0 < δ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ) (order : List Point), Admissible B ε δ n m order →
      ∃ S : Finset Point, Legal n S ∧ (∑ x ∈ board n, m x) - η * n ≤ (S.card : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, loss_bound hB he he' hd (half_pos hη)] with n hn hb
  intro m order h
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmean : (∑ x ∈ board n, m x) - η * n < (law n ε m order).mean := by
    have hgap := (hb m order h).2.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hη) hpos)
    linarith only [hgap]
  obtain ⟨S, hS, hcard⟩ := (law n ε m order).witness hmean
  exact ⟨S, hS, hcard.le⟩

end Loss

end Wavefront.OrderedSweep

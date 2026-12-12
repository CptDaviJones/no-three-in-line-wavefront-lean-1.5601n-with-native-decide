import Conjectures.NoThreeInLine.Prellberg.Angular

/-! From a checked subdivision to a uniform asymptotic estimate.
No bound on the number of accepted leaves is required. -/
noncomputable section
namespace Wavefront.Prellberg
open JointScan Check

def InSquare (c : Cell) (b : Box) (k : ℕ) (p : Point) :=
  cell (p.1/k) (p.2/k) = c ∧ Within b (coord k p.1) (coord k p.2)

def Controlled (R : ℕ → Point → Prop) : Prop :=
  ∃ C : ℝ, ∀ k : ℕ, 0 < k → ∀ p ∈ board (40*k), R k p →
    totalEnergy k p ≤ scale^2 * cap * factor k + C

theorem Controlled.any {ι : Type*} [Finite ι] {R : ℕ → Point → Prop} {S : ι → ℕ → Point → Prop}
    (h : ∀ i, Controlled (S i)) (hs : ∀ k p, R k p → ∃ i, S i k p) : Controlled R := by
  unfold Controlled at h
  choose C hc using h
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨B,fun k hk p hp hr => ?_⟩
  obtain ⟨i,hi⟩ := hs k p hr
  exact (hc i k hk p hp hi).trans (add_le_add le_rfl (hB (Set.mem_range_self i)))

theorem controlled_leaf {c : Cell} {b : Box} {fuel : ℕ} (h : Aligned c b fuel)
    {n dep ext : ℕ} (ha : leaf c b n dep ext) : Controlled (InSquare c b) := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hn,he⟩,hc⟩ := ha
  let q := deadlines c b
  let o := root b q
  refine ⟨totalCost o n (scene q dep ext),?_⟩
  rintro k hk p hp ⟨hi,hb⟩
  obtain ⟨w,ht,hx,hy⟩ := hb.weights h.pos
  have hd : 0 ≤ o.d := Int.natCast_nonneg _
  have hx' : X o w = coord k p.1 := (X_root _ _ _).trans hx
  have hy' : Y o w = coord k p.2 := (Y_root _ _ _).trans hy
  have hr : time k p ≤ τ o w := by
    rw [time,hi,← hx,← hy]
    exact le_deadlines h ht
  exact total_bound (anchor_grid hk p hd hx' hy' hr he) hk hp hn hc

theorem controlled_attempt {c : Cell} {b : Box} {fuel : ℕ} (h : Aligned c b fuel)
    (ha : attempt c b) : Controlled (InSquare c b) := by
  unfold attempt at ha
  split_ifs at ha <;> exact controlled_leaf h ha

theorem controlled_children {c : Cell} {b : Box} {fuel : ℕ} (h : Aligned c b (fuel+1))
    (h₀ : Controlled (InSquare c (b.sub 0 0))) (h₁ : Controlled (InSquare c (b.sub 0 1)))
    (h₂ : Controlled (InSquare c (b.sub 1 0))) (h₃ : Controlled (InSquare c (b.sub 1 1))) :
    Controlled (InSquare c b) := by
  obtain ⟨c₀,h₀⟩ := h₀
  obtain ⟨c₁,h₁⟩ := h₁
  obtain ⟨c₂,h₂⟩ := h₂
  obtain ⟨c₃,h₃⟩ := h₃
  refine ⟨max (max c₀ c₁) (max c₂ c₃),?_⟩
  rintro k hk p hp ⟨hi,hb⟩
  rcases Within.split h hb with ha|ha|ha|ha
  · exact (h₀ k hk p hp ⟨hi,ha⟩).trans (add_le_add le_rfl (le_max_of_le_left (le_max_left ..)))
  · exact (h₁ k hk p hp ⟨hi,ha⟩).trans (add_le_add le_rfl (le_max_of_le_left (le_max_right ..)))
  · exact (h₂ k hk p hp ⟨hi,ha⟩).trans (add_le_add le_rfl (le_max_of_le_right (le_max_left ..)))
  · exact (h₃ k hk p hp ⟨hi,ha⟩).trans (add_le_add le_rfl (le_max_of_le_right (le_max_right ..)))

theorem controlled_visit {c : Cell} {b : Box} {fuel : ℕ} (h : Aligned c b fuel)
    (ha : visit c fuel b) : Controlled (InSquare c b) := by
  induction fuel generalizing b with
  | zero => exact controlled_attempt h ha
  | succ fuel ih =>
    rw [visit,Bool.or_eq_true] at ha
    rcases ha with ha|ha
    · exact controlled_attempt h ha
    simp only [Bool.and_eq_true] at ha
    obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := ha
    exact controlled_children h (ih (h.sub (by decide) (by decide)) h₀)
      (ih (h.sub (by decide) (by decide)) h₁) (ih (h.sub (by decide) (by decide)) h₂)
      (ih (h.sub (by decide) (by decide)) h₃)

theorem aligned_small (c : Cell) (hi : c.i < 40) {u v : ℕ} (hu : u < 16) (_hv : v < 16) :
    Aligned c (smallBox c u v) 9 := by
  refine ⟨by change 0 < 512;decide,by change 2^9 ∣ 512;decide,?_,?_⟩
  · simp only [smallBox,P,A];omega
  · simp only [smallBox,A];omega

theorem locate16 {a : ℕ} {x : ℝ} (h : x ∈ Set.Ico (a:ℝ) (a+A)) :
    ∃ i : Fin 16, x ∈ Set.Ico (↑(a+512*i.val:ℕ):ℝ) (↑(a+512*i.val:ℕ)+(512:ℝ)) := by
  let t := (x-a)/512
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h.1) (by norm_num)
  have he : t < 16 := by
    have := h.2
    norm_num [A] at this
    dsimp [t];linarith
  have hj : ⌊t⌋₊ < 16 := (Nat.floor_lt ht).mpr (by simpa)
  refine ⟨⟨_,hj⟩,?_⟩
  have h₁ := Nat.floor_le ht
  have h₂ := Nat.lt_floor_add_one t
  simp only [Set.mem_Ico,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  dsimp only [t] at *
  constructor <;> linarith

theorem controlled_cell (c : Cell) (hi : c.i < 40)
    (hh : ∀ u v : Fin 16, visit c 9 (smallBox c u v)) :
    Controlled (InSquare c (macroBox c)) := by
  apply Controlled.any (S:=fun i : Fin 16 × Fin 16 => InSquare c (smallBox c i.1 i.2))
  · intro i
    exact controlled_visit (aligned_small _ hi i.1.isLt i.2.isLt) (hh _ _)
  · rintro k p ⟨hc,hb⟩
    obtain ⟨u,hu⟩ := locate16 (a:=c.i*A) hb.1
    obtain ⟨v,hv⟩ := locate16 (a:=c.j*A) hb.2
    exact ⟨(u,v),hc,hu,hv⟩


/-- The only finite data required by the analytic proof of the angular bound. -/
def AllBlocks := ∀ (j : Fin 40) (g : Fin 4), 10*g.val ≤ j.val → block j g

theorem AllBlocks.visits (h : AllBlocks) {i j : ℕ} (hj : j < 40) (hle : i ≤ j)
    (hp : H i j ≠ 0) (u v : Fin 16) : visit (cell i j) 9 (smallBox (cell i j) u v) := by
  let g : Fin 4 := ⟨i/10,by omega⟩
  have he := h ⟨j,hj⟩ g (by dsimp only [g];omega)
  change block j (i/10) = true at he
  unfold block at he
  apply (List.all_eq_true.mp he) (job (cell i j) u v)
  apply List.mem_flatMap.mpr
  refine ⟨i%10,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.div_add_mod]
  unfold jobs
  rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr hle,hp⟩)]
  exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr u.isLt,
    List.mem_map.mpr ⟨v,List.mem_range.mpr v.isLt,rfl⟩⟩

abbrev Active := {ij : Fin 40 × Fin 40 // ij.1 ≤ ij.2 ∧ H ij.1 ij.2 ≠ 0}
def Upper (k : ℕ) (p : Point) := 0 < k ∧ p ∈ board (40*k) ∧ p.1/k ≤ p.2/k ∧ raw k p ≠ 0

theorem AllBlocks.upper (h : AllBlocks) : Controlled Upper := by
  let c := fun t : Active => cell t.val.1 t.val.2
  apply Controlled.any (S:=fun t => InSquare (c t) (macroBox (c t)))
  · intro t
    exact controlled_cell (c t) t.val.1.isLt (h.visits t.val.2.isLt t.property.1 t.property.2)
  · rintro k p ⟨hk,hp,hle,he⟩
    obtain ⟨hi,hj⟩ := index_lt hk hp
    exact ⟨⟨(⟨_,hi⟩,⟨_,hj⟩),hle,he⟩,rfl,within_grid hk p⟩

theorem AllBlocks.uniform (h : AllBlocks) : Controlled (fun k p => 0 < m k p) := by
  obtain ⟨C,hC⟩ := h.upper
  refine ⟨C,?_⟩
  intro k hk p hp hm
  have hz : raw k p ≠ 0 := by
    intro he
    simp [m,he] at hm
  rcases le_total (p.1/k) (p.2/k) with hh|hh
  · exact hC k hk p hp ⟨hk,hp,hh,hz⟩
  have hp' : p.swap ∈ board (40*k) := by simpa [board,and_comm] using hp
  rw [← total_swap]
  exact hC k hk p.swap hp' ⟨hk,hp',hh,by rw [raw_swap hk hp];exact hz⟩

end Wavefront.Prellberg

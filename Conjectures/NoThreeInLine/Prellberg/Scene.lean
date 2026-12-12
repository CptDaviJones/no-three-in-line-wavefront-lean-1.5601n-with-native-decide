import Conjectures.NoThreeInLine.Prellberg.Donors
import Conjectures.NoThreeInLine.Prellberg.Data

/-! Correctness of merging edges and forming the entire donor scene. -/
noncomputable section
namespace Wavefront.Prellberg.Check

theorem push_sum (t : Atom) (s : List Atom) (neg : Bool) (r x y : ℝ) :
    massAt (push t s) neg r x y = t.eval neg r x y + massAt s neg r x y := by
  cases t with
  | tri => rfl
  | edge a b d z =>
    cases s with
    | nil => rfl
    | cons t s =>
      cases t with
      | tri => rfl
      | edge u v e w =>
        simp only [push,Bool.and_eq_true,beq_iff_eq]
        split
        · rename_i h
          rcases h with ⟨⟨rfl,rfl⟩,rfl⟩
          split
          · rename_i hzw
            have he : (z:ℝ)+w = 0 := by exact_mod_cast hzw
            simp only [mass_cons,Atom.eval]
            split <;> first | ring1 | linear_combination -(slope neg:ℝ)*he
          · simp only [mass_cons,Atom.eval,Int.cast_add]
            split <;> ring
        rfl

theorem compress_sum (s : List Atom) (neg : Bool) (r x y : ℝ) :
    massAt (compress s) neg r x y = massAt s neg r x y := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    change massAt (push t (compress s)) _ _ _ _ = _
    rw [push_sum,ih,mass_cons]

@[simp] theorem valid_cons {a : Atom} {s : List Atom} :
    Valid (a::s) ↔ a.valid ∧ Valid s := by simp [Valid]

theorem valid_push {t : Atom} {s : List Atom} (ht : t.valid) (hs : Valid s) : Valid (push t s) := by
  cases t with
  | tri => exact valid_cons.mpr ⟨ht,hs⟩
  | edge a b d z =>
    cases s with
    | nil => exact valid_cons.mpr ⟨ht,hs⟩
    | cons t s =>
      cases t with
      | tri => exact valid_cons.mpr ⟨ht,hs⟩
      | edge u v e w =>
        have hs' := (valid_cons.mp hs).2
        simp only [push]
        split
        · split
          · exact hs'
          · exact valid_cons.mpr ⟨ht,hs'⟩
        exact valid_cons.mpr ⟨ht,hs⟩

theorem valid_compress {s : List Atom} (hs : Valid s) : Valid (compress s) := by
  induction s with
  | nil => exact hs
  | cons t s ih =>
    obtain ⟨ht,hs⟩ := valid_cons.mp hs
    exact valid_push ht (ih hs)

theorem paint_cover (neg : Bool) (r x y : ℝ) (lo hi : ℤ) (hr : r ≤ hi)
    {dep ext : ℕ} (he : dep+ext ≤ 13) {i : ℕ} (hi' : i < 40) (j : ℕ) :
    Covers (cell i j) (macroBox (cell i j)) neg r x y (paint lo hi dep ext (tile i j)) := by
  let c := cell i j
  have hc : 0 ≤ c.h := Int.natCast_nonneg _
  unfold paint
  by_cases h : (tile i j).cell.h = 0
  · rw [ite_eq_left h]
    refine ⟨safe_nil,?_⟩
    intro _ _
    change (cell i j).h = 0 at h
    simp [h]
  rw [ite_eq_right h]
  apply donors_cover c hc lo hi hr
  apply Aligned.full c hi'
  split_ifs <;> omega

theorem safe_flat {s : List Tile} {f : Tile → List Atom} {neg : Bool} {r x y : ℝ}
    (hs : ∀ t ∈ s, Safe neg r x y (f t)) :
    Safe neg r x y (s.flatMap f) := by
  induction s with
  | nil => exact safe_nil
  | cons t s ih =>
    rw [List.flatMap_cons]
    exact (hs t (by simp)).append (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))

theorem mass_flat {s : List Tile} {f : Tile → List Atom} {neg : Bool} {r x y : ℝ}
    (hs : ∀ t ∈ s, Safe neg r x y (f t)) {t : Tile} (ht : t ∈ s) :
    massAt (f t) neg r x y ≤ massAt (s.flatMap f) neg r x y := by
  induction s with
  | nil => simp at ht
  | cons a s ih =>
    rw [List.flatMap_cons,mass_append]
    have hs' := fun u (hu : u ∈ s) => hs u (List.mem_cons_of_mem _ hu)
    rcases List.mem_cons.mp ht with rfl|ht
    · exact le_add_of_nonneg_right (safe_flat hs').nn
    · exact le_add_of_nonneg_of_le (hs a (by simp)).nn (ih hs' ht)

theorem scene_safe (neg : Bool) {q : Quad} {dep ext : ℕ} (he : dep+ext ≤ 13)
    (r x y : ℝ) (hr : r ≤ q.peak) :
    Safe neg r x y (scene q dep ext) := by
  have ht : ∀ t ∈ tiles, Safe neg r x y (paint q.bot q.peak dep ext t) := by
    intro t h
    obtain ⟨i,hi,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h'
    exact (paint_cover neg r x y _ _ hr he (List.mem_range.mp hi) j).toSafe
  have h := safe_flat ht
  exact ⟨valid_compress h.valid, h.nn.trans_eq (compress_sum _ _ _ _ _).symm⟩

theorem scene_covers (neg : Bool) {q : Quad} {dep ext : ℕ} (he : dep+ext ≤ 13)
    {r x y : ℝ} (hr : r ≤ q.peak) {i j : ℕ} (hi : i < 40) (hj : j < 40)
    (hb : Within (macroBox (cell i j)) x y) (ht : clock (cell i j) x y ≤ r) :
    ((H i j:ℝ) / 4000) ≤ massAt (scene q dep ext) neg r x y := by
  have hs : ∀ t ∈ tiles, Safe neg r x y (paint q.bot q.peak dep ext t) := by
    intro t h
    obtain ⟨u,hu,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h'
    exact (paint_cover neg r x y _ _ hr he (List.mem_range.mp hu) v).toSafe
  have hm : tile i j ∈ tiles :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  rw [scene,compress_sum]
  apply le_trans _ (mass_flat hs hm)
  apply le_trans _ ((paint_cover neg r x y _ _ hr he hi j).cover hb ht)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4000)]
  simp only [cell,Int.cast_natCast]
  exact_mod_cast (show H i j ≤ ((H i j + 3999)/4000)*4000 by omega)

end Wavefront.Prellberg.Check

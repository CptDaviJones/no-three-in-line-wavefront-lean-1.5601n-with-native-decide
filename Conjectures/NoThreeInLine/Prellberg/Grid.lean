import Conjectures.NoThreeInLine.Prellberg.Scene
import Conjectures.NoThreeInLine.Prellberg.Lines

/-! The finite board and its earlier neighbours on an oriented primitive line. -/
noncomputable section
namespace Wavefront.Prellberg
open JointScan Check Finset

def coord (k a : ℕ) : ℝ := ((a:ℝ)+1/2)*P / (40*k)
def time (k : ℕ) (z : Point) :=
  clock (cell (z.1/k) (z.2/k)) (coord k z.1) (coord k z.2)

theorem coord_range {k a : ℕ} (hk : 0 < k) (ha : a < 40*k) :
    coord k a ∈ Set.Ico (0:ℝ) P := by
  have he : (a:ℝ)+1 ≤ 40*k := by exact_mod_cast ha
  unfold coord P
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    push_cast
    linarith

theorem coord_cell {k : ℕ} (hk : 0 < k) (a : ℕ) :
    coord k a ∈ Set.Ico (((a/k)*A:ℕ):ℝ) (↑((a/k)*A)+(A:ℝ)) := by
  have h₁ : ((a/k:ℕ):ℝ)*k ≤ a := by exact_mod_cast Nat.div_mul_le_self a k
  have h₂ : (a:ℝ)+1 ≤ ((a/k:ℕ):ℝ)*k+k := by exact_mod_cast Nat.lt_div_mul_add (a:=a) hk
  unfold coord A P
  simp only [Set.mem_Ico]
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  push_cast
  constructor <;> linarith

theorem within_grid {k : ℕ} (hk : 0 < k) (z : Point) :
    Within (macroBox (cell (z.1/k) (z.2/k))) (coord k z.1) (coord k z.2) :=
  ⟨coord_cell hk z.1,coord_cell hk z.2⟩

theorem cell_flip {i j : ℕ} (hi : i < 40) (hj : j < 40) :
    (cell j i).φ = (cell i j).φ.swap := by
  have he (u v : ℕ) (hu : u < 41) (hv : v < 41) : Phi u v = Phi v u :=
    symmPhi ⟨_,hu⟩ ⟨_,hv⟩
  simp only [cell,Quad.swap,Quad.tab]
  congr 1 <;> apply he <;> omega

theorem clock_flip {i j : ℕ} (hi : i < 40) (hj : j < 40) (x y : ℝ) :
    clock (cell j i) y x = clock (cell i j) x y := by
  unfold clock warp
  rw [cell_flip hi hj]
  simp only [cell,Quad.swap,rinterp]
  rw [min_comm]
  ring

theorem time_swap {k : ℕ} (hk : 0 < k) {z : Point} (hz : z ∈ board (40*k)) :
    time k z.swap = time k z :=
  clock_flip (index_lt hk hz).1 (index_lt hk hz).2 _ _

theorem m_swap {k : ℕ} (hk : 0 < k) {z : Point} (hz : z ∈ board (40*k)) :
    m k z.swap = m k z := by rw [m,m,raw_swap hk hz]

def Early (k : ℕ) (p z : Point) := z ≠ p ∧ z ∈ board (40*k) ∧ time k z ≤ time k p
def Inc (p z : Point) (u v : ℤ) := ∃ i : ℤ, (z.1:ℤ) = p.1 + u*i ∧ (z.2:ℤ) = p.2 + v*i
open scoped Classical in
def lineSites (k : ℕ) (p : Point) (neg : Bool) (d b : ℕ) : Finset Point :=
  (board (40*k)).filter fun z => time k z ≤ time k p ∧ Inc p z d (slope neg*b)

theorem mem_sites {k : ℕ} {p z : Point} {neg : Bool} {d b : ℕ} :
    z ∈ lineSites k p neg d b ↔
      z ∈ board (40*k) ∧ time k z ≤ time k p ∧ Inc p z d (slope neg*b) := by
  simp [lineSites]

def lineMass (k : ℕ) (p : Point) (neg : Bool) (d b : ℕ) :=
  ∑ z ∈ lineSites k p neg d b, m k z

theorem lineMass_nonneg (k : ℕ) (p : Point) (neg : Bool) (d b : ℕ) :
    0 ≤ lineMass k p neg d b := sum_nonneg fun z _ => m_nonneg k z

theorem labels (k : ℕ) (p : Point) (neg : Bool) (d b : ℕ) :
    ∃ j : Point → ℤ, Set.InjOn j ↑(lineSites k p neg d b) ∧
      ∀ z ∈ lineSites k p neg d b, (z.1:ℤ) = p.1 + (d:ℤ)*j z ∧
      (z.2:ℤ) = p.2 + slope neg*b*j z := by
  have h := fun z (hz : z ∈ lineSites k p neg d b) => (mem_sites.mp hz).2.2
  unfold Inc at h
  choose! j hj using h
  refine ⟨j,?_,hj⟩
  intro z hz z' hz' he
  have h₁ := hj _ hz
  have h₂ := hj _ hz'
  rw [he] at h₁
  exact Prod.ext (by omega) (by omega)

theorem coarse {k : ℕ} (hk : 0 < k) (p : Point) (neg : Bool) {d : ℕ}
    (hd : 0 < d) (hd' : d ≤ 40*k) (b : ℕ) :
    lineMass k p neg d b * d ≤ 12 := by
  let N := 40*k
  let J := Chord.indices 0 N p.1 d
  have hN : (0:ℝ) < N := by unfold N; positivity
  have hd₀ : (0:ℝ) < d := by exact_mod_cast hd
  have hd₁ : (d:ℝ) ≤ N := by exact_mod_cast hd'
  obtain ⟨j,hj,hpos⟩ := labels k p neg d b
  have hs : (lineSites k p neg d b).image j ⊆ J := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hx : z.1 < N := mem_range.mp (mem_product.mp (mem_sites.mp hz).1).1
    have he : (p.1:ℝ)+j z*(d:ℝ) = z.1 := by rw [mul_comm];exact_mod_cast (hpos z hz).1.symm
    dsimp only [J]
    rw [Chord.mem_indices hd₀,he]
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast hx⟩
  have hc : ((lineSites k p neg d b).card:ℝ) ≤ (J.card:ℝ) := by
    exact_mod_cast (card_image_of_injOn hj).symm.le.trans (card_le_card hs)
  have he : ((lineSites k p neg d b).card:ℝ)*d ≤ 2*N := by
    have hh := (abs_lt.mp (Chord.count_error (t:=p.1) (a:=0) hN.le hd₀)).2
    rw [sub_zero] at hh
    have hh' : (J.card:ℝ)-1 ≤ N/(d:ℝ) := by dsimp [J];linarith
    linarith [mul_le_mul_of_nonneg_right hc hd₀.le,(le_div_iff₀ hd₀).mp hh']
  apply le_trans (mul_le_mul_of_nonneg_right (sum_le_sum
    (s:=lineSites k p neg d b) (f:=m k) (g:=fun _ => 5.57/(N:ℝ))
    (fun z hz => site_bound hk (mem_sites.mp hz).1)) hd₀.le)
  rw [sum_const,nsmul_eq_mul]
  field_simp
  linarith


def stride (k d : ℕ) : ℝ := P*d / ((40*k : ℕ):ℝ)
theorem stride_pos {k d : ℕ} (hk : 0 < k) (hd : 0 < d) : 0 < stride k d := by
  unfold stride P
  positivity

theorem coord_add (k a u d : ℕ) (j : ℤ) (hx : (a:ℤ) = u+(d:ℤ)*j) :
    coord k a = coord k u + j*stride k d := by
  have he : (a:ℝ) = u+(d:ℝ)*j := by exact_mod_cast hx
  unfold coord stride
  rw [he]
  push_cast
  ring

theorem coord_slope (k a u b d : ℕ) (hd : 0 < d) (v : Dir) (j : ℤ)
    (hv : v.m = (b:ℝ)/d) (hy : (a:ℤ) = u+slope v.neg*b*j) :
    coord k a = coord k u + v.s*v.m*(j*stride k d) := by
  have he : (a:ℝ) = u+v.s*b*j := by unfold Dir.s;exact_mod_cast hy
  unfold coord stride
  rw [he,hv]
  push_cast
  by_cases hk : k = 0
  · simp [hk]
  field_simp
  ring

/-- All the discrete input needed from a spatial certificate at a root. -/
structure Anchor (k : ℕ) (p : Point) (o : Root) (w : W) (s : List Atom) : Prop where
  hd : 0 ≤ o.d
  hx : X o w = coord k p.1
  hy : Y o w = coord k p.2
  safe : ∀ neg x y, Safe neg (τ o w) x y s
  dominates : ∀ neg z, z ∈ board (40*k) → time k z ≤ time k p →
    (raw k z:ℝ) / 4000 ≤ massAt s neg (τ o w) (coord k z.1) (coord k z.2)

theorem Anchor.flip {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) (hp : p ∈ board (40*k)) :
    Anchor k p.swap o.swap (flipW w) s := by
  refine ⟨h.hd,by rw [X_flip];exact h.hy,by rw [Y_flip];exact h.hx,?_,?_⟩
  · rw [τ_flip];exact h.safe
  · rw [τ_flip,time_swap hk hp]; exact h.dominates

theorem anchor_grid {k : ℕ} (hk : 0 < k) (p : Point) {o : Root} (hd : 0 ≤ o.d)
    {w : W} (hx : X o w = coord k p.1) (hy : Y o w = coord k p.2)
    (ht : time k p ≤ τ o w) {dep ext : ℕ} (he : dep + ext ≤ 13) :
    Anchor k p o w (scene o.tau dep ext) := by
  have hr : τ o w ≤ o.tau.peak := bl_le _ _
  refine ⟨hd,hx,hy,fun neg x y => scene_safe neg he _ x y hr,?_⟩
  intro neg z hz he'
  have hi := index_lt hk hz
  exact scene_covers neg he hr hi.1 hi.2 (within_grid hk z) (he'.trans ht)

theorem Anchor.sample {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) {d b : ℕ} (hd : 0 < d)
    (v : Dir) (hv : v.m = (b:ℝ)/d) :
    (∑ z ∈ lineSites k p v.neg d b, (raw k z:ℝ)/4000) ≤
      ∑ i ∈ samples o w (stride k d), massAt s v.neg (τ o w) (X o w + i*stride k d)
        (Y o w + v.s*v.m*(i*stride k d)) := by
  obtain ⟨j,hj,hpos⟩ := labels k p v.neg d b
  apply sum_le_sum_of_injOn j hj
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have ha := mem_range.mp (mem_product.mp (mem_sites.mp hz).1).1
    rw [samples,Chord.mem_indices (stride_pos hk hd),h.hx,← coord_add _ _ _ _ _ (hpos z hz).1]
    exact coord_range hk ha
  · intro z hz
    obtain ⟨hx,hy⟩ := hpos z hz
    rw [h.hx,h.hy,← coord_add _ _ _ _ _ hx,← coord_slope _ _ _ _ _ hd v _ hv hy]
    exact h.dominates _ _ (mem_sites.mp hz).1 (mem_sites.mp hz).2.1
  · exact fun _ _ _ => (h.safe _ _ _).nn

def remainder (s : List Atom) : ℝ := scale * errAt s / 2500

theorem remainder_nn (s : List Atom) : 0 ≤ remainder s :=
  div_nonneg (mul_nonneg scale_pos.le (errAt_nonneg s)) (by norm_num)

theorem Anchor.mass {k : ℕ} {p : Point} {o : Root} {w : W} {s : List Atom}
    (h : Anchor k p o w s) (hk : 0 < k) {d b : ℕ} (hd : 0 < d)
    (v : Dir) (hv : v.m = (b:ℝ)/d) :
    (lineMass k p v.neg d b - remainder s / ((40*k : ℕ):ℝ)) * d ≤
      scale * budget (accumulate o v.neg v.n s) w v / (128*D) := by
  have hh := stride_pos hk hd
  have hp := mul_le_mul_of_nonneg_right (h.sample hk hd v hv) hh.le
  have hu := hp.trans (budget_sound o w v h.hd hh s (h.safe v.neg 0 0).valid)
  have he : lineMass k p v.neg d b =
      scale / (2500*((40*k:ℕ):ℝ)) * ∑ z ∈ lineSites k p v.neg d b, (raw k z:ℝ)/4000 := by
    simp only [lineMass,m,unitMass,← mul_sum,← sum_div]
    push_cast
    ring
  rw [he]
  unfold remainder D
  unfold stride P at hu
  push_cast at hu ⊢
  have hs := scale_pos
  field_simp at hu ⊢
  linarith only [hu]

end Wavefront.Prellberg

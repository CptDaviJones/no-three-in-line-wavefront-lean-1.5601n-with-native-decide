import Conjectures.NoThreeInLine.Prellberg.Pairs
import Conjectures.NoThreeInLine.Prellberg.Spatial

/-! Rescaling to approach the exact constant in Prellberg's note.
The mass and risk conditions are strict for every multiplier below the endpoint. -/
noncomputable section
namespace Wavefront.Prellberg
open JointScan Finset Filter
open scoped Classical Topology

def limitScale := Real.pi / Real.sqrt (3*cap) / scale
def exactBound := (12480795587/8000000000 : ℝ) * (Real.pi / Real.sqrt (3*(328986/100000 : ℝ)))
def ratio (a : ℝ) := a^2 * scale^2 * (3*cap) / Real.pi^2

theorem limit_pos : 0 < limitScale := by unfold limitScale scale cap; positivity
theorem mean_pos : 0 < mean := by norm_num [mean,scale]
theorem exact_eq : exactBound = limitScale * mean := by
  have hs := scale_pos
  rw [exactBound,limitScale,mean,show (328986/100000:ℝ) = cap by norm_num [cap]]
  field_simp

theorem angular_strict {a : ℝ} (ha : 0 < a) (ha' : a < limitScale) : ratio a < 1 := by
  have hs := scale_pos
  have hc : 0 < 3*cap := by norm_num [cap]
  rw [limitScale,lt_div_iff₀ hs,lt_div_iff₀ (Real.sqrt_pos.mpr hc)] at ha'
  have he := pow_lt_pow_left₀ ha' (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,mul_pow,Real.sq_sqrt hc.le] at he
  exact (div_lt_one (by positivity)).mpr he

theorem linear_strict {a : ℝ} (ha' : a < limitScale) : a*1.994 < 2 := by
  have hr : 3.14 < Real.sqrt (3*cap) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num [cap]
  have hl : limitScale < 1.002 := by
    unfold limitScale
    rw [div_lt_iff₀ scale_pos,div_lt_iff₀ (by linarith : 0 < Real.sqrt (3*cap))]
    unfold scale
    linarith [Real.pi_lt_d6]
  linarith

theorem exact_gt : (1.5601013769:ℝ) < exactBound := by
  have hc : 0 < 3*(328986/100000 : ℝ) := by norm_num
  have hp := Real.pi_gt_d20
  rw [exactBound,← mul_div_assoc,lt_div_iff₀ (Real.sqrt_pos.mpr hc)]
  have he : Real.sqrt (3*(328986/100000 : ℝ)) < 3.14158877004 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  linarith

def scaled (a : ℝ) (k : ℕ) (p : Point) := a*m k p

theorem scaled_capacity {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 2 ≤ k) :
    Sweep.Capacity (a*5.57) (a*1.994) (40*k) (scaled a k) := by
  have h := capacity hk
  constructor
  · intro p hp
    obtain ⟨hl,hu⟩ := h.site p hp
    rw [scaled,mul_div_assoc]
    exact ⟨mul_nonneg ha.le hl,mul_le_mul_of_nonneg_left hu ha.le⟩
  · intro p hp q hq hne
    simpa only [Paper.lineMass,scaled,← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (h.line p hp q hq hne) ha.le

theorem scaled_risk (a : ℝ) (k : ℕ) (p : Point) (S : Finset Point) :
    Sweep.pairRisk p (scaled a k) S = a^2 * Sweep.pairRisk p (m k) S := by
  simp only [Sweep.pairRisk,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  unfold Sweep.pairProduct scaled
  split <;> ring

theorem scaled_total (a : ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ p ∈ board (40*k), scaled a k p = a*mean*((40*k:ℕ):ℝ) := by
  simp only [scaled,← Finset.mul_sum,total_mass hk,mul_assoc]

theorem grid_tends : Tendsto (fun k : ℕ => 40*k) atTop atTop :=
  tendsto_atTop_mono (fun k => by change k ≤ 40*k;omega) tendsto_id

theorem grid_real : Tendsto (fun k : ℕ => ((40*k:ℕ):ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp grid_tends

theorem AllBlocks.risk (h : AllBlocks) {a ρ : ℝ} (ha : 0 < a) (hr : ratio a < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ p ∈ board (40*k), 0 < scaled a k p →
      Sweep.pairRisk p (scaled a k) ((board (40*k)).filter fun z =>
        0 < scaled a k z ∧ time k z ≤ time k p ∧ z ≠ p) ≤ ρ * Real.log (↑(40*k:ℕ)) := by
  obtain ⟨C,hC⟩ := h.uniform
  have hlog := Real.tendsto_log_atTop.comp grid_real
  filter_upwards [eventually_gt_atTop 0,
    tendsto_atTop.1 hlog ((a^2*C/2)/(ρ-ratio a))] with k hk hb
  intro p hp hpos
  have hm : 0 < m k p := pos_of_mul_pos_right hpos ha.le
  have hs : ((board (40*k)).filter fun z =>
      0 < scaled a k z ∧ time k z ≤ time k p ∧ z ≠ p) = prior k p := by
    ext z
    simp [prior,scaled,mul_pos_iff_of_pos_left ha]
  rw [hs,scaled_risk]
  have h₀ := pair_risk hk hp
  have h₁ := hC k hk p hp hm
  have h₂ : a^2*C/2 ≤ Real.log (↑(40*k:ℕ)) * (ρ-ratio a) :=
    (div_le_iff₀ (sub_pos.mpr hr)).mp hb
  have h₃ : a^2 * (scale^2 * cap * factor k + C) / 2 ≤ ρ * Real.log (↑(40*k:ℕ)) := by
    unfold ratio at h₂
    unfold factor
    simp only [div_eq_mul_inv] at h₂ ⊢
    linarith only [h₂]
  exact (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans (by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
      (by norm_num)).trans h₃)


theorem AllBlocks.grid (h : AllBlocks) {a c : ℝ} (ha : 0 < a) (ha' : a < limitScale)
    (hc : c < a * mean) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Finset Point, Legal (40*k) S ∧ c*((40*k:ℕ):ℝ) ≤ S.card := by
  obtain ⟨ρ,hr,hr'⟩ := exists_between (angular_strict ha ha')
  have hs := Sweep.clock_sweep (α:=ℝ) (by positivity : 0 < a*5.57)
    (linear_strict ha') hr' (sub_pos.mpr hc)
  filter_upwards [eventually_ge_atTop 2, h.risk ha hr, grid_tends.eventually hs] with k hk hb he
  obtain ⟨S,hS,hcard⟩ := he (scaled a k) (time k) (scaled_capacity ha hk) hb
  rw [scaled_total _ (by omega)] at hcard
  exact ⟨S,hS,by linarith⟩

theorem enlarge {m n : ℕ} {S : Finset Point} (h : Legal m S) (hmn : m ≤ n) : Legal n S :=
  ⟨fun z hz => ⟨lt_of_lt_of_le (h.1 z hz).1 hmn,lt_of_lt_of_le (h.1 z hz).2 hmn⟩,h.2⟩

theorem AllBlocks.eventually (h : AllBlocks) {c : ℝ} (hc : c < exactBound) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset Point, Legal n S ∧ c*n ≤ S.card := by
  have he : max 0 c < exactBound := max_lt (by linarith [exact_gt]) hc
  obtain ⟨b,hb,hb'⟩ := exists_between he
  rw [exact_eq,← div_lt_iff₀ mean_pos] at hb'
  obtain ⟨a,ha,ha'⟩ := exists_between hb'
  have ha₀ : 0 < a := (div_pos (lt_of_le_of_lt (le_max_left _ _) hb) mean_pos).trans ha
  have hg := h.grid ha₀ ha' ((div_lt_iff₀ mean_pos).mp ha)
  have hc' : c < b := (le_max_right ..).trans_lt hb
  have hpad := tendsto_atTop.1 grid_real (39*max 0 c / (b-c))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hg.and hpad)
  filter_upwards [eventually_ge_atTop (40*K)] with n hn
  let k := n/40
  have h₁ : 40*k ≤ n := by dsimp [k];omega
  have h₂ : n ≤ 40*k+39 := by dsimp [k];omega
  obtain ⟨⟨S,hS,hcard⟩,hp⟩ := hK k (by dsimp [k];omega)
  have hp' : 39*max 0 c ≤ ((40*k:ℕ):ℝ)*(b-c) := (div_le_iff₀ (sub_pos.mpr hc')).mp hp
  have hd : (n:ℝ) - ↑(40*k:ℕ) ≤ 39 := by
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast h₂)
  have hn' : 0 ≤ (n:ℝ)-↑(40*k:ℕ) := sub_nonneg.mpr (by exact_mod_cast h₁)
  have hu := mul_le_mul (le_max_right 0 c) hd hn' (le_max_left 0 c)
  exact ⟨S,enlarge hS h₁,by linarith only [hcard,hp',hu]⟩

end Wavefront.Prellberg

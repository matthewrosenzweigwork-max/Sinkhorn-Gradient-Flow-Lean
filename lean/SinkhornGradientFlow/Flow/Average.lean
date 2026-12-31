module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Time averages and limits of curves

Two facts used for the time average of the total variance (lines 3360–3375 of the manuscript): averages of a
function tending to zero tend to zero, and the lower limit is unchanged by a perturbation tending to zero. -/

public section
open MeasureTheory Filter Topology Set
noncomputable section
namespace SGF

/-- averages of a continuous function tending to zero tend to zero -/
theorem tendsto_average_zero {h : ℝ → ℝ} (hc : ContinuousOn h (Ici 0)) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, h t) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 h0 (η / 2) (half_pos hη)
  set R := max S 0
  have hR : 0 ≤ R := le_max_right _ _
  have hint {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable h volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]; exact hc.mono fun t ht => ha.trans ht.1
  set C := |∫ t in (0 : ℝ)..R, h t|
  refine ⟨max (R + 1) (2 * C / η + 1), fun T hT => ?_⟩
  have h1 : R + 1 ≤ T := (le_max_left _ _).trans hT
  have h2 : 2 * C / η + 1 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h3 : |∫ t in R..T, h t| ≤ η / 2 * |T - R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (f := h) fun t ht => ?_
    rw [uIoc_of_le (by linarith)] at ht
    have := hS t ((le_max_left _ _).trans ht.1.le)
    rw [dist_zero_right] at this
    exact this.le
  have h4 : 2 * C < η * T := by
    have : 2 * C / η < T := by linarith
    rw [div_lt_iff₀ hη] at this
    linarith
  rw [dist_zero_right, norm_mul, norm_inv, Real.norm_of_nonneg hT0.le, inv_mul_lt_iff₀ hT0,
    ← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hR) (hint hR (by linarith : R ≤ T)), Real.norm_eq_abs]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ T - R)] at h3
  nlinarith

/-- the lower limit is monotone up to a perturbation tending to zero -/
theorem liminf_le_liminf_of_tendsto_sub {ι : Type*} {l : Filter ι} {A B : ι → ℝ}
    (h : Tendsto (fun i => A i - B i) l (𝓝 0)) :
    liminf (fun i => (B i : EReal)) l ≤ liminf (fun i => (A i : EReal)) l := by
  refine le_of_forall_lt fun z hz => ?_
  obtain ⟨b, hzb, hb⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  obtain ⟨a, hza, hab⟩ := EReal.lt_iff_exists_real_btwn.1 hzb
  have hab' : a < b := by exact_mod_cast hab
  refine hza.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_lt_of_lt_liminf hb (by isBoundedDefault), h.eventually (lt_mem_nhds (by linarith : a - b < 0))]
    with i h1 h2
  have h1' : b < B i := by exact_mod_cast h1
  exact_mod_cast (by linarith : a ≤ A i)

theorem liminf_eq_liminf_of_tendsto_sub {ι : Type*} {l : Filter ι} {A B : ι → ℝ}
    (h : Tendsto (fun i => A i - B i) l (𝓝 0)) :
    liminf (fun i => (A i : EReal)) l = liminf (fun i => (B i : EReal)) l :=
  le_antisymm (liminf_le_liminf_of_tendsto_sub (by simpa using h.neg)) (liminf_le_liminf_of_tendsto_sub h)

end SGF

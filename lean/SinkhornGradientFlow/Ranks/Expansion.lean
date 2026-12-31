module
public import SinkhornGradientFlow.Plans.ConditionalMean
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Strict.Closeness
import SinkhornGradientFlow.Flow.Field
import Mathlib.Tactic

/-! # Expansion near an atom

Manuscript lines 8100-8125: near a point with `V_{s,ν}' > 0` the fields `V_{r,ν}` are uniformly increasing for `r` close to `s`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal
noncomputable section
namespace SGF

theorem exists_eventually_le_deriv_velocity (ε : Coeff) {ν s : PTwo ℝ} (hν : HasGaussianMoment ν.meas) {x : ℝ}
    (hV : 0 < deriv (velocity ε s ν) x) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {r : ι → PTwo ℝ}
    (hr : Tendsto (fun i => (r i : ProbabilityMeasure ℝ)) l (𝓝 s)) :
    ∃ κ > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ y ∈ Icc (x - δ) (x + δ), κ ≤ deriv (velocity ε (r i) ν) y := by
  refine ⟨deriv (velocity ε s ν) x / 2, half_pos hV, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨B, hB⟩ := l.exists_antitone_basis
  have hpos (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have key (n : ℕ) : ∃ i ∈ B n, ∃ y ∈ Icc (x - 1 / (n + 1)) (x + 1 / (n + 1)), deriv (velocity ε (r i) ν) y < deriv (velocity ε s ν) x / 2 := by
    have := (hcon _ (hpos n)).and_eventually (hB.1.mem_of_mem trivial : B n ∈ l)
    obtain ⟨i, ⟨y, hy, hy'⟩, hi⟩ := this.exists
    exact ⟨i, hi, y, hy, hy'⟩
  choose i hi y hy hy' using key
  have hy0 : Tendsto y atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hy n).1, (hy n).2]
  obtain ⟨b, hb0, hG⟩ := id hν
  have h1 := (tendsto_velocity_of_moment (tendsto_const_nhds (x := ε)) (hr.comp (hB.tendsto hi))
    (tendsto_const_nhds (x := (ν : ProbabilityMeasure ℝ))) hν hb0 ((integrable_iff_lintegral_ne_top b).1 hG) (fun n => le_rfl) hy0).2
  have h2 : Tendsto (fun n => deriv (velocity ε (r (i n)) ν) (y n)) atTop (𝓝 (deriv (velocity ε s ν) x)) := by
    have := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp h1
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] using this
  have h3 := le_of_tendsto h2 (.of_forall fun n => (hy' n).le)
  linarith

/-- the mean value form -/
theorem sub_le_velocity_sub (ε : Coeff) {ν r : PTwo ℝ} (hν : HasGaussianMoment ν.meas) {κ a b y z : ℝ}
    (h : ∀ w ∈ Icc a b, κ ≤ deriv (velocity ε r ν) w) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (hyz : y ≤ z) :
    κ * (z - y) ≤ velocity ε r ν z - velocity ε r ν y := by
  have hd := differentiable_velocity ε r hν
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn hd.differentiableOn
    (fun w hw => h w (interior_subset hw)) y hy z hz hyz

end SGF

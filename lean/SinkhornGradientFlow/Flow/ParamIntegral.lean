module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Derivatives of all orders under the integral sign

Used for mollifications and Gaussian averages in the proof of Theorem 2.14, l. 10329–10358. -/

public section
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace SGF
variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace Z] {μ : Measure Z}

/-- the derivatives of a parameter integral, with a local integrable bound for every derivative through order `l` -/
theorem jets_integral {H : V → Z → W} {l : ℕ} (hH : ∀ z, ContDiff ℝ l fun x => H x z)
    (hm : ∀ i ≤ l, ∀ x, AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun x => H x z) x) μ)
    (hb : ∀ i ≤ l, ∀ x₀, ∃ B : Z → ℝ, Integrable B μ ∧ ∀ᵐ z ∂μ, ∀ x ∈ Metric.ball x₀ 1, ‖iteratedFDeriv ℝ i (fun x => H x z) x‖ ≤ B z) :
    ContDiff ℝ l (fun x => ∫ z, H x z ∂μ) ∧
      ∀ i ≤ l, ∀ x, iteratedFDeriv ℝ i (fun x => ∫ z, H x z ∂μ) x = ∫ z, iteratedFDeriv ℝ i (fun x => H x z) x ∂μ := by
  have hi : ∀ i ≤ l, ∀ x, Integrable (fun z => iteratedFDeriv ℝ i (fun x => H x z) x) μ := fun i hi x => by
    obtain ⟨B, h1, h2⟩ := hb i hi x
    exact h1.mono' (hm i hi x) (h2.mono fun z hz => hz x (Metric.mem_ball_self one_pos))
  have key : HasFTaylorSeriesUpTo (l : ℕ∞ω) (fun x => ∫ z, H x z ∂μ) fun x i => ∫ z, iteratedFDeriv ℝ i (fun x => H x z) x ∂μ := by
    refine ⟨fun x => ?_, fun i hil x => ?_, fun i hil => ?_⟩
    · have h1 := (continuousMultilinearCurryFin0 ℝ V W).toContinuousLinearEquiv.integral_comp_comm (μ := μ) fun z => iteratedFDeriv ℝ 0 (fun x => H x z) x
      refine h1.symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
      simp
    · have hil' : i + 1 ≤ l := Nat.succ_le_of_lt (by exact_mod_cast hil)
      have hil0 : i ≤ l := by omega
      obtain ⟨B, h1, h2⟩ := hb (i + 1) hil' x
      let T : (V [×(i + 1)]→L[ℝ] W) ≃L[ℝ] (V →L[ℝ] V [×i]→L[ℝ] W) := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V) W).toContinuousLinearEquiv
      have h3 := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (E := V [×(i + 1)]→L[ℝ] W) (F := V →L[ℝ] V [×i]→L[ℝ] W) (μ := μ) T fun z => iteratedFDeriv ℝ (i + 1) (fun x => H x z) x
      have h4 : (∫ z, iteratedFDeriv ℝ (i + 1) (fun x => H x z) x ∂μ).curryLeft = ∫ z, (iteratedFDeriv ℝ (i + 1) (fun x => H x z) x).curryLeft ∂μ := h3.symm
      change HasFDerivAt _ (∫ z, iteratedFDeriv ℝ (i + 1) (fun x => H x z) x ∂μ).curryLeft x
      rw [h4]
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x z => iteratedFDeriv ℝ i (fun x => H x z) x) (bound := B)
        (F' := fun x z => (iteratedFDeriv ℝ (i + 1) (fun x => H x z) x).curryLeft) (Metric.ball_mem_nhds x one_pos) (.of_forall fun x => hm i hil0 x) (hi i hil0 x) ?_ ?_ h1 ?_
      · exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V) W).continuous.comp_aestronglyMeasurable (hm (i + 1) hil' x)
      · refine h2.mono fun z hz y hy => ?_
        have : ‖(iteratedFDeriv ℝ (i + 1) (fun x => H x z) y).curryLeft‖ = _ := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V) W).norm_map _
        rw [this]; exact hz y hy
      · refine ae_of_all _ fun z y _ => ?_
        exact ((contDiff_iff_ftaylorSeries.1 (hH z)).fderiv i hil y)
    · have hil' : i ≤ l := by exact_mod_cast hil
      refine continuous_iff_continuousAt.2 fun x => ?_
      obtain ⟨B, h1, h2⟩ := hb i hil' x
      refine tendsto_integral_filter_of_dominated_convergence B (.of_forall fun x => hm i hil' x) ?_ h1 (ae_of_all _ fun z => ?_)
      · filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy using h2.mono fun z hz => hz y hy
      · exact ((hH z).continuous_iteratedFDeriv (by exact_mod_cast hil')).continuousAt
  exact ⟨key.contDiff, fun i hil x => (key.eq_iteratedFDeriv (by exact_mod_cast hil) x).symm⟩

end SGF

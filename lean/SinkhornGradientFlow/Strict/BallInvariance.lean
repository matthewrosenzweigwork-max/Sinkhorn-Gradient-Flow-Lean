module
public import SinkhornGradientFlow.Strict.Basin
public import SinkhornGradientFlow.Strict.Transfer
public import SinkhornGradientFlow.Strict.OneSidedFlow
public import SinkhornGradientFlow.Strict.TransferFlow
public import SinkhornGradientFlow.Strict.MomentCompact
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # The flow stays in the balls around the sites (Corollary 5.4, l. 6112–6143) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ} {ε : Coeff} {p : PTwo V} {z : Fin n → V} {a : Weights n} {κ : ℝ}

/-- **a flow that starts in small balls with the right masses stays in the balls of radius `r`**, for every target close to `p` for which
the flow is well posed -/
theorem exists_ball_invariance (hp : HasGaussianMoment p.meas) (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ)
    (hF : 0 < forceBound ε p a z) {r : ℝ} (hr : 0 < r) (hdis : ∀ i j, i ≠ j → r ≤ ‖z i - z j‖) {lam : ℝ} (hl : 0 < lam) (K : ℝ≥0) :
    ∃ δ c₀ : ℝ, 0 < δ ∧ 0 < c₀ ∧ c₀ ≤ r / 4 ∧ ∀ p' : PTwo V, dist p' p ≤ δ → p' ∈ gaussianSet V lam K → ∀ K' : ℝ, 0 ≤ K' →
      IsOneSided ε p' K' → ∀ q : ℝ → PTwo V, IsFlow (fun _ => ε) p' q →
      (∀ i, a.1 i ≤ (q 0).meas.real (Metric.closedBall (z i) c₀)) → ∀ t ≥ 0, (q t).meas (⋃ i, Metric.closedBall (z i) r) = 1 := by
  have hh : 0 < 1 / forceBound ε p a z := by positivity
  obtain ⟨δ, c, c₀, hδ, hc, hc₀, hcr, hD, H⟩ := exists_transfer_core hp hs hh (div_lt_div_of_pos_right one_lt_two hF) hr hdis hl K
  refine ⟨δ, c₀, hδ, hc₀, hcr, fun p' hp' hmom K' hK' hone q hq h0 t ht => ?_⟩
  have hcl : IsClosed (⋃ i, Metric.closedBall (z i) r) := isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall
  -- the Euler iterates
  have hit : ∀ h : ℕ → ℝ, (∀ k, 0 < h k ∧ h k ≤ 1 / forceBound ε p a z) → ∀ k,
      (iterate ε p' h (q 0) k).meas (⋃ i, Metric.closedBall (z i) r) = 1 := fun h hh' k => by
    obtain ⟨C, hC⟩ := (H ε p' (by simpa using hδ.le) hp' hmom h hh').1 (q 0) 0 hδ.le (fun i => by simpa using h0 i)
    obtain ⟨h1, h2⟩ := hC k
    rw [mul_zero, sub_zero] at h2
    have h3 : (⋃ i, Metric.closedBall (C k i) (c₀ * Real.exp (-c * time h k))) ⊆ ⋃ i, Metric.closedBall (z i) r :=
      iUnion_mono fun i => by
        refine Metric.closedBall_subset_closedBall' ?_
        have h4 : Real.exp (-c * time h k) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
          exact mul_nonneg hc.le (time_nonneg (fun j => (hh' j).1.le) k)
        have h5 := mul_le_of_le_one_right hc₀.le h4
        rw [dist_eq_norm]
        linarith [h1 i]
    refine le_antisymm prob_le_one ?_
    have h6 := h2.trans (measureReal_mono h3)
    rwa [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ENNReal.ofReal_one] at h6
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht
  · exact hit (fun _ => 1 / forceBound ε p a z) (fun _ => ⟨hh, le_rfl⟩) 0
  -- the limit
  have h1 := hone.tendsto_iterate hK' hq ht
  have h2 : Tendsto (fun j : ℕ => ((iterate ε p' (fun _ => t / (j + 1)) (q 0) (j + 1) : PTwo V) : ProbabilityMeasure V)) atTop
      (𝓝 ((q t : PTwo V) : ProbabilityMeasure V)) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto _).comp h1
  have h3 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h2 hcl
  have h4 : ∀ᶠ j : ℕ in atTop, t / ((j : ℝ) + 1) ≤ 1 / forceBound ε p a z := by
    have h0 : Tendsto (fun j : ℕ => t / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
    exact h0.eventually (ge_mem_nhds hh)
  refine le_antisymm prob_le_one (le_trans (le_of_eq ?_) h3)
  refine (Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)).symm
  filter_upwards [h4] with j hj
  exact (hit (fun _ => t / ((j : ℝ) + 1)) (fun _ => ⟨by positivity, hj⟩) (j + 1)).symm

/-- the smooth initial law -/
theorem exists_smooth_law (a : Weights n) (z : Fin n → V) {c : ℝ} (hc : 0 < c) :
    ∃ (q₀ : PTwo V) (ρ : V → ℝ), ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ ⋃ i, Metric.closedBall (z i) c ∧ (q₀.meas = volume.withDensity fun x => ENNReal.ofReal (ρ x)) ∧
      ∀ i, a.1 i ≤ q₀.meas.real (Metric.closedBall (z i) c) := by
  let β : ∀ i, ContDiffBump (z i) := fun i => ⟨c / 2, c, half_pos hc, half_lt_self hc⟩
  set ρ : V → ℝ := fun x => ∑ i, a.1 i * (β i).normed volume x with hρ
  have hn : ∀ i x, 0 ≤ a.1 i * (β i).normed volume x := fun i x => mul_nonneg (a.2.1 i) ((β i).nonneg_normed x)
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => Finset.sum_nonneg fun i _ => hn i x
  have hsm : ContDiff ℝ ∞ ρ := ContDiff.sum fun i _ => contDiff_const.mul (β i).contDiff_normed
  have hU : IsCompact (⋃ i, Metric.closedBall (z i) c) := isCompact_iUnion fun i => isCompact_closedBall _ _
  have hts : tsupport ρ ⊆ ⋃ i, Metric.closedBall (z i) c := by
    refine closure_minimal (fun x hx => ?_) hU.isClosed
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 hx)
    have h1 : x ∈ Function.support ((β i).normed volume) := right_ne_zero_of_mul hi
    rw [(β i).support_normed_eq] at h1
    exact mem_iUnion.2 ⟨i, Metric.ball_subset_closedBall h1⟩
  have hcs : HasCompactSupport ρ := hU.of_isClosed_subset (isClosed_tsupport ρ) hts
  have hint : ∀ i, Integrable (fun x => a.1 i * (β i).normed volume x) := fun i => (β i).integrable_normed.const_mul _
  have hI : ∫ x, ρ x = 1 := by
    rw [hρ, integral_finsetSum _ fun i _ => hint i]
    simp only [integral_const_mul, (β _).integral_normed, mul_one]
    exact a.2.2
  have hρi : Integrable ρ := integrable_finsetSum _ fun i _ => hint i
  have hP : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (ρ x)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hρi (ae_of_all _ hρ0),
      hI, ENNReal.ofReal_one]
  have hae : ∀ᵐ x ∂(volume.withDensity fun x => ENNReal.ofReal (ρ x)), x ∈ ⋃ i, Metric.closedBall (z i) c := by
    rw [ae_withDensity_iff hsm.continuous.measurable.ennreal_ofReal]
    refine ae_of_all _ fun x hx => hts (subset_tsupport _ ?_)
    rw [Function.mem_support]
    rintro h0
    exact hx (by rw [h0, ENNReal.ofReal_zero])
  obtain ⟨R, hR⟩ := hU.isBounded.exists_norm_le
  have hM : HasFiniteMoment 2 (volume.withDensity fun x => ENNReal.ofReal (ρ x)) :=
    hasFiniteMoment_iff_memLp_id.2 (MemLp.of_bound aestronglyMeasurable_id R (hae.mono fun x hx => hR x hx))
  obtain ⟨q₀, e⟩ : ∃ q₀ : PTwo V, q₀.meas = volume.withDensity fun x => ENNReal.ofReal (ρ x) :=
    ⟨WassersteinSpace.mk ⟨_, hP⟩ hM, PTwo.meas_mk _ _⟩
  refine ⟨q₀, ρ, hsm, hρ0, hcs, hts, e, fun i => ?_⟩
  have hB : MeasurableSet (Metric.closedBall (z i) c) := Metric.isClosed_closedBall.measurableSet
  rw [e, measureReal_def, withDensity_apply _ hB, ← ofReal_integral_eq_lintegral_ofReal hρi.integrableOn (ae_of_all _ hρ0),
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ => hρ0 x)]
  calc a.1 i = ∫ x, a.1 i * (β i).normed volume x := by rw [integral_const_mul, (β i).integral_normed, mul_one]
    _ = ∫ x in Metric.closedBall (z i) c, a.1 i * (β i).normed volume x := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        have h1 : x ∉ Function.support ((β i).normed volume) := by
          rw [(β i).support_normed_eq]; exact fun h => hx (Metric.ball_subset_closedBall h)
        rw [Function.notMem_support.1 h1, mul_zero]
    _ ≤ _ := setIntegral_mono (hint i).integrableOn hρi.integrableOn fun x =>
        Finset.single_le_sum (f := fun i => a.1 i * (β i).normed volume x) (fun j _ => hn j x) (Finset.mem_univ i)

end SGF

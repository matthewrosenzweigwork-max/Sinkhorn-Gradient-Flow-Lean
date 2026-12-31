module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Flow.LabelPlan
public import SinkhornGradientFlow.Flow.Laws
import SinkhornGradientFlow.Flow.Continuity
import SinkhornGradientFlow.GaussianTarget.RiseDistance

/-! # From a two-point law to an analytic density

Remark 4.2 (`rise`) of the manuscript (line 4218), last step. The two-point law is approximated by images of the
Gaussian under increasing analytic maps, which play the part of the Gaussian convolutions in the text. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

/-- an analytic map of the line with derivative bounded below has a Lipschitz increasing inverse -/
theorem exists_lipschitz_inverse {S : ℝ → ℝ} {c : ℝ≥0} (hc : 0 < c) (hS : AnalyticOnNhd ℝ S univ)
    (hS' : ∀ y, (c : ℝ) ≤ deriv S y) : ∃ T : ℝ → ℝ, Monotone T ∧ LipschitzWith c⁻¹ T ∧ (∀ y, T (S y) = y) ∧
      (∀ x, S (T x) = x) ∧ AnalyticOnNhd ℝ T univ := by
  have hc' : (0 : ℝ) < c := hc
  have hd : Differentiable ℝ S := fun y => (hS y (mem_univ y)).differentiableAt
  have hinc : ∀ y y', y ≤ y' → c * (y' - y) ≤ S y' - S y := fun y y' h =>
    convex_univ.mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn
      hd.differentiableOn (fun x _ => hS' x) y (mem_univ _) y' (mem_univ _) h
  have hmono : StrictMono S := fun y y' h => by
    have := hinc y y' h.le
    nlinarith [mul_pos hc' (sub_pos.2 h)]
  have hsurj : Function.Surjective S := by
    refine hd.continuous.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop (f₁ := fun y => S 0 + c * y) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with y hy
        have := hinc 0 y hy
        linarith
      · exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hc')
    · have h1 : S ≤ᶠ[atBot] fun y => S 0 + c * y := by
        filter_upwards [eventually_le_atBot 0] with y hy
        have := hinc y 0 hy
        linarith
      exact tendsto_atBot_mono' atBot h1
        (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hc'))
  let e := hmono.orderIsoOfSurjective S hsurj
  have h1 : ∀ y, e.symm (S y) = y := fun y => e.symm_apply_apply y
  have h2 : ∀ x, S (e.symm x) = x := fun x => e.apply_symm_apply x
  refine ⟨e.symm, e.symm.monotone, LipschitzWith.of_dist_le_mul fun x x' => ?_, h1, h2, fun x _ => ?_⟩
  · rw [NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ hc', Real.dist_eq, Real.dist_eq]
    rcases le_total (e.symm x) (e.symm x') with h | h
    · have h3 := hinc _ _ h
      rw [h2, h2] at h3
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm x]
      linarith [le_abs_self (x' - x)]
    · have h3 := hinc _ _ h
      rw [h2, h2] at h3
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      linarith [le_abs_self (x - x')]
  · have h3 : AnalyticAt ℝ (⇑e.symm ∘ S) (e.symm x) := by
      rw [show ⇑e.symm ∘ S = id from funext h1]; exact analyticAt_id
    have h4 := (analyticAt_comp_iff_of_deriv_ne_zero (hS (e.symm x) (mem_univ _))
      (hc'.trans_le (hS' _)).ne').1 h3
    rwa [h2] at h4

/-- the image of the Gaussian under such a map has a positive analytic density -/
theorem hasAnalyticDensity_map {S : ℝ → ℝ} {c : ℝ≥0} (hc : 0 < c) (hS : AnalyticOnNhd ℝ S univ)
    (hS' : ∀ y, (c : ℝ) ≤ deriv S y) : HasAnalyticDensity ((gaussianReal 0 1).map S) := by
  obtain ⟨T, -, -, hTS, hST, hTa⟩ := exists_lipschitz_inverse hc hS hS'
  have hc' : (0 : ℝ) < c := hc
  have hp (y) : 0 < deriv S y := hc'.trans_le (hS' y)
  have hd : Differentiable ℝ S := fun y => (hS y (mem_univ y)).differentiableAt
  have hφ : AnalyticOnNhd ℝ (gaussianPDFReal 0 1) univ := fun x _ => by
    unfold gaussianPDFReal
    fun_prop
  refine ⟨fun x => gaussianPDFReal 0 1 (T x) * (deriv S (T x))⁻¹, fun x hx => ?_, fun x => ?_, ?_⟩
  · exact ((hφ _ (mem_univ _)).comp (hTa x hx)).mul
      ((((hS.deriv _ (mem_univ _))).comp (hTa x hx)).inv (hp _).ne')
  · exact mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (inv_pos.2 (hp _))
  · ext s hs
    have hs' : MeasurableSet (S ⁻¹' s) := hd.continuous.measurable hs
    have him : S '' (S ⁻¹' s) = s := image_preimage_eq s fun x => ⟨T x, hST x⟩
    rw [Measure.map_apply hd.continuous.measurable hs, withDensity_apply _ hs,
      gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ hs']
    conv_rhs => rw [← him]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hs' (fun y _ => (hd y).hasDerivAt.hasDerivWithinAt)
      (fun x _ y _ h => by rw [← hTS x, h, hTS])]
    refine setLIntegral_congr_fun hs' fun y _ => ?_
    simp only [hTS]
    rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (hp y), gaussianPDF]
    congr 1
    field_simp [(hp y).ne']

/-- the derivative of the distance depends on the law of the labels only -/
theorem inner_drift_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ε : Coeff)
    (γ : PTwo ℝ) {T : ℝ → ℝ} (hT : Measurable T) {X Y : Lp ℝ 2 P} (hY : Y =ᵐ[P] fun w => T (X w)) :
    ⟪X - Y, drift ε γ X⟫ = ∫ x, velocity ε (lawOf X) γ x * (x - T x) ∂(lawOf X).meas := by
  have hv := measurable_velocity ε (lawOf X) γ
  rw [L2.inner_def, lawOf_meas, integral_map (Lp.stronglyMeasurable X).measurable.aemeasurable
    (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub X Y, coeFn_drift ε γ X, hY] with w h1 h2 h3
  rw [h1, h2, Pi.sub_apply, h3]
  rfl

/-- the initial derivative at an increasing analytic image of the Gaussian -/
theorem rise_of_map {ε : Coeff} {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) {S : ℝ → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hS : AnalyticOnNhd ℝ S univ) (hS' : ∀ y, (c : ℝ) ≤ deriv S y) {Z : Lp ℝ 2 γ.meas}
    (hZ : Z =ᵐ[γ.meas] S) (hpos : 0 < ⟪Z - idLp γ, drift ε γ Z⟫) :
    ∃ q₀ : PTwo ℝ, HasAnalyticDensity q₀.meas ∧ ∀ q, IsFlow (fun _ => ε) γ q → q 0 = q₀ →
      ∃ c > 0, HasDerivWithinAt (fun t => dist (q t) γ ^ 2 / 2) c (Ici 0) 0 := by
  obtain ⟨T, hT, hK, hTS, hST, -⟩ := exists_lipschitz_inverse hc hS hS'
  have hd : Differentiable ℝ S := fun y => (hS y (mem_univ y)).differentiableAt
  have hZl : (lawOf Z).meas = γ.meas.map S := by rw [lawOf_meas, Measure.map_congr hZ]
  refine ⟨lawOf Z, by rw [hZl, hγ]; exact hasAnalyticDensity_map hc hS hS', fun q hq h0 => ?_⟩
  obtain ⟨Ω, _, P, _, X, hX, hqX⟩ := hq
  have hX0 : lawOf (X 0) = lawOf Z := (hqX 0 le_rfl).symm.trans h0
  have mX := measurePreserving_lawOf (X 0)
  rw [hX0, hZl] at mX
  have hTm := hT.measurable
  have mY : MeasurePreserving (fun w => T (X 0 w)) P γ.meas := by
    refine ⟨hTm.comp mX.measurable, ?_⟩
    rw [show (fun w => T (X 0 w)) = T ∘ X 0 from rfl, ← Measure.map_map hTm mX.measurable, mX.map_eq, Measure.map_map hTm hd.continuous.measurable,
      show T ∘ S = id from funext hTS, Measure.map_id]
  have hYL : MemLp (fun w => T (X 0 w)) 2 P := γ.memLp_id.comp_measurePreserving mY
  set Y : Lp ℝ 2 P := hYL.toLp _ with hYd
  have hY : Y =ᵐ[P] fun w => T (X 0 w) := hYL.coeFn_toLp
  have hYl : lawOf Y = γ := PTwo.ext_meas (by rw [lawOf_meas, Measure.map_congr hY, mY.map_eq])
  have hc0 : ⟪X 0 - Y, drift ε γ (X 0)⟫ = ⟪Z - idLp γ, drift ε γ Z⟫ := by
    rw [inner_drift_eq ε γ hTm hY, hX0, ← inner_drift_eq ε γ hTm]
    filter_upwards [hZ, coeFn_idLp γ] with y h1 h2
    rw [h1, h2, hTS]
  refine ⟨_, hpos, hc0 ▸ ?_⟩
  refine (hasDerivWithinAt_dist_sq hX hd.continuous.measurable hT hK hTS hYl ?_).congr_of_mem
    (fun t ht => ?_) self_mem_Ici
  · filter_upwards [hY] with w hw
    rw [hw, hST]
  · rw [hqX t ht]

/-- a two-point law with positive initial derivative suffices -/
theorem rise_of_step {ε : Coeff} {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) {A a z : ℝ} (hAa : A ≤ a)
    {Z : Lp ℝ 2 γ.meas} (hZ : Z =ᵐ[γ.meas] fun y => if z < y then a else A)
    (hpos : 0 < ⟪Z - idLp γ, drift ε γ Z⟫) :
    ∃ q₀ : PTwo ℝ, HasAnalyticDensity q₀.meas ∧ ∀ q, IsFlow (fun _ => ε) γ q → q 0 = q₀ →
      ∃ c > 0, HasDerivWithinAt (fun t => dist (q t) γ ^ 2 / 2) c (Ici 0) 0 := by
  let S : ℕ → ℝ → ℝ := fun n y => A + (a - A) * Real.sigmoid ((n + 1) * (y - z)) + (n + 1 : ℝ)⁻¹ * y
  have hb (n : ℕ) (y : ℝ) : |S n y| ≤ |A| + |a - A| + |y| := by
    have h1 : |(a - A) * Real.sigmoid ((n + 1) * (y - z))| ≤ |a - A| := by
      rw [abs_mul, abs_of_pos (Real.sigmoid_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.sigmoid_le_one _)
    have h2 : |(n + 1 : ℝ)⁻¹ * y| ≤ |y| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (by gcongr)) h2)
  have hSc (n : ℕ) : Continuous (S n) := by
    have := continuous_sigmoid; fun_prop
  have hidA : MemLp (fun y : ℝ => |A| + |a - A| + |y|) 2 γ.meas := (memLp_const _).add γ.memLp_id.abs
  have hSL (n : ℕ) : MemLp (S n) 2 γ.meas := hidA.mono (hSc n).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hb n y).trans (le_abs_self _))
  have hlim : Tendsto (fun n => (hSL n).toLp (S n)) atTop (𝓝 Z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => ‖(hSL n).toLp (S n) - Z‖ ^ 2) atTop (𝓝 0) := by
      have h2 (n : ℕ) : ‖(hSL n).toLp (S n) - Z‖ ^ 2 =
          ∫ y, (S n y - if z < y then a else A) ^ 2 ∂γ.meas := by
        rw [norm_sub_sq_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [(hSL n).coeFn_toLp, hZ] with y h3 h4
        rw [h3, h4]
      simp only [h2]
      have h5 : (0 : ℝ) = ∫ y, (0 : ℝ) ∂γ.meas := by simp
      rw [h5]
      refine tendsto_integral_of_dominated_convergence (fun y => (2 * (|A| + |a - A| + |y|)) ^ 2)
        (fun n => ?_) (hidA.const_mul 2).integrable_sq (fun n => ae_of_all _ fun y => ?_) ?_
      · exact (((hSc n).measurable.sub (Measurable.ite measurableSet_Ioi measurable_const
          measurable_const)).pow_const 2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        refine sq_le_sq' ?_ ?_
        all_goals
          have h6 := abs_le.1 (hb n y)
          have h7 := abs_le.1 (show |if z < y then a else A| ≤ |A| + |a - A| + |y| by
            split_ifs
            · have := abs_add_le A (a - A)
              rw [add_sub_cancel] at this
              linarith [abs_nonneg y]
            · linarith [abs_nonneg y, abs_nonneg (a - A)])
          linarith [h6.1, h6.2, h7.1, h7.2]
      · have hz : ∀ᵐ y ∂γ.meas, y ≠ z := by
          rw [hγ]
          have := noAtoms_gaussianReal (μ := 0) one_ne_zero
          exact (measure_singleton z : gaussianReal 0 1 {z} = 0) |> compl_mem_ae_iff.2
        filter_upwards [hz] with y hy
        have hn : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have h8 : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹ * y) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp hn).mul_const y
        have h9 : Tendsto (fun n : ℕ => Real.sigmoid ((n + 1) * (y - z))) atTop
            (𝓝 (if z < y then 1 else 0)) := by
          split_ifs with h
          · exact Real.tendsto_sigmoid_atTop.comp (hn.atTop_mul_const (sub_pos.2 h))
          · exact Real.tendsto_sigmoid_atBot.comp
              (hn.atTop_mul_const_of_neg (sub_neg.2 (lt_of_le_of_ne (not_lt.1 h) hy)))
        have h10 := ((((h9.const_mul (a - A)).const_add A).add h8).sub_const
          (if z < y then a else A)).pow 2
        convert h10 using 2
        split_ifs <;> ring
    have := h1.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have hcont : Continuous fun W : Lp ℝ 2 γ.meas => ⟪W - idLp γ, drift ε γ W⟫ :=
    (continuous_id.sub continuous_const).inner (continuous_drift ε γ)
  obtain ⟨n, hn⟩ := (((hcont.tendsto Z).comp hlim).eventually (lt_mem_nhds hpos)).exists
  have hd (y : ℝ) : HasDerivAt (S n) ((a - A) * (Real.sigmoid ((n + 1) * (y - z)) *
      (1 - Real.sigmoid ((n + 1) * (y - z))) * (n + 1)) + (n + 1 : ℝ)⁻¹) y := by
    have h1 : HasDerivAt (fun y : ℝ => (n + 1 : ℝ) * (y - z)) (n + 1) y := by
      simpa using ((hasDerivAt_id y).sub_const z).const_mul (n + 1 : ℝ)
    have h2 := (Real.hasDerivAt_sigmoid ((n + 1) * (y - z))).comp y h1
    have h3 := ((h2.const_mul (a - A)).const_add A).add ((hasDerivAt_id y).const_mul (n + 1 : ℝ)⁻¹)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
    rw [mul_one]
  refine rise_of_map (S := S n) (c := (n + 1 : ℝ≥0)⁻¹) hγ (by positivity) (fun y _ => ?_) (fun y => ?_)
    (hSL n).coeFn_toLp hn
  · have h1 : AnalyticAt ℝ (fun y : ℝ => (n + 1 : ℝ) * (y - z)) y := by fun_prop
    exact ((analyticAt_const.add (analyticAt_const.mul h1.sigmoid')).add (analyticAt_const.mul analyticAt_id))
  · rw [(hd y).deriv]
    push_cast
    have := Real.sigmoid_pos ((n + 1) * (y - z))
    have := Real.sigmoid_lt_one ((n + 1) * (y - z))
    have h1 : 0 ≤ (a - A) * (Real.sigmoid ((n + 1) * (y - z)) *
      (1 - Real.sigmoid ((n + 1) * (y - z))) * (n + 1)) := by
      have : 0 ≤ 1 - Real.sigmoid ((n + 1) * (y - z)) := by linarith
      have : 0 ≤ a - A := sub_nonneg.2 hAa
      positivity
    linarith

end SGF

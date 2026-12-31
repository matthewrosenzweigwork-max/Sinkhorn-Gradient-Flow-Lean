module
public import SinkhornGradientFlow.Plans.SelfFactor

/-! # Test functions against the Sinkhorn divergence, for Lemma 4.3

If `J` is the convolution of `F` with the Gaussian of variance `ε` and both have values in `[0,M]`, then
`∫ J dq - ∫ J dp ≤ 2 M (2 S_ε(q,p) / ε)^{1/2}`; manuscript lines 4483–4540. The self factors enter through
`J(x) K(x,y) = ∫ k(z-x) k(z-y) F(2z-y) dz`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- the product of the two smoothing kernels in the variable `w = 2z - x - y` -/
theorem lintegral_gaussk_mul_comp (ε : Coeff) (x y : V) {F : V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - y)) * F ((2 : ℝ) • z - y) =
      gaussK ε x y * ∫⁻ w, ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-‖w‖ ^ 2 / (2 * ε.1))) * F (x + w) := by
  have hε := ε.2
  set n := Module.finrank ℝ V with hn
  set G : V → ℝ≥0∞ := fun w => ENNReal.ofReal ((2 / (Real.pi * ε.1)) ^ ((n : ℝ) / 2) *
        Real.exp (-‖w‖ ^ 2 / (2 * ε.1))) * F (x + w) with hG
  have hGm : Measurable G := by fun_prop
  have h1 : ∀ z : V, ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - y)) * F ((2 : ℝ) • z - y) =
      gaussK ε x y * G ((2 : ℝ) • z - (x + y)) := by
    intro z
    have e1 : x + ((2 : ℝ) • z - (x + y)) = (2 : ℝ) • z - y := by abel
    have e2 : ‖z - x‖ ^ 2 + ‖z - y‖ ^ 2 = (‖(2 : ℝ) • z - (x + y)‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
      have := parallelogram_law_with_norm ℝ (z - x) (z - y)
      have a1 : z - x + (z - y) = (2 : ℝ) • z - (x + y) := by rw [two_smul]; abel
      have a2 : z - x - (z - y) = -(x - y) := by abel
      rw [a1, a2, norm_neg] at this
      nlinarith [this]
    simp only [hG]
    rw [e1, ← mul_assoc, gaussK, ← ENNReal.ofReal_mul (gaussk_nonneg _ _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 2
    unfold gaussk
    rw [← hn]
    have e3 : (2 / (Real.pi * ε.1)) ^ ((n : ℝ) / 2) =
        (2 / (Real.pi * ε.1)) ^ ((n : ℝ) / 4) * (2 / (Real.pi * ε.1)) ^ ((n : ℝ) / 4) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have e4 : Real.exp (-‖x - y‖ ^ 2 / (2 * ε.1)) * Real.exp (-‖(2 : ℝ) • z - (x + y)‖ ^ 2 / (2 * ε.1)) =
        Real.exp (-‖z - x‖ ^ 2 / ε.1) * Real.exp (-‖z - y‖ ^ 2 / ε.1) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      linarith [e2]
    rw [e3]
    linear_combination (-(2 / (Real.pi * ε.1)) ^ ((n : ℝ) / 4) * (2 / (Real.pi * ε.1)) ^ ((n : ℝ) / 4)) * e4
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  have h2 : ∫⁻ z : V, G ((2 : ℝ) • z - (x + y)) = ∫⁻ z : V, G ((2 : ℝ) • z) := by
    have := lintegral_sub_right_eq_self (μ := (volume : Measure V)) (fun z => G ((2 : ℝ) • z)) ((2 : ℝ)⁻¹ • (x + y))
    rw [← this]
    refine lintegral_congr fun z => ?_
    rw [smul_sub, smul_inv_smul₀ two_ne_zero]
  have h3 : ∫⁻ z : V, G ((2 : ℝ) • z) = ENNReal.ofReal |((2 : ℝ) ^ n)⁻¹| * ∫⁻ z : V, G z := by
    rw [← lintegral_map hGm (measurable_const_smul (2 : ℝ)), Measure.map_addHaar_smul _ two_ne_zero, ← hn,
      lintegral_smul_measure, smul_eq_mul]
  rw [h2, h3, ← lintegral_const_mul _ hGm]
  refine lintegral_congr fun w => ?_
  simp only [hG]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← mul_assoc]
  congr 1
  rw [abs_of_pos (by positivity), neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  have e5 : ((2 : ℝ) ^ n)⁻¹ = (1 / 4 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num, Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num),
      mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  rw [e5, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
  norm_num

variable {ε : Coeff} {q p : PTwo V} {f g : V → ℝ} {F J : V → ℝ≥0∞} {M : ℝ≥0∞}

/-- the double integral of `J(x) K(x,y)` in terms of `F` -/
theorem lintegral_gaussConv_mul_test {σ τ : Measure V} [SFinite σ] [SFinite τ] (hF : Measurable F)
    (hFJ : ∀ x y, ∫⁻ z, ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - y)) * F ((2 : ℝ) • z - y) =
      gaussK ε x y * J x) :
    ∫⁻ z, gaussConv ε σ z * ∫⁻ y, ENNReal.ofReal (gaussk ε (z - y)) * F ((2 : ℝ) • z - y) ∂τ =
      ∫⁻ x, ∫⁻ y, gaussK ε x y * J x ∂τ ∂σ := by
  have m1 : Measurable fun w : V × V => ENNReal.ofReal (gaussk ε (w.1 - w.2)) * F ((2 : ℝ) • w.1 - w.2) := by fun_prop
  have h1 : ∀ z, gaussConv ε σ z * ∫⁻ y, ENNReal.ofReal (gaussk ε (z - y)) * F ((2 : ℝ) • z - y) ∂τ =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - y)) * F ((2 : ℝ) • z - y) ∂τ ∂σ := by
    intro z
    rw [gaussConv, ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun y => (mul_assoc _ _ _).symm
  simp_rw [h1]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (Measurable.lintegral_prod_right'
    (f := fun w : (V × V) × V => ENNReal.ofReal (gaussk ε (w.1.1 - w.1.2)) * ENNReal.ofReal (gaussk ε (w.1.1 - w.2)) *
      F ((2 : ℝ) • w.1.1 - w.2)) (by fun_prop)))]
  refine lintegral_congr fun x => ?_
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  exact lintegral_congr fun y => hFJ x y

/-- the same double integral with `J` on the side of the second factor -/
theorem lintegral_gaussConv_mul_test' {σ τ : Measure V} [SFinite σ] [SFinite τ] (hJ : Measurable J) :
    ∫⁻ z, gaussConv ε τ z * ∫⁻ x, ENNReal.ofReal (gaussk ε (z - x)) * J x ∂σ =
      ∫⁻ x, ∫⁻ y, gaussK ε x y * J x ∂τ ∂σ := by
  have h1 : ∀ z, ∫⁻ x, ENNReal.ofReal (gaussk ε (z - x)) * J x ∂σ = gaussConv ε (σ.withDensity J) z := by
    intro z
    rw [gaussConv, lintegral_withDensity_eq_lintegral_mul _ hJ (by fun_prop)]
    exact lintegral_congr fun x => mul_comm _ _
  simp_rw [h1, mul_comm (gaussConv ε τ _)]
  rw [lintegral_gaussConv_mul_self, lintegral_withDensity_eq_lintegral_mul _ hJ
    (Measurable.lintegral_prod_right' (f := fun z : V × V => gaussK ε z.1 z.2) (by fun_prop))]
  refine lintegral_congr fun x => ?_
  have m : Measurable fun y => gaussK ε x y := by unfold gaussK; fun_prop
  rw [Pi.mul_apply, mul_comm, lintegral_mul_const _ m]

theorem IsDualPair.lintegral_test (h : IsDualPair ε q q f f) (hJ : Measurable J) :
    ∫⁻ x, ∫⁻ y, gaussK ε x y * J x ∂(selfFactor ε q f) ∂(selfFactor ε q f) = ∫⁻ x, J x ∂q.meas := by
  rw [← h.lintegral_optimalPlan (F := fun z => J z.1) (hJ.comp measurable_fst),
    ← lintegral_map hJ measurable_fst, ← Measure.fst, (isCoupling_optimalPlan ε q q).fst_eq]

/-- the Sinkhorn divergence controls the integrals of `J` -/
theorem lintegral_test_le (hF : Measurable F) (hJ : Measurable J) (hFM : ∀ x, F x ≤ M) (hJM : ∀ x, J x ≤ M)
    (hFJ : ∀ x y, ∫⁻ z, ENNReal.ofReal (gaussk ε (z - x)) * ENNReal.ofReal (gaussk ε (z - y)) * F ((2 : ℝ) • z - y) =
      gaussK ε x y * J x) (q p : PTwo V) :
    ∫⁻ x, J x ∂q.meas ≤ ∫⁻ x, J x ∂p.meas + 2 * M * ENNReal.ofReal √(2 * sinkhornDiv ε q p / ε.1) := by
  have hε := ε.2
  obtain ⟨f, hf⟩ := exists_isDualPair_self ε q
  obtain ⟨g, hg⟩ := exists_isDualPair_self ε p
  set σ := selfFactor ε q f with hσ
  set τ := selfFactor ε p g with hτ
  set S := gaussConv ε σ with hS
  set T := gaussConv ε τ with hT
  have hSm : Measurable S := measurable_gaussConv ε σ
  have hTm : Measurable T := measurable_gaussConv ε τ
  set A : V → ℝ≥0∞ := fun z => ∫⁻ y, ENNReal.ofReal (gaussk ε (z - y)) * F ((2 : ℝ) • z - y) ∂σ with hA
  set B : V → ℝ≥0∞ := fun z => ∫⁻ x, ENNReal.ofReal (gaussk ε (z - x)) * J x ∂τ with hB
  have hAm : Measurable A := Measurable.lintegral_prod_right'
    (f := fun w : V × V => ENNReal.ofReal (gaussk ε (w.1 - w.2)) * F ((2 : ℝ) • w.1 - w.2)) (by fun_prop)
  have hBm : Measurable B := Measurable.lintegral_prod_right'
    (f := fun w : V × V => ENNReal.ofReal (gaussk ε (w.1 - w.2)) * J w.2) (by fun_prop)
  have hAS : ∀ z, A z ≤ M * S z := fun z => by
    rw [hS, gaussConv, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun y => ?_
    rw [mul_comm]; gcongr; exact hFM _
  have hBT : ∀ z, B z ≤ M * T z := fun z => by
    rw [hT, gaussConv, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun y => ?_
    rw [mul_comm]; gcongr; exact hJM _
  have hS2 : ∫⁻ z, S z ^ 2 = 1 := hf.lintegral_gaussConv_sq
  have hT2 : ∫⁻ z, T z ^ 2 = 1 := hg.lintegral_gaussConv_sq
  set D : V → ℝ≥0∞ := fun z => ‖smoothFactor ε σ z - smoothFactor ε τ z‖ₑ with hD
  obtain ⟨hmem, hdiv⟩ := hf.smoothFactor_sub_le hg
  have hsm : ∀ ρ : Measure V, smoothFactor ε ρ = fun z => (gaussConv ε ρ z).toReal :=
    fun ρ => funext (smoothFactor_eq ε ρ)
  have hDm : Measurable D := by
    simp only [hD, hsm]
    exact (hSm.ennreal_toReal.sub hTm.ennreal_toReal).eNorm
  have hfin : ∀ {S : V → ℝ≥0∞}, Measurable S → ∫⁻ z, S z ^ 2 = 1 → ∀ᵐ z, S z < ⊤ := fun {S} hS h1 => by
    filter_upwards [ae_lt_top (hS.pow_const 2) (by rw [h1]; exact ENNReal.one_ne_top)] with z hz
    exact lt_top_iff_ne_top.2 fun h => by simp [h] at hz
  -- one side of the triangle inequality for `S` and `T`
  have hst : ∀ {a b : ℝ≥0∞}, a < ⊤ → b < ⊤ → a ≤ b + ‖a.toReal - b.toReal‖ₑ := fun {a b} ha hb => by
    lift a to ℝ≥0 using ha.ne
    lift b to ℝ≥0 using hb.ne
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.coe_toReal, ENNReal.coe_toReal, ← ENNReal.ofReal_coe_nnreal (p := a),
      ← ENNReal.ofReal_coe_nnreal (p := b), ← ENNReal.ofReal_add (NNReal.coe_nonneg b) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((a : ℝ) - b)])
  have hST : ∀ᵐ z, S z ≤ T z + D z := by
    filter_upwards [hfin hSm hS2, hfin hTm hT2] with z h1 h2
    simpa only [hD, hsm] using hst h1 h2
  set Δ : ℝ≥0∞ := ENNReal.ofReal √(2 * sinkhornDiv ε q p / ε.1) with hΔ
  have hint : 0 ≤ ∫ z, (smoothFactor ε σ z - smoothFactor ε τ z) ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hdiv' : ∫ z, (smoothFactor ε σ z - smoothFactor ε τ z) ^ 2 ≤ 2 * sinkhornDiv ε q p / ε.1 := by
    rw [le_div_iff₀ hε]; linarith
  have hD2 : ∫⁻ z, D z ^ 2 ≤ Δ ^ 2 := by
    rw [hΔ, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hint.trans hdiv')]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hdiv')
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun z => (smoothFactor ε σ z - smoothFactor ε τ z) ^ 2)
      hmem.integrable_sq (ae_of_all _ fun z => sq_nonneg _)]
    refine lintegral_congr fun z => ?_
    simp only [hD]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hCS : ∀ {W : V → ℝ≥0∞}, Measurable W → ∫⁻ z, W z ^ 2 = 1 → ∫⁻ z, D z * W z ≤ Δ := fun {W} hW h1 => by
    have h2 := lintegral_mul_sq_le (P := (volume : Measure V)) hDm.aemeasurable hW.aemeasurable
    rw [h1, mul_one] at h2
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h2.trans hD2)
  -- the three double integrals
  have e1 : ∫⁻ x, J x ∂q.meas = ∫⁻ z, S z * A z :=
    (hf.lintegral_test hJ).symm.trans (lintegral_gaussConv_mul_test hF hFJ).symm
  have e2 : ∫⁻ z, T z * A z = ∫⁻ z, S z * B z :=
    (lintegral_gaussConv_mul_test hF hFJ).trans (lintegral_gaussConv_mul_test' hJ).symm
  have e3 : ∫⁻ z, T z * B z = ∫⁻ x, J x ∂p.meas :=
    (lintegral_gaussConv_mul_test' hJ).trans (hg.lintegral_test hJ)
  have key : ∀ {W C : V → ℝ≥0∞}, Measurable W → ∫⁻ z, W z ^ 2 = 1 → Measurable C → (∀ z, C z ≤ M * W z) →
      ∫⁻ z, S z * C z ≤ (∫⁻ z, T z * C z) + M * Δ := fun {W C} hW hW2 hC hCW => by
    calc ∫⁻ z, S z * C z ≤ ∫⁻ z, (T z * C z + M * (D z * W z)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hST] with z hz
          calc S z * C z ≤ (T z + D z) * C z := by gcongr
            _ = T z * C z + D z * C z := add_mul _ _ _
            _ ≤ T z * C z + D z * (M * W z) := by gcongr; exact hCW z
            _ = _ := by ring
      _ = (∫⁻ z, T z * C z) + M * ∫⁻ z, D z * W z := by
          rw [lintegral_add_left (f := fun z => T z * C z) (hTm.mul hC),
            lintegral_const_mul _ (f := fun z => D z * W z) (hDm.mul hW)]
      _ ≤ _ := by gcongr; exact hCS hW hW2
  calc ∫⁻ x, J x ∂q.meas ≤ (∫⁻ z, T z * A z) + M * Δ := e1.trans_le (key hSm hS2 hAm hAS)
    _ ≤ (∫⁻ x, J x ∂p.meas + M * Δ) + M * Δ := by
        exact add_le_add_left ((e2.trans_le (key hTm hT2 hBm hBT)).trans_eq (congrArg (· + M * Δ) e3)) _
    _ = _ := by ring

end SGF

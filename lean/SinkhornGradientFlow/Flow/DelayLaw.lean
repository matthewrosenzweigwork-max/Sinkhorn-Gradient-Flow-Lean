module
public import SinkhornGradientFlow.Flow.DelayDensity
public import SinkhornGradientFlow.Flow.LowerRate
public import SinkhornGradientFlow.Flow.IsometryFlow
public import SinkhornGradientFlow.GaussianTarget.Reference
public import TauCeti.Probability.Distributions.Gaussian.Transforms

/-! # The scalar factors of the delay example: moments and energy

Support for Proposition 2.4 (manuscript lines 4757–4829). -/

public section
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-! ## Gaussian moments of the cosine -/

theorem integral_cos_standardReal (t : ℝ) : ∫ y, Real.cos (t * y) ∂gaussianReal 0 1 = Real.exp (-(t ^ 2 / 2)) := by
  rw [integral_cos_gaussianReal]; simp [neg_div]

theorem integrable_pow_gaussianReal (k : ℕ) : Integrable (fun y : ℝ => |y| ^ k) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow'
  simpa using h

theorem integral_mul_sin_standardReal (t : ℝ) :
    ∫ y, -(y * Real.sin (t * y)) ∂gaussianReal 0 1 = -(t * Real.exp (-(t ^ 2 / 2))) := by
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t y => Real.cos (t * y)) (F' := fun t y => -(y * Real.sin (t * y))) (bound := fun y => |y| ^ 1)
    (s := univ) (x₀ := t) univ_mem (Eventually.of_forall fun x => by fun_prop)
    (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)) (by fun_prop)
    (ae_of_all _ fun y z _ => ?_) (integrable_pow_gaussianReal 1) (ae_of_all _ fun y z _ => ?_)).2
  · simp only [integral_cos_standardReal] at h1
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (-(t * Real.exp (-(t ^ 2 / 2)))) t := by
      have h3 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
        have h4 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by simpa using ((hasDerivAt_id t).pow 2).div_const 2
        exact h4.neg
      exact h3.exp.congr_deriv (by ring)
    exact h1.unique h2
  · rw [norm_neg, norm_mul, pow_one]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · have h3 : HasDerivAt (fun t : ℝ => t * y) y z := by simpa using (hasDerivAt_id z).mul_const y
    exact h3.cos.congr_deriv (by ring)

theorem integral_sq_mul_cos_standardReal (t : ℝ) :
    ∫ y, y ^ 2 * Real.cos (t * y) ∂gaussianReal 0 1 = (1 - t ^ 2) * Real.exp (-(t ^ 2 / 2)) := by
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t y => -(y * Real.sin (t * y))) (F' := fun t y => -(y ^ 2 * Real.cos (t * y))) (bound := fun y => |y| ^ 2)
    (s := univ) (x₀ := t) univ_mem (Eventually.of_forall fun x => by fun_prop)
    ((integrable_pow_gaussianReal 1).mono' (by fun_prop) (ae_of_all _ fun y => ?_)) (by fun_prop)
    (ae_of_all _ fun y z _ => ?_) (integrable_pow_gaussianReal 2) (ae_of_all _ fun y z _ => ?_)).2
  · simp only [integral_mul_sin_standardReal] at h1
    have h2 : HasDerivAt (fun t : ℝ => -(t * Real.exp (-(t ^ 2 / 2)))) (-((1 - t ^ 2) * Real.exp (-(t ^ 2 / 2)))) t := by
      have h3 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
        have h4 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by simpa using ((hasDerivAt_id t).pow 2).div_const 2
        exact h4.neg
      exact ((hasDerivAt_id t).mul h3.exp).neg.congr_deriv (by simp only [id]; ring)
    have h4 := h1.unique h2
    rw [integral_neg] at h4
    linarith
  · rw [norm_neg, norm_mul, pow_one]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [norm_neg, norm_mul, norm_pow, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · have h3 : HasDerivAt (fun t : ℝ => t * y) y z := by simpa using (hasDerivAt_id z).mul_const y
    exact (h3.sin.const_mul y).neg.congr_deriv (by ring)

/-! ## The law with potential `delayPot` -/

variable {a c n : ℝ}

theorem exp_neg_delayPot (h : 2 * |a| + 2 * |c| ≤ 1 / 5) (x : ℝ) :
    Real.exp (-delayPot a c n x) = gaussianPDFReal 0 1 x * delayDensity a c n x := by
  have h0 : 0 < delayDensity a c n x := by linarith [(delayDensity_mem h (n := n) x).1]
  have h1 : 0 < √(2 * Real.pi) := by positivity
  have e : -delayPot a c n x = -(x ^ 2 / 2) + (-Real.log (√(2 * Real.pi)) + Real.log (delayDensity a c n x)) := by
    unfold delayPot; ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log h0, Real.exp_log h1, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  ring

theorem integral_mul_exp_neg_delayPot (h : 2 * |a| + 2 * |c| ≤ 1 / 5) (F : ℝ → ℝ) :
    ∫ x, F x * Real.exp (-delayPot a c n x) = ∫ x, F x * delayDensity a c n x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [exp_neg_delayPot h, smul_eq_mul]
  ring

/-- integration of a function against the density -/
theorem integral_mul_delayDensity {μ : Measure ℝ} [IsFiniteMeasure μ] {F : ℝ → ℝ} (hF : Integrable F μ) :
    ∫ x, F x * delayDensity a c n x ∂μ = ∫ x, F x ∂μ +
      a * (∫ x, F x * Real.cos (n * x) ∂μ - Real.exp (-(n ^ 2 / 2)) * ∫ x, F x ∂μ) +
      c * (∫ x, F x * Real.cos x ∂μ - Real.exp (-(1 / 2)) * ∫ x, F x ∂μ) := by
  have h1 : Integrable (fun x => F x * Real.cos (n * x)) μ :=
    hF.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)
  have h2 : Integrable (fun x => F x * Real.cos x) μ :=
    hF.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun y => by simpa using Real.abs_cos_le_one _)
  have i1 : Integrable (fun x => a * (F x * Real.cos (n * x) - Real.exp (-(n ^ 2 / 2)) * F x)) μ :=
    (h1.sub (hF.const_mul _)).const_mul a
  have i2 : Integrable (fun x => c * (F x * Real.cos x - Real.exp (-(1 / 2)) * F x)) μ :=
    (h2.sub (hF.const_mul _)).const_mul c
  have i3 : Integrable (fun x => F x + a * (F x * Real.cos (n * x) - Real.exp (-(n ^ 2 / 2)) * F x)) μ := hF.add i1
  have e (x : ℝ) : F x * delayDensity a c n x = F x + a * (F x * Real.cos (n * x) - Real.exp (-(n ^ 2 / 2)) * F x) +
      c * (F x * Real.cos x - Real.exp (-(1 / 2)) * F x) := by unfold delayDensity; ring
  simp only [e]
  rw [integral_add i3 i2, integral_add hF i1, integral_const_mul, integral_const_mul,
    integral_sub h1 (hF.const_mul _), integral_sub h2 (hF.const_mul _), integral_const_mul, integral_const_mul]

theorem integral_delayDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] : ∫ x, delayDensity a c n x ∂μ = 1 +
      a * (∫ x, Real.cos (n * x) ∂μ - Real.exp (-(n ^ 2 / 2))) + c * (∫ x, Real.cos x ∂μ - Real.exp (-(1 / 2))) := by
  have h := integral_mul_delayDensity (a := a) (c := c) (n := n) (μ := μ) (F := fun _ => 1) (integrable_const _)
  simpa using h

theorem integral_exp_neg_delayPot (h : 2 * |a| + 2 * |c| ≤ 1 / 5) : ∫ x, Real.exp (-delayPot a c n x) = 1 := by
  have h1 := integral_mul_exp_neg_delayPot (n := n) h fun _ => 1
  have h2 := integral_cos_standardReal 1
  simp only [one_mul, one_pow] at h1 h2
  rw [h1, integral_delayDensity, integral_cos_standardReal, h2]
  ring

/-- **the variance of the factor is one** for the right correction -/
theorem integral_sq_mul_exp_neg_delayPot (h : 2 * |a| + 2 * |c| ≤ 1 / 5)
    (hc : c * Real.exp (-(1 / 2)) = -(a * n ^ 2 * Real.exp (-(n ^ 2 / 2)))) :
    ∫ x, x ^ 2 * Real.exp (-delayPot a c n x) = 1 := by
  have h2 := integral_sq_mul_cos_standardReal 1
  have h3 : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_mul_cos_standardReal 0
  have h4 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 1) := by simpa using integrable_pow_gaussianReal 2
  simp only [one_mul, one_pow] at h2
  rw [integral_mul_exp_neg_delayPot (n := n) h fun x => x ^ 2, integral_mul_delayDensity h4, h3,
    integral_sq_mul_cos_standardReal, h2]
  linear_combination -hc

theorem meas_of_delayPot (h : 2 * |a| + 2 * |c| ≤ 1 / 5) {p γ : PTwo ℝ} (hp : HasPotential p (delayPot a c n))
    (hγ : γ.meas = gaussianReal 0 1) : p.meas = γ.meas.withDensity fun x => ENNReal.ofReal (delayDensity a c n x) := by
  have hp' : p.meas = volume.tilted fun x => -delayPot a c n x := hp
  rw [hp', Measure.tilted, hγ, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) continuous_delayDensity.measurable.ennreal_ofReal]
  congr 1; funext x
  rw [integral_exp_neg_delayPot h, div_one, exp_neg_delayPot h, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
  rfl

/-! ## The energy -/

variable {d : ℕ} {ε : Coeff}

theorem map_withDensity_iso {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (T : V ≃ᵃⁱ[ℝ] W) (μ : Measure V) {u : W → ℝ≥0∞} (hu : Measurable u) :
    (μ.withDensity fun x => u (T x)).map T = (μ.map T).withDensity u := by
  have hT : Measurable T := T.continuous.measurable
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs, setLIntegral_map hs hu hT]

theorem gaussianReal_map_line (T : ℝ ≃ᵃⁱ[ℝ] E 1) (hT : ∀ x, T x 0 = x) :
    (gaussianReal 0 1).map T = multivariateGaussian 0 1 := by
  have hm : Measurable fun x : E 1 => x 0 := by fun_prop
  have h1 : (stdGaussian (E 1)).map (fun x => x 0) = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map hm (PiLp.continuous_toLp 2 _).measurable]
    exact (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq
  rw [← h1, Measure.map_map T.continuous.measurable hm, multivariateGaussian_zero_one]
  have e : (T ∘ fun x : E 1 => x 0) = id := by
    funext x; ext i
    rw [Fin.fin_one_eq_zero i]
    exact hT _
  rw [e, Measure.map_id]

/-- **the energy of the factors** is controlled by the size of the conditional averages of the perturbation -/
theorem exists_sinkhornDiv_delay_le {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) {r : ℝ} (hr : IsCorrelation ε 1 r) :
    ∃ C > 0, ∀ (a c n δ : ℝ) (q : PTwo ℝ), 2 * |a| + 2 * |c| ≤ 1 / 5 → 0 < δ →
      2 * |a| * Real.exp (-((1 - r ^ 2) / 2 * n ^ 2)) + 2 * |c| ≤ δ →
      q.meas = γ.meas.withDensity (fun x => ENNReal.ofReal (delayDensity a c n x)) → sinkhornDiv ε q γ ≤ C * δ := by
  have hε := ε.2
  set T : ℝ ≃ᵃⁱ[ℝ] E 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.toAffineIsometryEquiv with hT
  have hT0 (x : ℝ) : T x 0 = x := OrthonormalBasis.singleton_repr _ _
  set γ' := PTwo.mapIso T γ with hγdef
  have hγ1 : γ'.meas = multivariateGaussian 0 1 := by rw [hγdef, PTwo.mapIso_meas, hγ, gaussianReal_map_line T hT0]
  set ρ : Fin 1 → ℝ := fun _ => r
  have hρ (i : Fin 1) : IsCorrelation ε ((fun _ => 1 : Fin 1 → ℝ) i) (ρ i) := hr
  have hγ' : γ'.meas = multivariateGaussian 0 (Matrix.diagonal fun _ => 1) := by rw [hγ1, Matrix.diagonal_one]
  have hf := isDualPair_gaussPot hγ' hρ
  have hrk : ε.1 * r = 1 - r ^ 2 := by have := hr.eq; linarith
  have hr0 := hr.pos
  have hr1 := hr.sq_lt_one
  have hm (x : E 1) : Measurable fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y)) :=
    ((measurable_planLog hf.measurable_left).comp measurable_prodMk_left).exp
  have hker (x : E 1) : gaussRow ε ρ x = γ'.meas.withDensity fun y =>
      ENNReal.ofReal (Real.exp (planLog ε (gaussPot ε ρ) (x, y))) := by rw [hγ']; exact gausskernel hρ x
  have hrow (x : E 1) : Integrable (fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y))) γ'.meas ∧
      ∫ y, Real.exp (planLog ε (gaussPot ε ρ) (x, y)) ∂γ'.meas = 1 := by
    have h1 : Integrable (fun _ : E 1 => (1 : ℝ)) (gaussRow ε ρ x) := integrable_const _
    have h2 : ∫ _, (1 : ℝ) ∂(gaussRow ε ρ x) = 1 := by simp
    rw [hker, integrable_withDensity_ofReal_iff (hm x) fun y => (Real.exp_pos _).le] at h1
    rw [hker, integral_withDensity_ofReal (hm x) fun y => (Real.exp_pos _).le] at h2
    simpa using And.intro h1 h2
  set K := ∫ z, |planLog ε (gaussPot ε ρ) z| ∂(γ'.meas.prod γ'.meas)
  have hK : 0 ≤ K := integral_nonneg fun z => abs_nonneg _
  refine ⟨ε.1 * (5 / 2 + 4 * K), by positivity, fun a c n δ q hac hδ hle hq => ?_⟩
  have hu : Measurable fun x : E 1 => delayDensity a c n (x 0) := continuous_delayDensity.measurable.comp (by fun_prop)
  have hq' : (PTwo.mapIso T q).meas = γ'.meas.withDensity fun x => ENNReal.ofReal (delayDensity a c n (x 0)) := by
    rw [PTwo.mapIso_meas, hq, hγdef, PTwo.mapIso_meas, ← map_withDensity_iso T _ hu.ennreal_ofReal]
    simp only [hT0]
  have hP (x : E 1) : |∫ y, Real.exp (planLog ε (gaussPot ε ρ) (x, y)) * delayDensity a c n (y 0) ∂γ'.meas - 1| ≤ δ := by
    have hc0 : Measurable fun y : E 1 => y 0 := by fun_prop
    have hP1 : IsProbabilityMeasure ((gaussRow ε ρ x).map fun y : E 1 => y 0) := ⟨by
      rw [Measure.map_apply hc0 MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hcos (t : ℝ) : ∫ y, Real.cos (t * y) ∂(gaussRow ε ρ x).map (fun y : E 1 => y 0) =
        Real.exp (-((1 - r ^ 2) / 2 * t ^ 2)) * Real.cos (t * (scalePoint ρ x) 0) := by
      rw [integral_map hc0.aemeasurable (by fun_prop), gaussRow,
        integral_cos_coord_gaussian _ (Matrix.PosSemidef.diagonal fun _ => by positivity)]
      congr 2
      simp [ρ, hrk]; ring
    have h1 := hcos 1
    simp only [one_mul, one_pow, mul_one] at h1
    have h2 : ∫ y, delayDensity a c n (y 0) ∂gaussRow ε ρ x =
        ∫ y, delayDensity a c n y ∂(gaussRow ε ρ x).map (fun y : E 1 => y 0) :=
      (integral_map hc0.aemeasurable continuous_delayDensity.aestronglyMeasurable).symm
    rw [← integral_withDensity_ofReal (hm x) fun y => (Real.exp_pos _).le, ← hker, h2, integral_delayDensity, hcos, h1]
    have b1 : |Real.exp (-((1 - r ^ 2) / 2 * n ^ 2)) * Real.cos (n * (scalePoint ρ x) 0) - Real.exp (-(n ^ 2 / 2))| ≤
        2 * Real.exp (-((1 - r ^ 2) / 2 * n ^ 2)) := by
      have e2 : Real.exp (-(n ^ 2 / 2)) ≤ Real.exp (-((1 - r ^ 2) / 2 * n ^ 2)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_nonneg (sq_nonneg n) (sq_nonneg r)]
      have h1 := abs_le.1 (Real.abs_cos_le_one (n * (scalePoint ρ x) 0))
      have h2 := Real.exp_pos (-(n ^ 2 / 2))
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have b2 : |Real.exp (-((1 - r ^ 2) / 2)) * Real.cos ((scalePoint ρ x) 0) - Real.exp (-(1 / 2))| ≤ 2 := by
      have h1 := abs_le.1 (Real.abs_cos_le_one ((scalePoint ρ x) 0))
      have h2 := Real.exp_pos (-(1 / 2 : ℝ))
      have h3 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have h4 := Real.exp_pos (-((1 - r ^ 2) / 2))
      have h5 : Real.exp (-((1 - r ^ 2) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine le_trans ?_ hle
    rw [show ∀ u v : ℝ, 1 + u + v - 1 = u + v by intros; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left b1 (abs_nonneg a)
    have := mul_le_mul_of_nonneg_left b2 (abs_nonneg c)
    linarith
  rw [← sinkhornDiv_mapIso T]
  refine (sinkhornDiv_perturb_le hf hrow hu (fun x => by linarith [(delayDensity_mem hac (n := n) (x 0)).1])
    (fun x => by linarith [(delayDensity_mem hac (n := n) (x 0)).2]) hq' hδ hP).trans_eq (by ring)

end SGF

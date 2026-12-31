module

public import SinkhornGradientFlow.Independent.StartTextDefs
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.NullSets

/-! # The truncated Gaussian (lines 17382 to 17393) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- **l. 17382–17393**: the truncated Gaussian: a coupling of the standard Gaussian with its conditional law on the ball of
radius `R_σ = A₀ √log(1/σ)`, equal inside the ball, centred, and `O(σ^J)`-close after multiplication by `σ` -/
theorem gaussian_truncation (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (Jx : ℝ) : ∃ A₁ : ℝ, ∀ A₀ ≥ A₁, ∃ C : ℝ, ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ π : Measure (V × V),
      π.map Prod.fst = stdGaussian V ∧
      π.map Prod.snd = ProbabilityTheory.cond (stdGaussian V) (Metric.closedBall 0 (A₀ * √(Real.log (1 / σ)))) ∧
      (∀ᵐ z ∂π, ‖z.1‖ ≤ A₀ * √(Real.log (1 / σ)) → z.2 = z.1) ∧ ∫ z, z.2 ∂π = 0 ∧
      √(∫ z, ‖σ • z.1 - σ • z.2‖ ^ 2 ∂π) ≤ C * σ ^ Jx := by
  obtain ⟨c, c0, ic⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian V)
  set γ := stdGaussian V with hγ
  set I := ∫ x, Real.exp (c * ‖x‖ ^ 2) ∂γ with hI
  have I0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have q0 : 0 ≤ 4 * |Jx| / c := by positivity
  refine ⟨1 + 4 * |Jx| / c, fun A₀ hA => ?_⟩
  have A1 : 1 ≤ A₀ := le_trans (le_add_of_nonneg_right q0) hA
  have A0 : 0 < A₀ := one_pos.trans_le A1
  have AJ : |Jx| ≤ c * A₀ ^ 2 / 4 := by
    have h1 : 4 * |Jx| / c ≤ A₀ ^ 2 :=
      le_trans (le_trans (le_add_of_nonneg_left zero_le_one) hA) (by nlinarith)
    rw [div_le_iff₀ c0] at h1
    linarith
  refine ⟨√(8 / c * I), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with σ hσ
  have s0 : 0 < σ := hσ.1
  have s1 : σ < 1 := hσ.2
  have L0 : 0 < Real.log (1 / σ) := Real.log_pos (by
    rw [lt_div_iff₀ s0, one_mul]
    exact s1)
  set R := A₀ * √(Real.log (1 / σ)) with hR
  have R0 : 0 < R := mul_pos A0 (Real.sqrt_pos.2 L0)
  set B : Set V := Metric.closedBall 0 R with hB
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have Bpos : γ B ≠ 0 := by
    intro h
    have v : volume B = 0 := by
      rw [hγ] at h
      exact TauCeti.Probability.volume_absolutelyContinuous_stdGaussian h
    exact ((Metric.measure_ball_pos volume (0 : V) R0).trans_le (measure_mono Metric.ball_subset_closedBall)).ne' v
  have P : IsProbabilityMeasure (ProbabilityTheory.cond γ B) := cond_isProbabilityMeasure Bpos
  set ν := ProbabilityTheory.cond γ B with hν
  have νB : ∀ᵐ y ∂ν, ‖y‖ ≤ R := by
    have : ∀ᵐ y ∂ν, y ∈ B := ae_cond_mem mB
    exact this.mono fun y hy => mem_closedBall_zero_iff.1 hy
  have scale : γ B • ν = γ.restrict B := by
    rw [hν, ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel Bpos (measure_ne_top _ _), one_smul]
  set dg : V → V × V := fun x => (x, x) with hdg
  have mdg : Measurable dg := measurable_id.prodMk measurable_id
  set π : Measure (V × V) := (γ.restrict B).map dg + (γ.restrict Bᶜ).prod ν with hπ
  have mfst : π.map Prod.fst = γ := by
    rw [hπ, Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst mdg, Measure.map_fst_prod, measure_univ,
      one_smul, show Prod.fst ∘ dg = id from rfl, Measure.map_id, Measure.restrict_add_restrict_compl mB]
  have msnd : π.map Prod.snd = ν := by
    rw [hπ, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd mdg, Measure.map_snd_prod,
      Measure.restrict_apply_univ, show Prod.snd ∘ dg = id from rfl, Measure.map_id, ← scale, ← add_smul,
      measure_add_measure_compl mB, measure_univ, one_smul]
  have inside : ∀ᵐ z ∂π, ‖z.1‖ ≤ R → z.2 = z.1 := by
    rw [hπ, ae_add_measure_iff]
    constructor
    · have m : MeasurableSet {z : V × V | ‖z.1‖ ≤ R → z.2 = z.1} :=
        (measurableSet_le measurable_fst.norm measurable_const).imp
          (measurableSet_eq_fun measurable_snd measurable_fst)
      rw [ae_map_iff mdg.aemeasurable m]
      exact .of_forall fun x _ => rfl
    · have a : ∀ᵐ x ∂γ.restrict Bᶜ, x ∈ Bᶜ := ae_restrict_mem mB.compl
      refine (Measure.quasiMeasurePreserving_fst.ae a).mono fun z hz h => ?_
      exact absurd (mem_closedBall_zero_iff.2 h) hz
  have mean : ∫ z, z.2 ∂π = 0 := by
    have e : ∫ z, z.2 ∂π = ∫ y, y ∂ν := by
      rw [← msnd, integral_map measurable_snd.aemeasurable (f := fun y : V => y) aestronglyMeasurable_id]
    have sym : γ.map (LinearIsometryEquiv.neg ℝ (E := V)) = γ := stdGaussian_map _
    have odd : ∫ y in B, y ∂γ = 0 := by
      have pre : (fun y : V => -y) ⁻¹' B = B := by
        ext y
        rw [mem_preimage, hB, mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_neg]
      have h : ∫ y in B, y ∂γ = ∫ y in B, -y ∂γ := by
        conv_lhs => rw [← sym]
        have f := setIntegral_map (μ := γ) (g := fun y : V => -y) (f := fun y : V => y) mB
          aestronglyMeasurable_id measurable_neg.aemeasurable
        rw [pre] at f
        exact f
      rw [integral_neg] at h
      have : (2 : ℝ) • ∫ y in B, y ∂γ = 0 := by
        rw [two_smul]
        nth_rw 2 [h]
        exact add_neg_cancel _
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    rw [e, hν, ProbabilityTheory.cond, integral_smul_measure, odd, smul_zero]
  refine ⟨π, mfst, msnd, inside, mean, ?_⟩
  -- the distance
  have i2 : Integrable (fun x : V => ‖x‖ ^ 2) γ :=
    (IsGaussian.memLp_two_id (μ := γ)).integrable_norm_pow two_ne_zero
  set F : V × V → ℝ := fun z => ‖σ • z.1 - σ • z.2‖ ^ 2 with hF
  have mF : Continuous F := by fun_prop
  have Fe : ∀ x y : V, F (x, y) = σ ^ 2 * ‖x - y‖ ^ 2 := fun x y => by
    change ‖σ • x - σ • y‖ ^ 2 = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg s0.le, mul_pow]
  set G : V → ℝ := fun x => σ ^ 2 * (4 * ‖x‖ ^ 2) with hG
  have iG : Integrable G (γ.restrict Bᶜ) := ((i2.const_mul 4).const_mul (σ ^ 2)).restrict
  have bd : ∀ᵐ z ∂(γ.restrict Bᶜ).prod ν, ‖F z‖ ≤ G z.1 := by
    have a : ∀ᵐ x ∂γ.restrict Bᶜ, x ∈ Bᶜ := ae_restrict_mem mB.compl
    refine ((Measure.quasiMeasurePreserving_fst.ae a).and (Measure.quasiMeasurePreserving_snd.ae νB)).mono
      fun z hz => ?_
    have big : R < ‖z.1‖ := lt_of_not_ge fun h => hz.1 (mem_closedBall_zero_iff.2 h)
    rw [Real.norm_of_nonneg (show 0 ≤ F z from sq_nonneg _)]
    change F (z.1, z.2) ≤ G z.1
    rw [Fe]
    change _ ≤ σ ^ 2 * (4 * ‖z.1‖ ^ 2)
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
    have d : ‖z.1 - z.2‖ ≤ 2 * ‖z.1‖ := (norm_sub_le _ _).trans (by linarith [hz.2])
    exact (pow_le_pow_left₀ (norm_nonneg _) d 2).trans_eq (by ring)
  have iF2 : Integrable F ((γ.restrict Bᶜ).prod ν) := (iG.comp_fst ν).mono' mF.aestronglyMeasurable bd
  have iF1 : Integrable F ((γ.restrict B).map dg) := by
    refine (integrable_map_measure mF.aestronglyMeasurable mdg.aemeasurable).2 ?_
    have e : F ∘ dg = fun _ => 0 := by
      funext x
      change F (x, x) = 0
      rw [Fe, sub_self, norm_zero]
      ring
    rw [e]
    exact integrable_const 0
  have tail : ∫ x in Bᶜ, ‖x‖ ^ 2 ∂γ ≤ 2 / c * I * Real.exp (-(c * R ^ 2 / 2)) := by
    have dom : ∀ x ∈ Bᶜ, ‖x‖ ^ 2 ≤ 2 / c * Real.exp (-(c * R ^ 2 / 2)) * Real.exp (c * ‖x‖ ^ 2) := by
      intro x hx
      have big : R < ‖x‖ := lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.2 h)
      have h1 : ‖x‖ ^ 2 ≤ 2 / c * Real.exp (c * ‖x‖ ^ 2 / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ c0]
        linarith [Real.add_one_le_exp (c * ‖x‖ ^ 2 / 2)]
      have h2 : Real.exp (c * ‖x‖ ^ 2 / 2) ≤ Real.exp (-(c * R ^ 2 / 2)) * Real.exp (c * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R0.le big.le 2) c0.le
        linarith
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
    have h := setIntegral_mono_on i2.integrableOn
      ((ic.const_mul (2 / c * Real.exp (-(c * R ^ 2 / 2)))).integrableOn (s := Bᶜ)) mB.compl dom
    rw [integral_const_mul] at h
    have le : ∫ x in Bᶜ, Real.exp (c * ‖x‖ ^ 2) ∂γ ≤ I :=
      setIntegral_le_integral ic (.of_forall fun _ => (Real.exp_pos _).le)
    refine h.trans ((mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring))
  have total : ∫ z, F z ∂π ≤ σ ^ 2 * (4 * (2 / c * I * Real.exp (-(c * R ^ 2 / 2)))) := by
    have z1 : ∫ z, F z ∂(γ.restrict B).map dg = 0 := by
      rw [integral_map mdg.aemeasurable mF.aestronglyMeasurable]
      refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
      change F (x, x) = 0
      rw [Fe, sub_self, norm_zero]
      ring
    have z2 : ∫ z, F z ∂(γ.restrict Bᶜ).prod ν ≤ ∫ x in Bᶜ, G x ∂γ := by
      have h := integral_mono_ae iF2 (iG.comp_fst ν) (bd.mono fun z hz => (le_abs_self _).trans hz)
      refine h.trans_eq ?_
      rw [integral_fun_fst G, probReal_univ, one_smul]
    rw [hπ, integral_add_measure iF1 iF2, z1, zero_add]
    refine z2.trans ?_
    rw [hG]
    dsimp only
    rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tail (by norm_num)) (sq_nonneg σ)
  have expR : Real.exp (-(c * (A₀ ^ 2 * Real.log (1 / σ)) / 2)) = σ ^ (c * A₀ ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos s0]
    congr 1
    rw [one_div, Real.log_inv]
    ring
  have final : ∫ z, F z ∂π ≤ (√(8 / c * I) * σ ^ Jx) ^ 2 := by
    refine total.trans ?_
    have sq : (√(8 / c * I) * σ ^ Jx) ^ 2 = 8 / c * I * (σ ^ Jx) ^ 2 := by
      rw [mul_pow √(8 / c * I), Real.sq_sqrt (show 0 ≤ 8 / c * I by positivity)]
    have e : Real.exp (-(c * R ^ 2 / 2)) = σ ^ (c * A₀ ^ 2 / 2) := by
      rw [hR, mul_pow, Real.sq_sqrt L0.le, expR]
    rw [sq, e]
    have p : σ ^ 2 * σ ^ (c * A₀ ^ 2 / 2) ≤ (σ ^ Jx) ^ 2 := by
      rw [← Real.rpow_natCast σ 2, ← Real.rpow_add s0, ← Real.rpow_natCast (σ ^ Jx) 2, ← Real.rpow_mul s0.le]
      refine Real.rpow_le_rpow_of_exponent_ge s0 s1.le ?_
      push_cast
      linarith [le_abs_self Jx]
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ 8 / c * I by positivity)
    linear_combination this
  have nn : 0 ≤ √(8 / c * I) * σ ^ Jx := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg s0.le _)
  rw [Real.sqrt_le_left nn]
  exact final

end SGF.StartText

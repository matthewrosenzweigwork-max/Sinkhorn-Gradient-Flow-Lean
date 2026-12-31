module
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Flow.EntropyFlow
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.GaussianTarget.PlanMoments
import SinkhornGradientFlow.Flow.TimeIntegral
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Strict.TargetBounds
import TauCeti.Analysis.Convex.Strong

/-! # The entropy with respect to the target grows at most linearly

Manuscript, l. 7976–8000. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.OneTarget

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {m L : ℝ} {U : V → ℝ} {p q : PTwo V}

/-- a potential of the class lies below its Taylor polynomial with curvature `L` -/
theorem le_quadratic (hU : IsClass m L U) (x : V) : U x ≤ U 0 + ⟪gradient U 0, x⟫ + L / 2 * ‖x‖ ^ 2 := by
  have hd : Differentiable ℝ U := hU.contDiff_two.differentiable (by norm_num)
  have h3 : HessianGE (-L) fun y => -U y := fun y v => by
    have e : iteratedFDeriv ℝ 2 (fun y => -U y) y = -iteratedFDeriv ℝ 2 U y := iteratedFDeriv_neg_apply (f := U)
    rw [e, neg_mul]
    exact neg_le_neg (hU.2.2 y v)
  have h := (HessianGE.strongConvexOn hU.contDiff_two.neg h3).add_add_le_of_hasFDerivWithinAt (mem_univ 0) (mem_univ x) (hd 0).hasFDerivAt.neg.hasFDerivWithinAt
  simp only [_root_.neg_apply, sub_zero] at h
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  linarith

/-- and above the one with curvature `m` -/
theorem quadratic_le (hU : IsClass m L U) (x : V) : U 0 + ⟪gradient U 0, x⟫ + m / 2 * ‖x‖ ^ 2 ≤ U x := by
  have hd : Differentiable ℝ U := hU.contDiff_two.differentiable (by norm_num)
  have h := (HessianGE.strongConvexOn hU.contDiff_two hU.2.1).add_add_le_of_hasFDerivWithinAt (mem_univ 0) (mem_univ x) (hd 0).hasFDerivAt.hasFDerivWithinAt
  simp only [sub_zero] at h
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  exact h

theorem ratio_bound (hU : IsClass m L U) {σ : ℝ} (hσ : 0 < σ) (z x : V) :
    U x - ‖x - z‖ ^ 2 / (2 * σ ^ 2) ≤ U 0 + ⟪gradient U 0 + (σ ^ 2)⁻¹ • z, x⟫ - ((σ ^ 2)⁻¹ - L) * ‖x‖ ^ 2 / 2 := by
  have h1 := le_quadratic hU x
  have h2 : ‖x - z‖ ^ 2 / (2 * σ ^ 2) = (σ ^ 2)⁻¹ * (‖x‖ ^ 2 - 2 * ⟪z, x⟫ + ‖z‖ ^ 2) / 2 := by
    rw [norm_sub_sq_real, real_inner_comm]; field_simp
  have h3 : 0 ≤ (σ ^ 2)⁻¹ * ‖z‖ ^ 2 := by positivity
  rw [inner_add_left, real_inner_smul_left, h2]
  linarith

theorem exists_abs_le (hU : IsClass m L U) : ∃ C, 0 ≤ C ∧ ∀ x, |U x| ≤ C * (1 + ‖x‖ ^ 2) := by
  refine ⟨|U 0| + ‖gradient U 0‖ + |m| + |L|, by positivity, fun x => ?_⟩
  have h1 := le_quadratic hU x
  have h2 := quadratic_le hU x
  have h3 := abs_le.1 (abs_real_inner_le_norm (gradient U 0) x)
  have h4 : ‖gradient U 0‖ * ‖x‖ ≤ ‖gradient U 0‖ * (1 + ‖x‖ ^ 2) := by gcongr; nlinarith [sq_nonneg (‖x‖ - 1)]
  have h5 : |U 0| ≤ |U 0| * (1 + ‖x‖ ^ 2) := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg ‖x‖])
  have h6 : ∀ c : ℝ, |c / 2 * ‖x‖ ^ 2| ≤ |c| * (1 + ‖x‖ ^ 2) := fun c => by
    rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg ‖x‖)]
    nlinarith [mul_nonneg (abs_nonneg c) (sq_nonneg ‖x‖), abs_nonneg c]
  have h7 := abs_le.1 (h6 m)
  have h8 := abs_le.1 (h6 L)
  have h9 := abs_le.1 (le_refl |U 0|)
  have h10 : 0 ≤ |m| * (1 + ‖x‖ ^ 2) := by positivity
  have h11 : 0 ≤ |L| * (1 + ‖x‖ ^ 2) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem integrable_potential (hU : IsClass m L U) (q : PTwo V) : Integrable U q.meas := by
  obtain ⟨C, -, hC⟩ := exists_abs_le hU
  exact (((integrable_const 1).add (q.memLp_id.integrable_norm_pow two_ne_zero)).const_mul C).mono' hU.1.continuous.aestronglyMeasurable (ae_of_all _ hC)

/-- the logarithm of the density of the target -/
theorem llr_target (hU : IsClass m L U) (hp : HasPotential p U) (hq : q.meas ≪ volume) :
    llr q.meas p.meas =ᵐ[q.meas] fun x => logDensity q.meas x + (U x + Real.log (∫ y, Real.exp (-U y))) := by
  obtain ⟨hZ, hd⟩ := hp.density
  set Z := ∫ y, Real.exp (-U y) with hZd
  have cU := hU.1.continuous
  have hm : Measurable fun x => ENNReal.ofReal (Z⁻¹ * Real.exp (-U x)) := by fun_prop
  have hpos : ∀ x, 0 < Z⁻¹ * Real.exp (-U x) := fun x => mul_pos (inv_pos.2 hZ) (Real.exp_pos _)
  have hvp : volume ≪ p.meas := by
    rw [hd]; exact withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (hpos x)).ne')
  have hqp := hq.trans hvp
  have h1 := hq (Measure.rnDeriv_mul_rnDeriv (μ := q.meas) (ν := p.meas) (κ := volume) hqp)
  have h2 : p.meas.rnDeriv volume =ᵐ[volume] fun x => ENNReal.ofReal (Z⁻¹ * Real.exp (-U x)) := by rw [hd]; exact Measure.rnDeriv_withDensity volume hm
  filter_upwards [h1, hq h2, Measure.rnDeriv_pos (μ := q.meas) (ν := p.meas) hqp, hqp (Measure.rnDeriv_lt_top q.meas p.meas)] with x w1 w2 w3 w4
  rw [logDensity, ← w1, Pi.mul_apply, w2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos x).le, Real.log_mul (ENNReal.toReal_pos w3.ne' w4.ne).ne' (hpos x).ne',
    Real.log_mul (inv_pos.2 hZ).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv, llr]
  ring

theorem volume_ac (hU : IsClass m L U) (hp : HasPotential p U) : volume ≪ p.meas ∧ p.meas ≪ volume := by
  obtain ⟨hZ, hd⟩ := hp.density
  have cU := hU.1.continuous
  rw [hd]
  exact ⟨withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 hZ) (Real.exp_pos _))).ne'), withDensity_absolutelyContinuous _ _⟩

/-- finite entropy with respect to the target -/
theorem klDiv_target_ne_top_iff (hU : IsClass m L U) (hp : HasPotential p U) : klDiv q.meas p.meas ≠ ⊤ ↔ q.meas ≪ volume ∧ Integrable (logDensity q.meas) q.meas := by
  obtain ⟨a1, a2⟩ := volume_ac hU hp
  have hi : Integrable (fun x => U x + Real.log (∫ y, Real.exp (-U y))) q.meas := (integrable_potential hU q).add (integrable_const _)
  rw [klDiv_ne_top_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h1.trans a2
    refine ⟨h3, ((h2.congr (llr_target hU hp h3)).sub hi).congr (ae_of_all _ fun x => ?_)⟩
    simp
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans a1, (h2.add hi).congr (llr_target hU hp h1).symm⟩

theorem toReal_klDiv_target (hU : IsClass m L U) (hp : HasPotential p U) (hq : q.meas ≪ volume) (hL : Integrable (logDensity q.meas) q.meas) :
    (klDiv q.meas p.meas).toReal = negEntropy q.meas + (∫ x, U x ∂q.meas + Real.log (∫ y, Real.exp (-U y))) := by
  have hi := integrable_potential hU q
  have hi' : Integrable (fun x => U x + Real.log (∫ y, Real.exp (-U y))) q.meas := hi.add (integrable_const _)
  rw [toReal_klDiv_of_measure_eq (hq.trans (volume_ac hU hp).1) (by simp), integral_congr_ae (llr_target hU hp hq), integral_add hL hi',
    negEntropy_eq hq, integral_add hi (integrable_const _)]
  simp

/-- the entropy along a flow, without centring -/
theorem entropy_identity_general (hm : 0 < m) (hU : IsClass m L U) (hp : HasPotential p U) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    (h0 : klDiv (q 0).meas p.meas ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) : klDiv (q t).meas p.meas ≠ ⊤ ∧
      (klDiv (q t).meas p.meas).toReal - (klDiv (q 0).meas p.meas).toReal =
        -(∫ τ in (0 : ℝ)..t, (∫ x, divergence (velocity ε (q τ) p) x ∂(q τ).meas)) + (∫ x, U x ∂(q t).meas - ∫ x, U x ∂(q 0).meas) := by
  have hp' : HasGaussianMoment p.meas := IsStronglyLogConcave.hasGaussianMoment hm ⟨U, hU.contDiff_two, hU.2.1, hp⟩
  obtain ⟨a0, aL⟩ := (klDiv_target_ne_top_iff hU hp).1 h0
  obtain ⟨Φ, hΦ0, hΦ, -⟩ := (characteristic_flow.{0} continuous_const hp' hq).2
  obtain ⟨-, b1, -, b2⟩ := hq.entropy continuous_const hp' a0 aL hΦ0 hΦ ht
  have bt := hq.absolutelyContinuous continuous_const hp' a0 ht
  refine ⟨(klDiv_target_ne_top_iff hU hp).2 ⟨bt, b1⟩, ?_⟩
  rw [toReal_klDiv_target hU hp bt b1, toReal_klDiv_target hU hp a0 aL]
  linarith

/-! ### the negative part of the divergence -/

theorem integral_inner_comp_optimalPlan (ε : Coeff) (q p : PTwo V) {F : V → V} (hF : MemLp F 2 q.meas) :
    ∫ z, ⟪F z.1, z.2⟫ ∂optimalPlan ε q p = ∫ x, ⟪F x, condMean ε q p x⟫ ∂q.meas := by
  have hc := isCoupling_optimalPlan ε q p
  have h1 (x y : V) : ⟪x, y⟫ = ∑ i, ⟪x, stdOrthonormalBasis ℝ V i⟫ * ⟪y, stdOrthonormalBasis ℝ V i⟫ := by
    rw [← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm y]
  have j1 (i) : Integrable (fun z : V × V => ⟪F z.1, stdOrthonormalBasis ℝ V i⟫ * ⟪z.2, stdOrthonormalBasis ℝ V i⟫) (optimalPlan ε q p) :=
    ((hF.inner_const _).comp_measurePreserving hc.measurePreserving_fst).integrable_mul (memLp_plan_snd hc _)
  have j2 (i) : Integrable (fun x : V => ⟪F x, stdOrthonormalBasis ℝ V i⟫ * ⟪condMean ε q p x, stdOrthonormalBasis ℝ V i⟫) q.meas :=
    (hF.inner_const _).integrable_mul (memLp_inner_condMean ε q p _)
  calc _ = ∫ z, ∑ i, ⟪F z.1, stdOrthonormalBasis ℝ V i⟫ * ⟪z.2, stdOrthonormalBasis ℝ V i⟫ ∂optimalPlan ε q p := integral_congr_ae (ae_of_all _ fun z => h1 _ _)
    _ = ∫ x, ∑ i, ⟪F x, stdOrthonormalBasis ℝ V i⟫ * ⟪condMean ε q p x, stdOrthonormalBasis ℝ V i⟫ ∂q.meas := by
        rw [integral_finsetSum _ fun i _ => j1 i, integral_finsetSum _ fun i _ => j2 i]
        exact Finset.sum_congr rfl fun i _ => integral_mul_snd_optimalPlan ε q p (hF.inner_const _) _
    _ = _ := integral_congr_ae (ae_of_all _ fun x => (h1 _ _).symm)

/-- the square of the distance of the second variable to a function of the first -/
theorem integral_sub_sq_optimalPlan (ε : Coeff) (q p : PTwo V) {F : V → V} (hF : MemLp F 2 q.meas) :
    ∫ z, ‖z.2 - F z.1‖ ^ 2 ∂optimalPlan ε q p = ∫ y, ‖y‖ ^ 2 ∂p.meas - 2 * ∫ x, ⟪F x, condMean ε q p x⟫ ∂q.meas + ∫ x, ‖F x‖ ^ 2 ∂q.meas := by
  have hc := isCoupling_optimalPlan ε q p
  have m1 : MemLp (fun z : V × V => F z.1) 2 (optimalPlan ε q p) := hF.comp_measurePreserving hc.measurePreserving_fst
  have m2 : MemLp (fun z : V × V => z.2) 2 (optimalPlan ε q p) := p.memLp_id.comp_measurePreserving hc.measurePreserving_snd
  have i1 := m1.integrable_norm_pow two_ne_zero
  have i2 := m2.integrable_norm_pow two_ne_zero
  have i3 : Integrable (fun z : V × V => 2 * ⟪F z.1, z.2⟫) (optimalPlan ε q p) :=
    ((m1.norm.integrable_mul m2.norm).mono' (m1.aestronglyMeasurable.inner m2.aestronglyMeasurable) (ae_of_all _ fun z => norm_inner_le_norm _ _)).const_mul 2
  have e1 : ∫ z : V × V, ‖F z.1‖ ^ 2 ∂optimalPlan ε q p = ∫ x, ‖F x‖ ^ 2 ∂q.meas := by
    rw [← hc.measurePreserving_fst.map_eq, integral_map measurable_fst.aemeasurable (by rw [hc.measurePreserving_fst.map_eq]; exact hF.aestronglyMeasurable.norm.pow 2)]
  have e2 : ∫ z : V × V, ‖z.2‖ ^ 2 ∂optimalPlan ε q p = ∫ y, ‖y‖ ^ 2 ∂p.meas := by
    rw [← hc.measurePreserving_snd.map_eq, integral_map measurable_snd.aemeasurable (by fun_prop)]
  have e3 (z : V × V) : ‖z.2 - F z.1‖ ^ 2 = ‖z.2‖ ^ 2 - 2 * ⟪F z.1, z.2⟫ + ‖F z.1‖ ^ 2 := by rw [norm_sub_sq_real, real_inner_comm]
  have i4 : Integrable (fun z : V × V => ‖z.2‖ ^ 2 - 2 * ⟪F z.1, z.2⟫) (optimalPlan ε q p) := i2.sub i3
  simp only [e3]
  rw [integral_add i4 i1, integral_sub i2 i3, integral_const_mul, e1, e2, integral_inner_comp_optimalPlan ε q p hF]

theorem negative_divergence_general (hp : HasGaussianMoment p.meas) :
    ε.1 * ∫ x, max (-divergence (velocity ε q p) x) 0 ∂q.meas ≤ ∫ z, ‖z.2 - condMean ε q q z.1‖ ^ 2 ∂(optimalPlan ε q q) ∧
      ∫ z, ‖z.2 - condMean ε q q z.1‖ ^ 2 ∂(optimalPlan ε q q) ≤ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂(optimalPlan ε q q) ∧
      ∫ z, ‖z.2 - z.1‖ ^ 2 ∂(optimalPlan ε q q) ≤ Module.finrank ℝ V * ε.1 := by
  have hc := memLp_condMean ε q q
  have e1 := integral_sub_sq_optimalPlan ε q q hc
  have e2 := integral_sub_sq_optimalPlan ε q q (F := fun x => x) q.memLp_id
  simp only [real_inner_self_eq_norm_sq] at e1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
    obtain ⟨f', h'⟩ := exists_isDualPair_self ε q
    obtain ⟨i1, e3⟩ := integral_divergence_condMean (q := q) (ν := q) ε (Or.inr rfl)
    have h1 : ∫ x, max (-divergence (velocity ε q p) x) 0 ∂q.meas ≤ ∫ x, divergence (condMean ε q q) x ∂q.meas := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _) i1 (ae_of_all _ fun x => ?_)
      beta_reduce
      rw [divergence_velocity ε q hp]
      refine max_le ?_ (h'.divergence_condMean_nonneg (Or.inr rfl) x)
      linarith [h.divergence_condMean_nonneg (Or.inl hp) x]
    have h2 := mul_le_mul_of_nonneg_left h1 ε.2.le
    rw [e3] at h2
    linarith
  · have i1 : Integrable (fun x : V => ‖condMean ε q q x‖ ^ 2) q.meas := hc.integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun x : V => ‖x‖ ^ 2) q.meas := q.memLp_id.integrable_norm_pow two_ne_zero
    have i3 : Integrable (fun x : V => 2 * ⟪x, condMean ε q q x⟫) q.meas :=
      ((q.memLp_id.norm.integrable_mul hc.norm).mono' (aestronglyMeasurable_id.inner hc.aestronglyMeasurable) (ae_of_all _ fun z => norm_inner_le_norm _ _)).const_mul 2
    have h1 : 0 ≤ ∫ x, ‖x - condMean ε q q x‖ ^ 2 ∂q.meas := integral_nonneg fun _ => sq_nonneg _
    simp only [norm_sub_sq_real] at h1
    have i4 : Integrable (fun x : V => ‖x‖ ^ 2 - 2 * ⟪x, condMean ε q q x⟫) q.meas := i2.sub i3
    rw [integral_add i4 i1, integral_sub i2 i3, integral_const_mul] at h1
    rw [e1, e2]; linarith
  · simpa only [norm_sub_rev] using integral_norm_sub_sq_self_le ε q

/-- **l. 7984–8000**: linear growth from above -/
theorem entropy_upper_general (hm : 0 < m) (hU : IsClass m L U) (hp : HasPotential p U) {q : ℝ → PTwo V} (hq : IsFlow (fun _ => ε) p q)
    {δ K : ℝ} (hδ : 0 < δ) (h0 : ∃ ρ : V → ℝ, Measurable ρ ∧ (∀ x, δ ≤ ρ x ∧ ρ x ≤ K) ∧ (q 0).meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) :
    ∃ C : ℝ, ∀ t ≥ 0, klDiv (q t).meas p.meas ≠ ⊤ ∧ (klDiv (q t).meas p.meas).toReal ≤ Module.finrank ℝ V * t + C := by
  have hp' : HasGaussianMoment p.meas := IsStronglyLogConcave.hasGaussianMoment hm ⟨U, hU.contDiff_two, hU.2.1, hp⟩
  obtain ⟨ρ, hρ, hρb, hd⟩ := h0
  have hfin : klDiv (q 0).meas p.meas ≠ ⊤ := by
    have hac : (q 0).meas ≪ p.meas := by rw [hd]; exact withDensity_absolutelyContinuous _ _
    refine klDiv_ne_top_iff.2 ⟨hac, ?_⟩
    have h1 : (q 0).meas.rnDeriv p.meas =ᵐ[(q 0).meas] fun x => ENNReal.ofReal (ρ x) := by
      refine hac ?_
      rw [hd]; exact Measure.rnDeriv_withDensity _ hρ.ennreal_ofReal
    refine Integrable.of_bound (measurable_llr _ _).aestronglyMeasurable (max |Real.log δ| |Real.log K|) (h1.mono fun x hx => ?_)
    have h2 := hρb x
    rw [llr, hx, ENNReal.toReal_ofReal (hδ.le.trans h2.1), Real.norm_eq_abs]
    exact abs_le_max_abs_abs (Real.log_le_log hδ h2.1) (Real.log_le_log (hδ.trans_le h2.1) h2.2)
  obtain ⟨A, hA0, hA⟩ := exists_abs_le hU
  obtain ⟨B, hB⟩ : ∃ B, ∀ t ≥ 0, ∫ x, ‖x‖ ^ 2 ∂(q t).meas ≤ B := by
    obtain ⟨B, hB⟩ := (hq.isCompact_closure hp').bddAbove_image continuous_integral_norm_sq.continuousOn
    exact ⟨B, fun t ht => hB (mem_image_of_mem _ (subset_closure (mem_image_of_mem q ht)))⟩
  have hUB : ∀ t ≥ 0, |∫ x, U x ∂(q t).meas| ≤ A * (1 + B) := fun t ht => by
    have i1 : Integrable (fun x : V => ‖x‖ ^ 2) (q t).meas := (q t).memLp_id.integrable_norm_pow two_ne_zero
    have h1 := norm_integral_le_of_norm_le (f := U) ((show Integrable (fun x : V => 1 + ‖x‖ ^ 2) (q t).meas from (integrable_const (1 : ℝ)).add i1).const_mul A) (ae_of_all (q t).meas hA)
    rw [integral_const_mul, integral_add (integrable_const _) i1] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hB t ht]) hA0)
  refine ⟨(klDiv (q 0).meas p.meas).toReal + 2 * (A * (1 + B)), fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := entropy_identity_general hm hU hp hq hfin ht
  refine ⟨h1, ?_⟩
  have h3 : -(∫ τ in (0 : ℝ)..t, (∫ x, divergence (velocity ε (q τ) p) x ∂(q τ).meas)) ≤ Module.finrank ℝ V * t := by
    have i0 : IntervalIntegrable (fun τ => ∫ x, divergence (velocity ε (q τ) p) x ∂(q τ).meas) volume 0 t :=
      (((continuous_integral_divergence ε hp').comp_continuousOn hq.continuousOn).mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [← intervalIntegral.integral_neg]
    calc _ ≤ ∫ _τ in (0 : ℝ)..t, (Module.finrank ℝ V : ℝ) := intervalIntegral.integral_mono_on ht i0.neg (by simp) fun τ _ => by
          obtain ⟨c1, c2, c3⟩ := negative_divergence_general (ε := ε) (q := q τ) hp'
          have c4 : ε.1 * ∫ x, max (-divergence (velocity ε (q τ) p) x) 0 ∂(q τ).meas ≤ ε.1 * Module.finrank ℝ V := by linarith
          have c5 := le_of_mul_le_mul_left c4 ε.2
          have i5 := (integral_divergence_velocity ε (q τ) hp').1
          rw [Pi.neg_apply, ← integral_neg]
          exact (integral_mono i5.neg (i5.neg.sup (integrable_const 0)) fun x => le_max_left _ _).trans c5
      _ = _ := by simp [mul_comm]
  have h4 := abs_le.1 (hUB t ht)
  have h5 := abs_le.1 (hUB 0 le_rfl)
  linarith

end general

variable {d : ℕ} {ε : Coeff} {m L : ℝ}

/-- **l. 7976–7981** -/
theorem gaussian_ratio_bound {U : E d → ℝ} (hU : IsClass m L U) {σ : ℝ} (hσ : 0 < σ) (z x : E d) :
    U x - ‖x - z‖ ^ 2 / (2 * σ ^ 2) ≤ U 0 + ⟪gradient U 0 + (σ ^ 2)⁻¹ • z, x⟫ - ((σ ^ 2)⁻¹ - L) * ‖x‖ ^ 2 / 2 := ratio_bound hU hσ z x

/-- **l. 7987–7993**: the negative part of the divergence -/
theorem negative_divergence {p q : PTwo (E d)} (hp : HasGaussianMoment p.meas) :
    ε.1 * ∫ x, max (-divergence (velocity ε q p) x) 0 ∂q.meas ≤ ∫ z, ‖z.2 - condMean ε q q z.1‖ ^ 2 ∂(optimalPlan ε q q) ∧
      ∫ z, ‖z.2 - condMean ε q q z.1‖ ^ 2 ∂(optimalPlan ε q q) ≤ ∫ z, ‖z.2 - z.1‖ ^ 2 ∂(optimalPlan ε q q) ∧
      ∫ z, ‖z.2 - z.1‖ ^ 2 ∂(optimalPlan ε q q) ≤ d * ε.1 := by
  simpa using negative_divergence_general (ε := ε) (q := q) hp

/-- **l. 7995–7998**: the entropy along the flow, without centring -/
theorem entropy_identity {p : PTwo (E d)} {U : E d → ℝ} (hm : 0 < m) (hU : IsClass m L U) (hp : HasPotential p U) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) p q)
    (h0 : InformationTheory.klDiv (q 0).meas p.meas ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) : InformationTheory.klDiv (q t).meas p.meas ≠ ⊤ ∧
      (InformationTheory.klDiv (q t).meas p.meas).toReal - (InformationTheory.klDiv (q 0).meas p.meas).toReal =
        -(∫ τ in (0 : ℝ)..t, (∫ x, divergence (velocity ε (q τ) p) x ∂(q τ).meas)) + (∫ x, U x ∂(q t).meas - ∫ x, U x ∂(q 0).meas) :=
  entropy_identity_general hm hU hp hq h0 ht

/-- **l. 7984–8000**: linear growth from above, for a flow whose initial density is comparable to the target -/
theorem entropy_upper {p : PTwo (E d)} {U : E d → ℝ} (hm : 0 < m) (hU : IsClass m L U) (hp : HasPotential p U) {q : ℝ → PTwo (E d)} (hq : IsFlow (fun _ => ε) p q)
    {δ K : ℝ} (hδ : 0 < δ) (h0 : ∃ ρ : E d → ℝ, Measurable ρ ∧ (∀ x, δ ≤ ρ x ∧ ρ x ≤ K) ∧ (q 0).meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) :
    ∃ C : ℝ, ∀ t ≥ 0, InformationTheory.klDiv (q t).meas p.meas ≠ ⊤ ∧ (InformationTheory.klDiv (q t).meas p.meas).toReal ≤ d * t + C := by
  simpa using entropy_upper_general hm hU hp hq hδ h0

end SGF.OneTarget

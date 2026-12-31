module
public import SinkhornGradientFlow.Flow.EnergyRows
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Flow.RowMixtures
import SinkhornGradientFlow.Flow.StationaryEnergy
import SinkhornGradientFlow.Flow.SharpUpper
import SinkhornGradientFlow.Flow.SmoothBound
import SinkhornGradientFlow.Flow.LimitEnergy
import SinkhornGradientFlow.Nested.Factor

/-! # Supporting claims of Section 8.1 in the form of the text

(sh:factors), (sh:first), (sh:mid), the splitting before (sh:energy), and the bound at every limit of the flow. -/

@[expose] public section
open MeasureTheory ProbabilityTheory InformationTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal Gradient InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EnergyText
variable {d : ℕ}

/-- `g_h`, the density of `N(0, h I)` -/
def gd (h : ℝ) (z : E d) : ℝ := (2 * Real.pi * h) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * h))
/-- the density of `H_h μ` -/
def heatOf (h : ℝ) (μ : Measure (E d)) (z : E d) : ℝ := ∫ x, gd h (z - x) ∂μ
/-- `a_q = (2πε)^{d/4} σ_q`, (sh:factors) -/
def aOf (ε : Coeff) (q : PTwo (E d)) (f : E d → ℝ) : Measure (E d) := ENNReal.ofReal ((2 * Real.pi * ε.1) ^ ((d : ℝ) / 4)) • selfFactor ε q f
/-- `D_q`, l. 9564: the mean relative entropy of the rows of the cross plan to `N(x, ε I)` -/
def crossEntropy (ε : Coeff) (q p : PTwo (E d)) : ℝ≥0∞ := ∫⁻ x, klDiv ((optimalPlan ε q p).condKernel x) (multivariateGaussian x (ε.1 • 1)) ∂q.meas
/-- the joint law of `X` and the midpoint `Z` -/
def midPair (ε : Coeff) (q : PTwo (E d)) : Measure (E d × E d) := (midSpace ε q).map fun w => (w.1.1, smoothMidpoint ε w)
instance (ε : Coeff) (q : PTwo (E d)) : IsFiniteMeasure (midPair ε q) := by unfold midPair; infer_instance

theorem gd_eq (h : ℝ) (z : E d) : gd h z = heatDensity d h z := by rw [gd, heatDensity, neg_div]

theorem crossEntropy_eq (ε : Coeff) (q p : PTwo (E d)) : crossEntropy ε q p = crossEnt ε q p := rfl

/-- **l. 9561–9565 and 9592–9603, (sh:first)**: with the mean relative entropy `D_q` in the middle -/
theorem first_bound {ε : Coeff} {q p : PTwo (E d)} {U : E d → ℝ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U)
    (h2 : HessianLE L U) (hp : HasPotential p U) :
    crossEntropy ε q p ≠ ⊤ ∧ dist p (PTwo.heat ε.1 q) ^ 2 ≤ 2 * ε.1 * (crossEntropy ε q p).toReal ∧
      2 * ε.1 * (crossEntropy ε q p).toReal ≤ ε.1 ^ 2 * ∫ y, ‖crossDrift ε q p y + ∇ U y‖ ^ 2 ∂p.meas ∧
      (q ∈ stationaryAbove ε p → (crossEntropy ε q p).toReal ≤ ε.1 * fisherInfo U p / 2) := by
  have hε := ε.2
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  obtain ⟨c1, -, c3⟩ := entropicCost_cross_eq hm hmL hU h1 h2 hp ε q
  obtain ⟨_, K, _, k1, k2, k3⟩ := cross_transport hm hmL hU h1 h2 hp h
  have hK : (crossEntropy ε q p).toReal = K := by
    rw [crossEntropy_eq, k1, payoff, show (crossEnt ε q p).toReal = entropicCost ε q p / ε.1 + ∫ y, potLog U y ∂p.meas + d / 2 * Real.log (2 * Real.pi * ε.1) by
      linarith]
    ring
  rw [hK]
  refine ⟨c1, k2, k3, fun hq => ?_⟩
  obtain ⟨f', hf⟩ := exists_isDualPair_self ε q
  have k4 := mul_le_mul_of_nonneg_left (IsStationary.fisher_mid_le hm hmL hU h1 h2 hp hq hf).2 (sq_nonneg ε.1)
  have : ε.1 * (2 * K) ≤ ε.1 * (ε.1 * fisherInfo U p) := by linarith
  linarith [le_of_mul_le_mul_left this hε]

/-- **l. 9567–9572 and 9675–9683**: the divergence through `D_q` and the entropies, before (sh:energy) -/
theorem energy_split {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U)
    (h2 : HessianLE L U) (hp : HasPotential p U) (hf : IsDualPair ε q q f f) (hg : IsDualPair ε p p g g) :
    sinkhornDiv ε q p / ε.1 = (crossEntropy ε q p).toReal + ∫ x, logA ε f x ∂q.meas + ∫ y, logA ε g y ∂p.meas - ∫ y, potLog U y ∂p.meas ∧
      sinkhornDiv ε q p / ε.1 ≤ (crossEntropy ε q p).toReal +
        (∫ z, midLog ε q f z ∂(midLaw ε q).meas + ∫ z, midLog ε p g z ∂(midLaw ε p).meas) / 2 - ∫ y, potLog U y ∂p.meas := by
  have c3 := (entropicCost_cross_eq hm hmL hU h1 h2 hp ε q).2.2
  have a1 := hf.entropicCost_self_eq.2
  have a2 := hg.entropicCost_self_eq.2
  have e : sinkhornDiv ε q p / ε.1 = entropicCost ε q p / ε.1 - entropicCost ε q q / (2 * ε.1) - entropicCost ε p p / (2 * ε.1) := by
    have := ε.2.ne'
    rw [sinkhornDiv]; field_simp
  have key : sinkhornDiv ε q p / ε.1 = (crossEntropy ε q p).toReal + ∫ x, logA ε f x ∂q.meas + ∫ y, logA ε g y ∂p.meas - ∫ y, potLog U y ∂p.meas := by
    rw [e, a1, a2, c3, crossEntropy_eq]; ring
  refine ⟨key, ?_⟩
  rw [key]
  linarith [hf.mid_transport.2.2, hg.mid_transport.2.2]

/-- **l. 9605–9616, (sh:mid)**: the mean relative entropy of the laws of `Z` given `X = x` -/
theorem mid_bound {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ} (h : IsDualPair ε q q f f) :
    let D : ℝ≥0∞ := ∫⁻ x, klDiv ((midPair ε q).condKernel x) (multivariateGaussian x ((ε.1 / 2) • 1)) ∂q.meas
    (∀ᵐ x ∂q.meas, (midPair ε q).condKernel x = (multivariateGaussian x ((ε.1 / 2) • 1)).withDensity
        fun z => ENNReal.ofReal (√(Real.exp (midLog ε q f z)) / Real.exp (logA ε f x))) ∧
      D ≠ ⊤ ∧ D.toReal = (∫ z, midLog ε q f z ∂(midLaw ε q).meas) / 2 - ∫ x, logA ε f x ∂q.meas ∧
      dist (midLaw ε q) (PTwo.heat (ε.1 / 2) q) ^ 2 ≤ ε.1 * D.toReal ∧ ε.1 * D.toReal ≤ ε.1 ^ 2 / 16 * ∫ z, ‖∇ (midLog ε q f) z‖ ^ 2 ∂(midLaw ε q).meas := by
  have hε := ε.2
  have mf := h.measurable_left
  have ml : Measurable (midLog ε q f) := h.contDiff_midLog.continuous.measurable
  have mZ := measurable_smoothMidpoint (V := E d) ε
  have mA : Measurable (logA ε f) := by unfold logA; fun_prop
  have hP : IsProbabilityMeasure (midPair ε q) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h1 : (midPair ε q).fst = q.meas := fst_map_fst_mid ε q
  have h2 : (midLaw ε q).meas = (midPair ε q).snd := snd_map_fst_mid ε q
  have hd : midPair ε q = (q.meas ⊗ₘ heatRow d (ε.1 / 2)).withDensity fun z => ENNReal.ofReal (Real.exp ((2⁻¹ : ℝ) * midLog ε q f z.2 - logA ε f z.1)) := h.map_fst_mid
  have cφ : ContDiff ℝ 1 fun z => (2⁻¹ : ℝ) * midLog ε q f z := contDiff_const.mul (h.contDiff_midLog.of_le (by simp))
  have hi : Integrable (fun y => ‖∇ (fun z => (2⁻¹ : ℝ) * midLog ε q f z) y‖ ^ 2) (midLaw ε q).meas := by
    simp only [h.gradient_half_midLog]; exact h.fisher_mid.1.const_mul _
  have k1 := (heat_transport h1 h2 (half_pos hε) cφ mA hd hi).1
  obtain ⟨j1, j2, j3, j4⟩ := heat_transport_entropy h1 h2 (half_pos hε) cφ mA hd hi h.integrable_logA
  have k2 := klDiv_compProd_eq_lintegral (η := heatRow d (ε.1 / 2)) h1
  have k3 := toReal_klDiv_of_density (P := midLaw ε q) (R := q.meas ⊗ₘ heatRow d (ε.1 / 2)) ⟨h1, h2.symm⟩ (by fun_prop) mA j1 h.integrable_logA hd k1
  rw [k2] at k1 k3
  simp only [h.gradient_half_midLog] at j4
  simp only [integral_const_mul] at j3 j4 k3
  intro D
  have hD : D.toReal = (∫ z, midLog ε q f z ∂(midLaw ε q).meas) / 2 - ∫ x, logA ε f x ∂q.meas := k3.trans (by ring)
  refine ⟨?_, k1, hD, ?_, ?_⟩
  · have k4 := ae_condKernel_eq_withDensity h1 (f := fun x z => ENNReal.ofReal (Real.exp ((2⁻¹ : ℝ) * midLog ε q f z - logA ε f x)))
      (by unfold Function.uncurry; fun_prop) hd
    filter_upwards [k4] with x hx
    rw [hx]
    refine congrArg _ (funext fun z => ?_)
    rw [Real.exp_sub, ← Real.exp_half, div_eq_inv_mul (midLog ε q f z)]
  · rw [hD]; exact j3.trans_eq (by ring)
  · rw [hD]; exact (le_of_eq (by ring)).trans (j4.trans_eq (by ring))

/-- **l. 9505–9522, (sh:factors)**: the factor in the normalization of the Gaussian density, and the joint law of `(X, Z, X')` -/
theorem self_factors {ε : Coeff} {q : PTwo (E d)} {f : E d → ℝ} (h : IsDualPair ε q q f f) (hq : HasGaussianMoment q.meas) :
    IsFiniteMeasure (aOf ε q f) ∧ (∀ᵐ x ∂q.meas, heatOf ε.1 (aOf ε q f) x = Real.exp (logA ε f x)) ∧
      q.meas = (aOf ε q f).withDensity (fun x => ENNReal.ofReal (heatOf ε.1 (aOf ε q f) x)) ∧
      optimalPlan ε q q = ((aOf ε q f).prod (aOf ε q f)).withDensity (fun z => ENNReal.ofReal (gd ε.1 (z.1 - z.2))) ∧
      (midSpace ε q).map (fun w => (w.1.1, smoothMidpoint ε w, w.1.2)) =
        ((aOf ε q f).prod (volume.prod (aOf ε q f))).withDensity fun w => ENNReal.ofReal (gd (ε.1 / 2) (w.1 - w.2.1) * gd (ε.1 / 2) (w.2.2 - w.2.1)) := by
  have hε := ε.2
  have := h.isFiniteMeasure_selfFactor hq
  have ha : aOf ε q f = heatFactor ε q f := rfl
  have fa : IsFiniteMeasure (aOf ε q f) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have mg (h : ℝ) : Measurable (gd (d := d) h) := by unfold gd; fun_prop
  have g0 {h : ℝ} (hh : 0 < h) (z : E d) : 0 ≤ gd h z := by unfold gd; positivity
  have gi (x : E d) : Integrable (fun y => gd ε.1 (x - y)) (aOf ε q f) := by
    refine Integrable.of_bound ((mg _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable ((2 * Real.pi * ε.1) ^ (-(d : ℝ) / 2)) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (g0 hε _), gd]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ ‖x - y‖ ^ 2 / (2 * ε.1) := by positivity
    rw [neg_div]; linarith
  have e1 (x : E d) : ENNReal.ofReal (heatOf ε.1 (aOf ε q f) x) = heatConv ε.1 (heatFactor ε q f) x := by
    rw [heatOf, ofReal_integral_eq_lintegral_ofReal (gi x) (ae_of_all _ fun y => g0 hε _)]
    simp only [gd_eq, heatConv, ha]
  refine ⟨fa, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h.heatConv_heatFactor] with x hx
    rw [← e1] at hx
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y => g0 hε _) (Real.exp_pos _).le).1 hx
  · simp only [e1]; exact h.eq_withDensity_heatFactor
  · simp only [gd_eq]; exact h.optimalPlan_self_eq
  · have mZ := measurable_smoothMidpoint (V := E d) ε
    have m2 := mg (ε.1 / 2)
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    set A : ℝ := (2 * Real.pi * ε.1) ^ ((d : ℝ) / 4) with hA
    have hA0 : 0 ≤ A := by positivity
    have hsm : aOf ε q f = ENNReal.ofReal A • selfFactor ε q f := rfl
    have mH : Measurable fun w : E d × E d × E d => ENNReal.ofReal (gd (ε.1 / 2) (w.1 - w.2.1) * gd (ε.1 / 2) (w.2.2 - w.2.1)) * F w := by fun_prop
    have hc (z x x' : E d) : midConst (E d) ε * (midWeight ε z x * midWeight ε z x') =
        ENNReal.ofReal A * (ENNReal.ofReal A * ENNReal.ofReal (gd (ε.1 / 2) (x - z) * gd (ε.1 / 2) (x' - z))) := by
      rw [midConst, midWeight, midWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA0,
        ← ENNReal.ofReal_mul hA0, gd, gd, show 2 * (ε.1 / 2) = ε.1 by ring, show 2 * Real.pi * (ε.1 / 2) = Real.pi * ε.1 by ring]
      congr 1
      have e2 : (2 / (Real.pi * ε.1)) ^ ((Module.finrank ℝ (E d) : ℝ) / 2) = A * (A * ((Real.pi * ε.1) ^ (-(d : ℝ) / 2) * (Real.pi * ε.1) ^ (-(d : ℝ) / 2))) := by
        rw [hA, finrank_euclideanSpace_fin, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.log_div (by norm_num) (by positivity), show 2 * Real.pi * ε.1 = 2 * (Real.pi * ε.1) by ring,
          Real.log_mul (x := 2) (by norm_num) (by positivity)]
        congr 1; ring
      rw [e2]; ring
    rw [lintegral_map hF (by fun_prop), h.lintegral_midSpace (F := fun p => F (p.2.1, p.1, p.2.2)) (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF]
    simp only [Pi.mul_def]
    rw [lintegral_prod _ mH.aemeasurable]
    have mI (x : E d) : Measurable fun w : E d × E d => ENNReal.ofReal (gd (ε.1 / 2) (x - w.1) * gd (ε.1 / 2) (w.2 - w.1)) * F (x, w) := by fun_prop
    have e3 (x : E d) := lintegral_prod (μ := (volume : Measure (E d))) (ν := aOf ε q f) _ (mI x).aemeasurable
    simp only [e3]
    have mJ : Measurable fun w : (E d × E d) × E d => ENNReal.ofReal (gd (ε.1 / 2) (w.1.1 - w.1.2) * gd (ε.1 / 2) (w.2 - w.1.2)) * F (w.1.1, w.1.2, w.2) := by fun_prop
    have mK : Measurable fun w : E d × E d => ∫⁻ x', ENNReal.ofReal (gd (ε.1 / 2) (w.1 - w.2) * gd (ε.1 / 2) (x' - w.2)) * F (w.1, w.2, x') ∂aOf ε q f :=
      mJ.lintegral_prod_right'
    conv_rhs => rw [lintegral_lintegral_swap mK.aemeasurable]
    refine lintegral_congr fun z => ?_
    simp only [hc, hsm, lintegral_smul_measure, smul_eq_mul]
    have mx (x : E d) : Measurable fun x' : E d => ENNReal.ofReal (gd (ε.1 / 2) (x - z) * gd (ε.1 / 2) (x' - z)) * F (x, z, x') := by fun_prop
    have mL : Measurable fun x : E d => ∫⁻ x', ENNReal.ofReal (gd (ε.1 / 2) (x - z) * gd (ε.1 / 2) (x' - z)) * F (x, z, x') ∂selfFactor ε q f :=
      Measurable.lintegral_prod_right' (f := fun w : E d × E d => ENNReal.ofReal (gd (ε.1 / 2) (w.1 - z) * gd (ε.1 / 2) (w.2 - z)) * F (w.1, z, w.2)) (by fun_prop)
    simp only [mul_assoc]
    rw [← lintegral_const_mul _ (mL.const_mul _)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul _ ((mx x).const_mul _), lintegral_const_mul _ (mx x)]

end SGF.EnergyText

namespace SGF.SmoothText

/-- **l. 9688–9691 and 9962–9973**: (sh:smooth) and the logarithmic improvement at every limit of the flow -/
theorem every_limit (d : ℕ) [NeZero d] {κ : ℝ} (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 < C ∧ ∀ (m L : ℝ) (ε : Coeff), 0 < m → m ≤ L → L / m = κ → m * ε.1 ≤ 1 →
    ∀ (U : E d → ℝ) (p : PTwo (E d)), ContDiff ℝ 2 U → HessianGE m U → HessianLE L U → HasPotential p U → ∀ q, IsFlow (fun _ => ε) p q → (q 0).meas ≪ volume →
      ∀ (τ : ℕ → ℝ) (s : PTwo (E d)), Tendsto τ atTop atTop → Tendsto (fun j => q (τ j)) atTop (𝓝 s) →
        dist (PTwo.heat ε.1 s) (PTwo.heat ε.1 p) ≤ C * ε.1 * √(fisherInfo U p) ∧ dist s p ≤ C * sharpRate m ε.1 := by
  obtain ⟨C, hC, h⟩ := dist_le_sharpRate_of_heat d (A := smoothConst κ * √(d * κ)) (mul_nonneg (smoothConst_nonneg hκ) (Real.sqrt_nonneg _))
  refine ⟨max C (smoothConst κ), lt_max_of_lt_left hC, fun m L ε hm hmL hL hme U p hU h1 h2 hp q hq hac τ s hτ hs => ?_⟩
  have h3 := dist_heat_heat_le_of_energy hm hmL hU h1 h2 hp hme s (hq.sinkhornDiv_limit_le hm hmL hU h1 h2 hp hac hτ hs)
  rw [hL] at h3
  have h0 : 0 ≤ ε.1 * √(fisherInfo U p) := mul_nonneg ε.2.le (Real.sqrt_nonneg _)
  refine ⟨h3.trans ((mul_le_mul_of_nonneg_right (le_max_right C _) h0).trans_eq (mul_assoc _ _ _).symm),
    (h m ε s p hm hme (h3.trans ?_)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))⟩
  have h4 : √(fisherInfo U p) ≤ √(d * κ) * √m := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((fisherInfo_le hm hmL hU h1 h2 hp).trans (le_of_eq ?_))
    rw [← hL]; field_simp
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 ε.2.le) (smoothConst_nonneg hκ)).trans (le_of_eq (by ring))

end SGF.SmoothText

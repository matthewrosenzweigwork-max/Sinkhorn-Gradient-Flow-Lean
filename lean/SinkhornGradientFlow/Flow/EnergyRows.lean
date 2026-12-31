module
public import SinkhornGradientFlow.Flow.CrossTransport
public import SinkhornGradientFlow.Flow.MidTransport
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import SinkhornGradientFlow.Flow.GibbsVariance
import SinkhornGradientFlow.Plans.OptimalPlanSpec
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-! # Identities of Subsection 8.1: `I(p) = ∫ ΔU dp` (l. 9483–9492), the factors (sh:factors) and the density of the midpoint (l. 9507–9531),
the cost identities (sh:costs) (l. 9657–9676) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff Gradient Laplacian
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {q p : PTwo (E d)} {U f g : E d → ℝ} {m L : ℝ}

/-- `I(p) = ∫ |∇ log p|² dp = ∫ ΔU dp` -/
theorem fisherInfo_eq_integral_laplacian (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) : Integrable (Δ U) p.meas ∧ fisherInfo U p = ∫ y, Δ U y ∂p.meas := by
  have mU : MemLp (∇ U) 2 p.meas := memLp_gradient_potential hm hmL hU h1 h2 p
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have e0 : Δ U = fun y => ∑ i, iteratedFDeriv ℝ 2 U y ![b i, b i] := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis U b
  have h3 (i : Fin d) := integral_fderiv_sq hm hmL hU h1 h2 hp (b i)
  have e1 (i : Fin d) (y : E d) : ∇ U y i = fderiv ℝ U y (b i) := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := fderiv ℝ U y) (x := b i), real_inner_comm]
    simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, gradient, map_one, one_mul]
  rw [e0]
  refine ⟨integrable_finsetSum _ fun i _ => (h3 i).1, ?_⟩
  rw [fisherInfo, integral_norm_sq_coord mU, integral_finsetSum _ fun i _ => (h3 i).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e1]
  exact (h3 i).2.1

/-- the density `g_h` of `N(0, h I)` -/
def heatDensity (d : ℕ) (h : ℝ) (z : E d) : ℝ := (2 * Real.pi * h) ^ (-(d / 2 : ℝ)) * Real.exp (-‖z‖ ^ 2 / (2 * h))

/-- `H_h a = g_h * a` -/
def heatConv (h : ℝ) (a : Measure (E d)) (z : E d) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (heatDensity d h (z - x)) ∂a

/-- `a_q = (2πε)^{d/4} σ_q` -/
def heatFactor (ε : Coeff) (q : PTwo (E d)) (f : E d → ℝ) : Measure (E d) := ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (d / 4 : ℝ)) • selfFactor ε q f

instance : SFinite (heatFactor ε q f) := inferInstanceAs (SFinite (ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (d / 4 : ℝ)) • selfFactor ε q f))

theorem heatDensity_nonneg {h : ℝ} (hh : 0 ≤ h) (z : E d) : 0 ≤ heatDensity d h z := by unfold heatDensity; positivity

theorem measurable_heatDensity (d : ℕ) (h : ℝ) : Measurable (heatDensity d h) := by unfold heatDensity; fun_prop

theorem measurable_heatConv (h : ℝ) (a : Measure (E d)) [SFinite a] : Measurable (heatConv h a) :=
  Measurable.lintegral_prod_right' (f := fun w : E d × E d => ENNReal.ofReal (heatDensity d h (w.1 - w.2)))
    ((measurable_heatDensity d h).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

theorem heatConv_smul (h : ℝ) (c : ℝ≥0∞) (a : Measure (E d)) (z : E d) : heatConv h (c • a) z = c * heatConv h a z := by
  rw [heatConv, lintegral_smul_measure, heatConv, smul_eq_mul]

theorem heatDensity_eq_gaussK (ε : Coeff) (x y : E d) : ENNReal.ofReal (heatDensity d ε.1 (x - y)) =
    ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (-(d / 2 : ℝ))) * gaussK ε x y := by
  have hε := ε.2
  rw [gaussK, ← ENNReal.ofReal_mul (by positivity)]; rfl

theorem heatConv_eq_gaussK (ε : Coeff) (a : Measure (E d)) (x : E d) : heatConv ε.1 a x =
    ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (-(d / 2 : ℝ))) * ∫⁻ y, gaussK ε x y ∂a := by
  simp only [heatConv, heatDensity_eq_gaussK]
  exact lintegral_const_mul _ (by unfold gaussK; fun_prop)

theorem heatConv_half (ε : Coeff) (q : PTwo (E d)) (f : E d → ℝ) (z : E d) : heatConv (ε.1 / 2) (selfFactor ε q f) z =
    ENNReal.ofReal ((Real.pi * ε.1) ^ (-(d / 2 : ℝ))) * midMass ε q f z := by
  have hε := ε.2
  rw [heatConv, midMass, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [midWeight, ← ENNReal.ofReal_mul (by positivity), heatDensity, norm_sub_rev]
  congr 2
  · congr 1; ring
  · congr 2; ring

theorem lintegral_gaussK_scale (ε : Coeff) (σ : Measure (E d)) [SFinite σ] {F : E d × E d → ℝ≥0∞} (hF : Measurable F) {c1 c2 : ℝ≥0∞}
    (hcc : c1 * (c1 * c2) = 1) : c1 * ∫⁻ x, c1 * ∫⁻ y, c2 * gaussK ε x y * F (x, y) ∂σ ∂σ = ∫⁻ x, ∫⁻ y, gaussK ε x y * F (x, y) ∂σ ∂σ := by
  have mG : Measurable fun z : E d × E d => gaussK ε z.1 z.2 := by unfold gaussK; fun_prop
  have mJ : Measurable fun x : E d => ∫⁻ y, gaussK ε x y * F (x, y) ∂σ := Measurable.lintegral_prod_right' (f := fun z : E d × E d => gaussK ε z.1 z.2 * F z) (mG.mul hF)
  have e1 (x : E d) : c1 * ∫⁻ y, c2 * gaussK ε x y * F (x, y) ∂σ = (c1 * c2) * ∫⁻ y, gaussK ε x y * F (x, y) ∂σ := by
    have mx : Measurable fun y => gaussK ε x y * F (x, y) := by unfold gaussK; fun_prop
    simp only [mul_assoc]
    rw [lintegral_const_mul _ mx]
  simp only [e1]
  rw [lintegral_const_mul _ mJ, ← mul_assoc, hcc, one_mul]

section
variable (h : IsDualPair ε q q f f)
include h

/-- `dq = (H_ε a_q) da_q` -/
theorem IsDualPair.eq_withDensity_heatFactor : q.meas = (heatFactor ε q f).withDensity (heatConv ε.1 (heatFactor ε q f)) := by
  have hε := ε.2
  have e1 : heatConv ε.1 (heatFactor ε q f) = (ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (d / 4 : ℝ)) * ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (-(d / 2 : ℝ)))) •
      fun x => ∫⁻ y, gaussK ε x y ∂selfFactor ε q f := funext fun x => by
    rw [heatFactor, heatConv_smul, heatConv_eq_gaussK, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  have mK : Measurable fun x : E d => ∫⁻ y, gaussK ε x y ∂selfFactor ε q f :=
    Measurable.lintegral_prod_right' (f := fun w : E d × E d => gaussK ε w.1 w.2) (by unfold gaussK; fun_prop)
  rw [e1, heatFactor, withDensity_smul_measure, withDensity_smul _ mK, smul_smul, ← h.eq_withDensity_factor, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
    show (d / 4 : ℝ) + (d / 4 + -(d / 2)) = 0 by ring]
  simp

/-- `log A_q = (f - |x|²/2)/ε - (d/4) log(2πε)` for `A_q = H_ε a_q` -/
theorem IsDualPair.heatConv_heatFactor : heatConv ε.1 (heatFactor ε q f) =ᵐ[q.meas] fun x => ENNReal.ofReal (Real.exp (logA ε f x)) := by
  have hε := ε.2
  have mf := h.measurable_left
  filter_upwards [h.ae_exp_eq] with x hx
  have e1 : ∫⁻ y, gaussK ε x y ∂selfFactor ε q f = ENNReal.ofReal (Real.exp ((f x - ‖x‖ ^ 2 / 2) / ε.1)) := by
    rw [selfFactor, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by unfold gaussK; fun_prop), sub_div, Real.exp_sub, ← hx.2, div_eq_inv_mul,
      ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hx.1 (ae_of_all _ fun _ => (Real.exp_pos _).le), ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, gaussK, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add,
      norm_sub_sq_real]
    congr 2; field_simp; ring
  rw [heatFactor, heatConv_smul, heatConv_eq_gaussK, e1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by positivity), Real.rpow_def_of_pos (by positivity), ← Real.exp_add, logA]
  congr 2; ring

/-- `dπ_{q,q}(x,x') = g_ε(x-x') da_q(x) da_q(x')` -/
theorem IsDualPair.optimalPlan_self_eq : optimalPlan ε q q = ((heatFactor ε q f).prod (heatFactor ε q f)).withDensity
    fun z => ENNReal.ofReal (heatDensity d ε.1 (z.1 - z.2)) := by
  have hε := ε.2
  have mg := measurable_heatDensity d ε.1
  have hs : heatFactor ε q f = ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (d / 4 : ℝ)) • selfFactor ε q f := rfl
  have hcc : ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (d / 4 : ℝ)) * (ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (d / 4 : ℝ)) *
      ENNReal.ofReal ((2 * Real.pi * ε.1) ^ (-(d / 2 : ℝ)))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      show (d / 4 : ℝ) + (d / 4 + -(d / 2)) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [h.lintegral_optimalPlan hF, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, lintegral_prod _ (by fun_prop)]
  simp only [hs, lintegral_smul_measure, Pi.mul_apply, heatDensity_eq_gaussK, smul_eq_mul]
  exact (lintegral_gaussK_scale ε _ hF hcc).symm

/-- **the density of the midpoint is `(H_{ε/2} a_q)²`** -/
theorem IsDualPair.exp_midLog_eq (z : E d) : ENNReal.ofReal (Real.exp (midLog ε q f z)) = heatConv (ε.1 / 2) (heatFactor ε q f) z ^ 2 := by
  have hε := ε.2
  rw [← h.midConst_mul_sq, heatFactor, heatConv_smul, heatConv_half, ← mul_assoc, mul_pow, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    midConst, finrank_euclideanSpace_fin]
  congr 2
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity), Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.log_div (by norm_num) (by positivity), Real.log_mul (by positivity) hε.ne', Real.log_mul (by positivity) hε.ne',
    Real.log_mul (by norm_num) Real.pi_ne_zero]
  congr 1; push_cast; ring

theorem IsDualPair.midLaw_eq_sq : (midLaw ε q).meas = volume.withDensity fun z => heatConv (ε.1 / 2) (heatFactor ε q f) z ^ 2 := by
  rw [h.midLaw_eq]; simp only [h.exp_midLog_eq]

/-- **(sh:costs), second identity** -/
theorem IsDualPair.entropicCost_self_eq : Integrable (logA ε f) q.meas ∧
    entropicCost ε q q / (2 * ε.1) = -∫ x, logA ε f x ∂q.meas - d / 4 * Real.log (2 * Real.pi * ε.1) := by
  have hε := ε.2
  refine ⟨h.integrable_logA, ?_⟩
  have iq : Integrable (fun x : E d => ‖x‖ ^ 2 / 2) q.meas := (q.memLp_id.integrable_norm_pow two_ne_zero).div_const 2
  have jf := ((isDualPair_spec ε q q).2.2 f f h).1
  have jc : Integrable (fun x => (f x - ‖x‖ ^ 2 / 2) / ε.1) q.meas := (jf.sub iq).div_const _
  have e1 := (payoff_spec ε q q).1 f f h
  simp only [logA]
  rw [integral_sub jc (integrable_const _), integral_div, integral_sub jf iq, integral_div]
  simp only [integral_const, probReal_univ, one_smul]
  rw [payoff] at e1
  have e2 : entropicCost ε q q = ∫ x, ‖x‖ ^ 2 ∂q.meas - 2 * ∫ x, f x ∂q.meas := by linarith
  rw [e2]; field_simp; ring

end

/-- `D_q = ∫ KL(π^x | G_{x,ε}) dq(x)` -/
def crossEnt (ε : Coeff) (q p : PTwo (E d)) : ℝ≥0∞ := ∫⁻ x, klDiv ((optimalPlan ε q p).condKernel x) (heatRow d ε.1 x) ∂q.meas

theorem crossEnt_eq (ε : Coeff) (q p : PTwo (E d)) : crossEnt ε q p = klDiv (optimalPlan ε q p) (q.meas ⊗ₘ heatRow d ε.1) := by
  have k1 := klDiv_compProd_right (μ := q.meas) (κ := (optimalPlan ε q p).condKernel) (η := heatRow d ε.1)
  have k2 : q.meas ⊗ₘ (optimalPlan ε q p).condKernel = optimalPlan ε q p := by
    conv_lhs => rw [← (isCoupling_optimalPlan ε q p).fst_eq]
    exact (optimalPlan ε q p).disintegrate _
  rw [k2] at k1; exact k1.symm

/-- the entropy of a coupling with density `e^{φ(y) - c(x)}` as a difference of integrals over the marginals -/
theorem toReal_klDiv_of_density {q P : PTwo (E d)} {μ R : Measure (E d × E d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure R]
    (hc : IsCoupling μ q.meas P.meas) {φ c : E d → ℝ} (mφ : Measurable φ) (mc : Measurable c) (iφ : Integrable φ P.meas) (ic : Integrable c q.meas)
    (hd : μ = R.withDensity fun z => ENNReal.ofReal (Real.exp (φ z.2 - c z.1))) (hf : klDiv μ R ≠ ⊤) :
    (klDiv μ R).toReal = ∫ y, φ y ∂P.meas - ∫ x, c x ∂q.meas := by
  have i1 : Integrable (fun z : E d × E d => φ z.2) μ := hc.integrable_comp_snd iφ
  have i2 : Integrable (fun z : E d × E d => c z.1) μ := hc.integrable_comp_fst ic
  have mk : Measurable fun z : E d × E d => φ z.2 - c z.1 := by fun_prop
  rw [(klDiv_eq_integral_of_withDensity_exp mk hd hf).2, integral_sub i1 i2, hc.integral_comp_snd iφ.1, hc.integral_comp_fst ic.1]

section
variable (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U) (h : IsDualPair ε q p f g)
include hm hmL hU h1 h2 hp h

theorem klDiv_cross_ne_top : klDiv (optimalPlan ε q p) (q.meas ⊗ₘ heatRow d ε.1) ≠ ⊤ := by
  have mf := h.measurable_left
  have hc := isCoupling_optimalPlan ε q p
  obtain ⟨g1, g2⟩ := gradient_crossLog hm hU h1 hp h
  have g3 (y) : ‖∇ (crossLog ε q f U) y‖ ^ 2 = ‖crossDrift ε q p y + ∇ U y‖ ^ 2 := by rw [g2, norm_neg]
  have mU : MemLp (∇ U) 2 p.meas := memLp_gradient_potential hm hmL hU h1 h2 p
  exact (heat_transport (φ := crossLog ε q f U) (c := fun x => (f x - ‖x‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1))
    (μ := optimalPlan ε q p) hc.fst_eq hc.snd_eq.symm ε.2 (g1.of_le (by norm_num)) (by fun_prop) (optimalPlan_eq_heatRow hm hU h1 hp h)
    (by simp only [g3]; exact ((memLp_crossDrift ε q p).add mU).integrable_norm_pow two_ne_zero)).1

theorem toReal_klDiv_cross : (klDiv (optimalPlan ε q p) (q.meas ⊗ₘ heatRow d ε.1)).toReal =
    ((∫ y, ‖y‖ ^ 2 ∂p.meas) / 2 - ∫ y, g y ∂p.meas) / ε.1 + ∫ y, potLog U y ∂p.meas -
      ((∫ x, f x ∂q.meas - (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1)) := by
  have mf := h.measurable_left
  have hc := isCoupling_optimalPlan ε q p
  have j2 := (cross_transport hm hmL hU h1 h2 hp h).1
  have mφ : Measurable (crossLog ε q f U) := (gradient_crossLog hm hU h1 hp h).1.continuous.measurable
  have iq : Integrable (fun x : E d => ‖x‖ ^ 2 / 2) q.meas := (q.memLp_id.integrable_norm_pow two_ne_zero).div_const 2
  have ip : Integrable (fun x : E d => ‖x‖ ^ 2 / 2) p.meas := (p.memLp_id.integrable_norm_pow two_ne_zero).div_const 2
  obtain ⟨jf, jg, _⟩ := (isDualPair_spec ε q p).2.2 f g h
  have jr : Integrable (rightPot ε q f) p.meas := jg.congr h.ae_eq_rightPot
  have jc : Integrable (fun x => (f x - ‖x‖ ^ 2 / 2) / ε.1) q.meas := (jf.sub iq).div_const _
  set c : E d → ℝ := fun x => (f x - ‖x‖ ^ 2 / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1) with hcd
  have mc : Measurable c := by rw [hcd]; fun_prop
  have jc' : Integrable c q.meas := jc.sub (integrable_const _)
  have j1 : Integrable (fun y => (‖y‖ ^ 2 / 2 - rightPot ε q f y) / ε.1) p.meas := (ip.sub jr).div_const _
  have jφ : Integrable (crossLog ε q f U) p.meas := j1.add j2
  have e1 : ∫ y, crossLog ε q f U y ∂p.meas = ((∫ y, ‖y‖ ^ 2 ∂p.meas) / 2 - ∫ y, g y ∂p.meas) / ε.1 + ∫ y, potLog U y ∂p.meas := by
    simp only [crossLog]
    rw [integral_add j1 j2, integral_div, integral_sub ip jr, integral_div, integral_congr_ae h.ae_eq_rightPot]
  have e2 : ∫ x, c x ∂q.meas = (∫ x, f x ∂q.meas - (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2) / ε.1 - d / 2 * Real.log (2 * Real.pi * ε.1) := by
    rw [hcd, integral_sub jc (integrable_const _), integral_div, integral_sub jf iq, integral_div]; simp
  rw [toReal_klDiv_of_density hc mφ mc jφ jc' (optimalPlan_eq_heatRow hm hU h1 hp h) (klDiv_cross_ne_top hm hmL hU h1 h2 hp h), e1, e2]

end

/-- **(sh:costs), first identity**; `Ent(p) = ∫ log p dp` -/
theorem entropicCost_cross_eq (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U)
    (ε : Coeff) (q : PTwo (E d)) : crossEnt ε q p ≠ ⊤ ∧ Integrable (potLog U) p.meas ∧
      entropicCost ε q p / ε.1 = (crossEnt ε q p).toReal - ∫ y, potLog U y ∂p.meas - d / 2 * Real.log (2 * Real.pi * ε.1) := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  refine ⟨by rw [crossEnt_eq]; exact klDiv_cross_ne_top hm hmL hU h1 h2 hp h, (cross_transport hm hmL hU h1 h2 hp h).1, ?_⟩
  have e4 := (payoff_spec ε q p).1 f g h
  rw [payoff] at e4
  rw [crossEnt_eq, toReal_klDiv_cross hm hmL hU h1 h2 hp h,
    show entropicCost ε q p = (∫ x, ‖x‖ ^ 2 ∂q.meas) / 2 + (∫ x, ‖x‖ ^ 2 ∂p.meas) / 2 - (∫ x, f x ∂q.meas + ∫ y, g y ∂p.meas) by linarith]
  ring

end SGF

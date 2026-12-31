module
public import SinkhornGradientFlow.Linear.Smoothing
public import SinkhornGradientFlow.Linear.KernelOperator

/-! # The operators of the smoothing kernel

`S` maps `L²(p)` to `L²(dz)` with `⟨S u, S v⟩ = ∫ (P u) v dp`, and `Q` extends `∇φ ↦ S f_{∇φ}` to all square-integrable fields. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ}

/-- the triple integral behind `S* S = P` -/
theorem integral_smooth_mul_smooth (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) {u v : V → ℝ}
    (hu : MemLp u 2 p.meas) (hv : MemLp v 2 p.meas) :
    ∫ z, (∫ x, sm ε p z x * u x ∂p.meas) * (∫ y, sm ε p z y * v y ∂p.meas) = ∫ x, u x * avg ε p v x ∂p.meas := by
  have hv1 : Integrable v p.meas := hv.integrable (by norm_num)
  -- integrability of `u(x) ℓ(x,y) v(y)`
  have hkc := (continuous_kern ε p).aestronglyMeasurable (μ := p.meas.prod p.meas)
  have hum : AEStronglyMeasurable (fun w : V × V => u w.1) (p.meas.prod p.meas) := hu.aestronglyMeasurable.comp_fst
  have hvm : AEStronglyMeasurable (fun w : V × V => v w.2) (p.meas.prod p.meas) := hv.aestronglyMeasurable.comp_snd
  have i1 : Integrable (fun w : V × V => u w.1 * (kern ε p w.1 w.2 * v w.2)) (p.meas.prod p.meas) := by
    have hM : AEStronglyMeasurable (fun w : V × V => u w.1 * (kern ε p w.1 w.2 * v w.2)) (p.meas.prod p.meas) := hum.mul (hkc.mul hvm)
    refine (integrable_prod_iff hM).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun x => (integrable_kern_mul (ε := ε) hG hv x).const_mul (u x)
    · have h1 := (integral_avg_sq_add_le (ε := ε) hm hp hG hv.norm).1
      refine (hu.norm.integrable_mul h1).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply, norm_mul, integral_const_mul, Real.norm_of_nonneg (kern_pos ε p x _).le]
      rfl
  -- integrability of the triple product
  have hsm1 : AEStronglyMeasurable (fun w : V × V × V => sm ε p w.1 w.2.1) (volume.prod (p.meas.prod p.meas)) :=
    ((continuous_sm (ε := ε) (p := p)).comp (by fun_prop : Continuous fun w : V × V × V => (w.1, w.2.1))).aestronglyMeasurable
  have hsm2 : AEStronglyMeasurable (fun w : V × V × V => sm ε p w.1 w.2.2) (volume.prod (p.meas.prod p.meas)) :=
    ((continuous_sm (ε := ε) (p := p)).comp (by fun_prop : Continuous fun w : V × V × V => (w.1, w.2.2))).aestronglyMeasurable
  have i2 : Integrable (fun w : V × V × V => (sm ε p w.1 w.2.1 * u w.2.1) * (sm ε p w.1 w.2.2 * v w.2.2)) (volume.prod (p.meas.prod p.meas)) := by
    have hM : AEStronglyMeasurable (fun w : V × V × V => (sm ε p w.1 w.2.1 * u w.2.1) * (sm ε p w.1 w.2.2 * v w.2.2))
        (volume.prod (p.meas.prod p.meas)) := (hsm1.mul hum.comp_snd).mul (hsm2.mul hvm.comp_snd)
    refine (integrable_prod_iff' hM).2 ⟨?_, ?_⟩
    · refine ae_of_all _ fun w => ?_
      refine ((integral_sm_mul_sm (ε := ε) (p := p) w.1 w.2).1.mul_const (u w.1 * v w.2)).congr (ae_of_all _ fun z => ?_)
      simp only; ring
    · refine i1.norm.congr (ae_of_all _ fun w => ?_)
      have e : ∀ z, ‖sm ε p z w.1 * u w.1 * (sm ε p z w.2 * v w.2)‖ = (sm ε p z w.1 * sm ε p z w.2) * (‖u w.1‖ * ‖v w.2‖) := fun z => by
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (sm_pos z w.1).le, Real.norm_of_nonneg (sm_pos z w.2).le]; ring
      simp only [e, integral_mul_const, (integral_sm_mul_sm w.1 w.2).2, norm_mul, Real.norm_of_nonneg (kern_pos ε p w.1 w.2).le]
      ring
  have e1 : ∀ z, (∫ x, sm ε p z x * u x ∂p.meas) * (∫ y, sm ε p z y * v y ∂p.meas) =
      ∫ w : V × V, (sm ε p z w.1 * u w.1) * (sm ε p z w.2 * v w.2) ∂(p.meas.prod p.meas) := fun z => (integral_prod_mul _ _).symm
  simp only [e1]
  rw [integral_integral_swap (f := fun z (w : V × V) => (sm ε p z w.1 * u w.1) * (sm ε p z w.2 * v w.2)) i2]
  have e2 : ∀ w : V × V, ∫ z, (sm ε p z w.1 * u w.1) * (sm ε p z w.2 * v w.2) = u w.1 * (kern ε p w.1 w.2 * v w.2) := fun w => by
    rw [← (integral_sm_mul_sm w.1 w.2).2, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only; ring
  simp only [e2]
  rw [integral_prod _ i1]
  simp only [integral_const_mul]
  rfl

/-- **the smoothing operator** -/
theorem exists_smoothing (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas)
    (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas) :
    ∃ S : Lp ℝ 2 p.meas →L[ℝ] Lp ℝ 2 (volume : Measure V), (∀ u, S u =ᵐ[volume] fun z => ∫ y, sm ε p z y * u y ∂p.meas) ∧
      ∀ u v, ⟪S u, S v⟫ = ∫ x, u x * avg ε p v x ∂p.meas := by
  obtain ⟨S, -, hS⟩ := exists_kernelOperator (memLp_sm hd)
  have hS' : ∀ u, S u =ᵐ[volume] fun z => ∫ y, sm ε p z y * u y ∂p.meas := fun u => by
    refine (hS u).trans (ae_of_all _ fun z => ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  refine ⟨S, hS', fun u v => ?_⟩
  rw [L2.inner_def, ← integral_smooth_mul_smooth hm hp hG (Lp.memLp u) (Lp.memLp v)]
  refine integral_congr_ae ?_
  filter_upwards [hS' u, hS' v] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **the operator on fields**: it is compact and agrees with `S f_{∇φ}` on the gradients of test functions -/
theorem exists_gradientSmoothing {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (hm : 0 < m) {U : V → ℝ} (hU : IsPotential m L p U)
    (hd : ∃ b > 0, Integrable (fun x => kern ε p x x * Real.exp (b * ‖x‖ ^ 2)) p.meas) :
    ∃ Q : Lp V 2 p.meas →L[ℝ] Lp ℝ 2 (volume : Measure V), IsCompactOperator Q ∧
      (∀ H, Q H =ᵐ[volume] fun z => ∫ y, ⟪gsm ε p z y, H y⟫ ∂p.meas) ∧
      ∀ (φ : V → ℝ) (H : Lp V 2 p.meas), ContDiff ℝ ∞ φ → HasCompactSupport φ → H =ᵐ[p.meas] gradient φ →
        ∀ z, ∫ y, ⟪gsm ε p z y, H y⟫ ∂p.meas = ∫ y, sm ε p z y * divF b (fun x => Real.exp (-U x)) φ y ∂p.meas := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_kernelOperator (memLp_gsm hm hU.isStronglyLogConcave hd)
  refine ⟨Q, hQ, hQ', fun φ H hφ hφc hH z => ?_⟩
  rw [hU.integral_mul_divF b hφ hφc ((contDiff_sm z).of_le (by exact WithTop.coe_le_coe.2 le_top))]
  refine integral_congr_ae ?_
  filter_upwards [hH] with y hy
  rw [hy, gradient_sm]

end SGF.Lin

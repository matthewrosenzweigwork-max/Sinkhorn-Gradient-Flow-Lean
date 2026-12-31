module
public import Mathlib
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Empirical.SelfSystem
public import SinkhornGradientFlow.Empirical.Descent

/-! # N074a and N073c -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem ae_tendsto_integral_exp_sq_empirical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : PTwo V} {ζ : ℕ → Ω → V} (hζ : ∀ j, HasLaw (ζ j) p.meas P) (hi : iIndepFun ζ P) {a : ℝ}
    (ha : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas) :
    ∀ᵐ w ∂P, Tendsto (fun M : ℕ => ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂(empirical fun j : Fin (M + 1) => ζ j w).meas) atTop
      (𝓝 (∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas)) := by
  have hF : Measurable fun y : V => Real.exp (a * ‖y‖ ^ 2) := by fun_prop
  have h := strong_law_ae_real (μ := P) (fun j w => Real.exp (a * ‖ζ j w‖ ^ 2))
    (by
      rw [← (hζ 0).map_eq] at ha
      exact (integrable_map_measure hF.aestronglyMeasurable (hζ 0).aemeasurable).1 ha)
    (fun i j hij => (hi.indepFun hij).comp hF hF)
    fun i => (HasLaw.identDistrib (hζ i) (hζ 0)).comp hF
  have e : ∫ w, Real.exp (a * ‖ζ 0 w‖ ^ 2) ∂P = ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas := by
    simpa only [Function.comp_def] using (hζ 0).integral_comp hF.aestronglyMeasurable
  filter_upwards [h] with w hw
  rw [e] at hw
  refine (hw.comp (tendsto_add_atTop_nat 1)).congr fun M => ?_
  simp only [Function.comp_def]
  rw [integral_empirical, Finset.sum_range, div_eq_inv_mul]

theorem descent_step_order (ε : Coeff) :
    (∀ (N : ℕ) [NeZero N] (ν : PTwo V) (X : Fin N → V),
      sinkhornDiv ε (empirical (particleStep ε ν (2 / descentConst N) X)) ν ≤ sinkhornDiv ε (empirical X) ν) ∧
    Tendsto (fun N : ℕ => 2 / descentConst N * (2 * Real.log N)) atTop (𝓝 1) := by
  refine ⟨fun N _ ν X => ?_, ?_⟩
  · have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.one_le)
    have hL : 0 < descentConst N := by
      have : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
      unfold descentConst; linarith
    have h := (empirical_descent ε ν).2 X (2 / descentConst N) (by positivity)
    rw [div_mul_cancel₀ _ hL.ne'] at h
    norm_num at h
    linarith
  · have h1 : Tendsto (fun N : ℕ => (5 + 4 * Real.log 2) / Real.log N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ => 4 / ((5 + 4 * Real.log 2) / Real.log N + 4)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (4 : ℝ)) (f := (atTop : Filter ℕ))).div (h1.add_const 4) (by norm_num)
      rw [zero_add, div_self (by norm_num : (4 : ℝ) ≠ 0)] at this
      exact this
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hl : 0 < Real.log N := Real.log_pos (by linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [descentConst, Real.log_mul (by norm_num) (by positivity)]
    field_simp
    ring

end SGF

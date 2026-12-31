module
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.FactorPair
import SinkhornGradientFlow.Background.AnalyticDensity

/-! # Strict equilibria from the logarithm of a quotient of two factors

Support for Section 5.4 (manuscript, l. 6611-6619, N142) and Section 8.2 (l. 10220-10233, N219). The first law sits at finitely
many sites `T z_i`, and the velocity is `ε ∇ log (F/G)`. The derivative of the velocity is the second derivative of `log (F/G)`
in the coordinate `T⁻¹ x`; at nondegenerate maxima the first law is a strict equilibrium. The density of the target is
analytic when the one of the second factor is. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

section calculus
variable {L : V → ℝ}

theorem gradient_eq_riesz (L : V → ℝ) : gradient L = fun x => riesz (fderiv ℝ L x) := rfl

/-- the derivative of a multiple of a gradient, as a quadratic form -/
theorem inner_fderiv_gradient (hL : ContDiff ℝ 2 L) {ε : ℝ} {U : V → V} (hU : ∀ x, U x = ε • gradient L x) (x v : V) :
    ⟪fderiv ℝ U x v, v⟫ = ε * iteratedFDeriv ℝ 2 L x ![v, v] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ L) x := ((hL.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have h1 : HasFDerivAt U (ε • riesz.comp (fderiv ℝ (fderiv ℝ L) x)) x := by
    rw [funext hU]; exact (riesz.hasFDerivAt.comp x hd.hasFDerivAt).const_smul ε
  rw [h1.fderiv, iteratedFDeriv_two_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left, inner_riesz, Matrix.cons_val_zero, Matrix.cons_val_one]

variable (T : V ≃L[ℝ] V)

theorem gradient_eq_zero_of_comp (hL : Differentiable ℝ L) {y : V} (h : gradient (fun y => L (T y)) y = 0) : gradient L (T y) = 0 := by
  have h1 : fderiv ℝ (fun y => L (T y)) y = 0 := (InnerProductSpace.toDual ℝ V).symm.map_eq_zero_iff.1 h
  have h2 : HasFDerivAt (fun y => L (T y)) ((fderiv ℝ L (T y)).comp (T : V →L[ℝ] V)) y :=
    (hL (T y)).hasFDerivAt.comp y T.hasFDerivAt
  rw [h2.fderiv] at h1
  have h3 : fderiv ℝ L (T y) = 0 := by
    ext v
    simpa using congrArg (fun A : V →L[ℝ] ℝ => A (T.symm v)) h1
  rw [gradient, h3, map_zero]

theorem iteratedFDeriv_two_comp (hL : ContDiff ℝ 2 L) (y v : V) :
    iteratedFDeriv ℝ 2 (fun y => L (T y)) y ![T.symm v, T.symm v] = iteratedFDeriv ℝ 2 L (T y) ![v, v] := by
  have h := (T : V →L[ℝ] V).iteratedFDeriv_comp_right (n := 2) hL y (i := 2) le_rfl
  have h1 := congrArg (fun A => A ![T.symm v, T.symm v]) h
  refine h1.trans ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp
end calculus

section quotient
variable {ι : Type} [Fintype ι] {ε : Coeff} {T : V ≃L[ℝ] V} {z : ι → V} {c : ι → ℝ} {β : Measure V} {b : ℝ} {s p : PTwo V}

/-- `log (F/G)` for the sites `x_i` -/
def logQ (ε : Coeff) (x : ι → V) (c : ι → ℝ) (β : Measure V) (y : V) : ℝ :=
  Real.log ((∫ u, Real.exp (⟪y, u⟫ / ε.1) ∂β) / ∑ i, c i * Real.exp (⟪y, x i⟫ / ε.1))

/-- `log (F/G)` in the coordinate `y = T⁻¹ x` -/
def logFG (ε : Coeff) (T : V ≃L[ℝ] V) (z : ι → V) (c : ι → ℝ) (β : Measure V) (y : V) : ℝ :=
  Real.log ((∫ x, Real.exp (⟪T y, x⟫ / ε.1) ∂β) / ∑ i, c i * Real.exp (⟪T y, T (z i)⟫ / ε.1))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem analyticOnNhd_expSum (ε : ℝ) (x : ι → V) (c : ι → ℝ) : AnalyticOnNhd ℝ (fun y => ∑ i, c i * Real.exp (⟪y, x i⟫ / ε)) univ := fun y _ => by
  refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
  have h : (fun y : V => Real.exp (⟪y, x i⟫ / ε)) = fun y => Real.exp ((ε⁻¹ • innerSL ℝ (x i)) y) := funext fun y => by
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm]; congr 1; ring
  rw [h]
  exact ((ε⁻¹ • innerSL ℝ (x i)).analyticAt y).rexp'

theorem analyticOnNhd_logQ [Nonempty ι] (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0)
    (x : ι → V) : AnalyticOnNhd ℝ (logQ ε x c β) univ := fun y _ => by
  have : NeZero β := ⟨hβ0⟩
  have e : (fun y => ∫ u, Real.exp (⟪y, u⟫ / ε.1) ∂β) = fun y => laplace (fun _ => 1) β (((ε.1)⁻¹ • ContinuousLinearMap.id ℝ V) y) :=
    funext fun y => (laplace_smul_one ε β y).symm
  have h1 : AnalyticAt ℝ (fun y => ∫ u, Real.exp (⟪y, u⟫ / ε.1) ∂β) y := by
    rw [e]
    exact (analyticOnNhd_laplace (w := fun _ => 1) hb hβ aestronglyMeasurable_const (M := 1) (fun _ => by simp) _ (mem_univ _)).comp
      (ContinuousLinearMap.analyticAt _ y)
  have h2 : 0 < ∫ u, Real.exp (⟪y, u⟫ / ε.1) ∂β := by rw [← laplace_smul_one]; exact laplace_one_pos hb hβ _
  have h3 : 0 < ∑ i, c i * Real.exp (⟪y, x i⟫ / ε.1) := Finset.sum_pos (fun i _ => mul_pos (hc i) (Real.exp_pos _)) Finset.univ_nonempty
  have h4 : AnalyticAt ℝ (fun y => (∫ u, Real.exp (⟪y, u⟫ / ε.1) ∂β) / ∑ i, c i * Real.exp (⟪y, x i⟫ / ε.1)) y :=
    h1.div (analyticOnNhd_expSum _ _ _ y (mem_univ y)) h3.ne'
  exact (analyticAt_id.log (div_pos h2 h3)).comp (f := fun y => (∫ u, Real.exp (⟪y, u⟫ / ε.1) ∂β) / ∑ i, c i * Real.exp (⟪y, x i⟫ / ε.1)) h4

/-- the velocity and its derivative, when the velocity is `ε ∇ log (F/G)` -/
theorem deriv_of_velocity [Nonempty ι] (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0)
    (hv : ∀ x, velocity ε s p x = ε.1 • gradient (logQ ε (fun i => T (z i)) c β) x) (y : V) :
    AnalyticOnNhd ℝ (logFG ε T z c β) univ ∧ (gradient (logFG ε T z c β) y = 0 → velocity ε s p (T y) = 0) ∧
      ∀ v, ⟪fderiv ℝ (velocity ε s p) (T y) v, v⟫ = ε.1 * iteratedFDeriv ℝ 2 (logFG ε T z c β) y ![T.symm v, T.symm v] := by
  have hA := analyticOnNhd_logQ (ε := ε) hc hb hβ hβ0 fun i => T (z i)
  have hC : ContDiff ℝ 2 (logQ ε (fun i => T (z i)) c β) := hA.contDiff
  have e : logFG ε T z c β = fun y => logQ ε (fun i => T (z i)) c β (T y) := rfl
  refine ⟨fun x _ => (hA (T x) (mem_univ _)).comp (T.analyticAt x), fun h => ?_, fun v => ?_⟩
  · rw [e] at h
    rw [hv, gradient_eq_zero_of_comp T (hC.differentiable (by norm_num)) h, smul_zero]
  · rw [e, iteratedFDeriv_two_comp T hC, inner_fderiv_gradient hC hv]

/-- the weights of the first law -/
theorem law_of_density (hc : ∀ i, 0 < c i) {x : ι → V} {H : V → ℝ} (hH : Measurable H) {n : ℕ} (e : Fin n ≃ ι)
    (hs : s.meas = (∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)).withDensity fun y => ENNReal.ofReal (H y)) :
    s.meas = ∑ j, ENNReal.ofReal (c (e j) * H (x (e j))) • Measure.dirac (x (e j)) := by
  rw [hs, ← withDensity_atomic hH fun j => hc (e j), atomic, ← Equiv.sum_comp e]

/-- **strict equilibrium**: critical points of `log (F/G)` at all sites with negative definite second derivative -/
theorem exists_strict_of_velocity (hz : Function.Injective z) (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β)
    (hβ0 : β ≠ 0) (hv : ∀ x, velocity ε s p x = ε.1 • gradient (logQ ε (fun i => T (z i)) c β) x) {H : V → ℝ} (hH : Measurable H) (hH0 : ∀ y, 0 < H y)
    (hs : s.meas = (∑ i, ENNReal.ofReal (c i) • Measure.dirac (T (z i))).withDensity fun y => ENNReal.ofReal (H y))
    (hcrit : ∀ i, gradient (logFG ε T z c β) (z i) = 0) {κ : ℝ} (hκ : 0 < κ)
    (hneg : ∀ i v, iteratedFDeriv ℝ 2 (logFG ε T z c β) (z i) ![v, v] ≤ -κ * ‖v‖ ^ 2) :
    ∃ (n : ℕ) (e : Fin n ≃ ι) (a : Fin n → ℝ) (κ' : ℝ), IsStrictEquilibrium ε p (fun j => T (z (e j))) a s κ' := by
  have hε := ε.2
  let e := (Fintype.equivFin ι).symm
  set M := ‖(T : V →L[ℝ] V)‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨_, e, fun j => c (e j) * H (T (z (e j))), ε.1 * (κ / M ^ 2), T.injective.comp (hz.comp e.injective), fun j => mul_pos (hc _) (hH0 _),
    law_of_density hc hH e hs, fun j => ?_, by positivity, fun j v => ?_⟩ <;> have : Nonempty ι := ⟨e j⟩
  · exact (deriv_of_velocity hc hb hβ hβ0 hv (z (e j))).2.1 (hcrit _)
  · rw [(deriv_of_velocity hc hb hβ hβ0 hv (z (e j))).2.2 v]
    have h1 : ‖v‖ ≤ M * ‖T.symm v‖ := by
      have h2 := (T : V →L[ℝ] V).le_opNorm (T.symm v)
      rw [ContinuousLinearEquiv.coe_coe, T.apply_symm_apply] at h2
      exact h2.trans (by gcongr; linarith)
    have h3 : κ * (‖v‖ / M) ^ 2 ≤ κ * ‖T.symm v‖ ^ 2 := by gcongr; rwa [div_le_iff₀ hM0, mul_comm]
    calc _ ≤ ε.1 * (-κ * ‖T.symm v‖ ^ 2) := by gcongr; exact hneg _ _
      _ ≤ ε.1 * -(κ * (‖v‖ / M) ^ 2) := by gcongr; linarith
      _ = _ := by rw [div_pow]; ring

/-- every site has positive mass -/
theorem mass_pos_of_density (hc : ∀ i, 0 < c i) {x : ι → V} {H : V → ℝ} (hH : Measurable H) (hH0 : ∀ y, 0 < H y)
    (hs : s.meas = (∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)).withDensity fun y => ENNReal.ofReal (H y)) (i : ι) : 0 < s.meas {x i} := by
  let e := (Fintype.equivFin ι).symm
  rw [law_of_density hc hH e hs, Measure.finsetSum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (e.symm i)))
  simp only [e.apply_symm_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem (mem_singleton _),
    Pi.one_apply, mul_one]
  exact ENNReal.ofReal_pos.2 (mul_pos (hc i) (hH0 _))
end quotient

/-- a positive analytic density times a positive analytic function -/
theorem hasAnalyticDensity_withDensity {β q : Measure V} (hA : HasAnalyticDensity β) {H : V → ℝ} (hH : AnalyticOnNhd ℝ H univ) (hH0 : ∀ y, 0 < H y)
    (hq : q = β.withDensity fun y => ENNReal.ofReal (H y)) : HasAnalyticDensity q := by
  obtain ⟨ρ, h1, h2, h3⟩ := hA
  refine ⟨fun y => ρ y * H y, h1.mul hH, fun y => mul_pos (h2 y) (hH0 y), ?_⟩
  have m1 := h1.continuous.measurable
  have m2 := hH.continuous.measurable
  rw [hq, h3, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1; funext y
  rw [Pi.mul_apply, ENNReal.ofReal_mul (h2 y).le]

/-- the image under a linear isomorphism of a measure with a positive analytic density -/
theorem hasAnalyticDensity_map (T : V ≃L[ℝ] V) {r : V → ℝ} (hr : AnalyticOnNhd ℝ r univ) (hr0 : ∀ x, 0 < r x) :
    HasAnalyticDensity ((volume.withDensity fun x => ENNReal.ofReal (r x)).map T) :=
  hasAnalyticDensity_map_clm (T := (T : V →L[ℝ] V)) (T' := (T.symm : V →L[ℝ] V)) T.apply_symm_apply T.symm_apply_apply hr hr0
end SGF.Cut

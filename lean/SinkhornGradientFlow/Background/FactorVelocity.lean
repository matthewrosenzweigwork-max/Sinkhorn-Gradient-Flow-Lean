module
public import SinkhornGradientFlow.Background.TwoFactors
public import SinkhornGradientFlow.Background.Jets
public import SinkhornGradientFlow.DefsB.Rest1

/-! # The velocity of the two factors, and strict equilibria

Support for Proposition 5.5 (manuscript, Section 5.4, line 6260). For `σ = ∑ a_i δ_{z_i}` and a measure
`β` with a Gaussian moment, the velocity is `ε ∇ log (F/G)`. If the quotient `F/G`, read through a surjective linear map,
has strict critical points at all sites, then the first law is a strict equilibrium. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section log
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- critical points and second derivatives of `R = e^{Φ ∘ T}` -/
theorem fderiv_eq_zero_of_exp {Φ : W → ℝ} (hΦ : ContDiff ℝ 2 Φ) {T : E' →L[ℝ] W} {S : W → E'} (hS : ∀ x, T (S x) = x)
    {R : E' → ℝ} (hR : ∀ w, R w = Real.exp (Φ (T w))) {w : E'} (h : fderiv ℝ R w = 0) :
    fderiv ℝ Φ (T w) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 R w ![v, v] = R w * iteratedFDeriv ℝ 2 Φ (T w) ![T v, T v] := by
  have hd := hΦ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ Φ) := (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : ∀ w, HasFDerivAt R (R w • (fderiv ℝ Φ (T w)).comp T) w := fun w => by
    have h2 := ((hd (T w)).hasFDerivAt.comp w T.hasFDerivAt).exp
    have e : R = fun w => Real.exp ((Φ ∘ T) w) := funext hR
    rw [e]; exact h2
  have hz : fderiv ℝ Φ (T w) = 0 := by
    ext x
    have h2 := congrArg (fun L : E' →L[ℝ] ℝ => L (S x)) ((h1 w).fderiv.symm.trans h)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hS, smul_eq_mul, zero_apply] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by rw [hR]; exact (Real.exp_pos _).ne')
  refine ⟨hz, fun v => ?_⟩
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have e : fderiv ℝ R = fun w => R w • (fderiv ℝ Φ (T w)).comp T := funext fun w => (h1 w).fderiv
  have h3 : HasFDerivAt (fun w => fderiv ℝ Φ (T w)) ((fderiv ℝ (fderiv ℝ Φ) (T w)).comp T) w :=
    (hd2 (T w)).hasFDerivAt.comp w T.hasFDerivAt
  have h4 : HasFDerivAt (fun w => R w * fderiv ℝ Φ (T w) (T v))
      (R w • (((fderiv ℝ (fderiv ℝ Φ) (T w)).comp T).flip (T v)) + fderiv ℝ Φ (T w) (T v) • (R w • (fderiv ℝ Φ (T w)).comp T))
      w := by
    have h5 := h3.clm_apply (hasFDerivAt_const (T v) w)
    refine ((h1 w).mul h5).congr_fderiv ?_
    ext x; simp
  have h6 : DifferentiableAt ℝ (fderiv ℝ R) w := by
    rw [e]
    exact (h1 w).differentiableAt.smul (h3.differentiableAt.clm_comp (differentiableAt_const T))
  have h7 : fderiv ℝ (fderiv ℝ R) w v v = fderiv ℝ (fun w => fderiv ℝ R w v) w v := by
    rw [fderiv_clm_apply h6 (differentiableAt_const v)]; simp
  have h8 : (fun w => fderiv ℝ R w v) = fun w => R w * fderiv ℝ Φ (T w) (T v) := by
    rw [e]; rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h7, h8, h4.fderiv, hz]
  simp
end log

/-- the logarithm of the quotient of the Laplace transforms of `β` and `σ` -/
@[expose] def logQuot (β σ : Measure V) (t : V) : ℝ :=
  Real.log (laplace (fun _ => 1) β t) - Real.log (laplace (fun _ => 1) σ t)

theorem laplace_smul_one (ε : Coeff) (μ : Measure V) (x : V) :
    laplace (fun _ => 1) μ ((ε.1)⁻¹ • x) = ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂μ := by
  rw [laplace_one]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [real_inner_smul_left]; congr 1; ring

variable {β σ : Measure V} [NeZero β] [NeZero σ] {b : ℝ} (hb : 0 < b)
  (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hσ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) σ)

include hb in
theorem analyticOnNhd_log_laplace {μ : Measure V} [NeZero μ] (hμ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ) :
    AnalyticOnNhd ℝ (fun t => Real.log (laplace (fun _ => 1) μ t)) univ := fun t ht => by
  have h1 : AnalyticAt ℝ Real.log (laplace (fun _ => 1) μ t) := analyticAt_id.log (laplace_one_pos hb hμ t)
  have h2 := analyticOnNhd_laplace (w := fun _ => 1) hb hμ aestronglyMeasurable_const (M := 1) (fun _ => by simp) t ht
  exact h1.comp h2

include hb hβ hσ in
theorem analyticOnNhd_logQuot : AnalyticOnNhd ℝ (logQuot β σ) univ :=
  (analyticOnNhd_log_laplace hb hβ).sub (analyticOnNhd_log_laplace hb hσ)

include hb hβ hσ in
/-- the velocity is `ε ∇ log (F/G)` -/
theorem velocity_of_factors {ε : Coeff} {s p : PTwo V} (h1 : ∀ x, condMean ε s p x = tiltMean β ((ε.1)⁻¹ • x))
    (h2 : ∀ x, condMean ε s s x = tiltMean σ ((ε.1)⁻¹ • x)) (x : V) :
    velocity ε s p x = riesz (fderiv ℝ (logQuot β σ) ((ε.1)⁻¹ • x)) := by
  have h : ∀ {μ : Measure V} [NeZero μ], Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) μ →
      Differentiable ℝ (fun t => Real.log (laplace (fun _ => 1) μ t)) := fun {μ} _ hμ t =>
    (analyticOnNhd_log_laplace hb hμ t (mem_univ t)).differentiableAt
  have e : logQuot β σ = (fun t => Real.log (laplace (fun _ => 1) β t)) - fun t => Real.log (laplace (fun _ => 1) σ t) := rfl
  rw [velocity, h1, h2, tiltMean_eq hb hβ, tiltMean_eq hb hσ, e, fderiv_sub (h hβ _) (h hσ _), map_sub]

theorem inner_riesz (φ : V →L[ℝ] ℝ) (v : V) : ⟪riesz φ, v⟫ = φ v := InnerProductSpace.toDual_symm_apply

include hb hβ hσ in
/-- strict critical points of the quotient at all sites give a strict equilibrium -/
theorem isStrictEquilibrium_of_factors {ε : Coeff} {s p : PTwo V}
    (h1 : ∀ x, condMean ε s p x = tiltMean β ((ε.1)⁻¹ • x)) (h2 : ∀ x, condMean ε s s x = tiltMean σ ((ε.1)⁻¹ • x))
    {n : ℕ} {z : Fin n → V} {a : Fin n → ℝ} (hz : Function.Injective z) (ha : ∀ i, 0 < a i)
    (hs : s.meas = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (z i)) {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {T : E' →L[ℝ] V} {S : V → E'} (hS : ∀ x, T (S x) = x) {R : E' → ℝ}
    (hR : ∀ w, R w = Real.exp (logQuot β σ (T w))) {w : Fin n → E'} (hw : ∀ i, T (w i) = (ε.1)⁻¹ • z i)
    (hcrit : ∀ i, fderiv ℝ R (w i) = 0) {c : ℝ} (hc : 0 < c)
    (hneg : ∀ i v, iteratedFDeriv ℝ 2 R (w i) ![v, v] ≤ -c * ‖v‖ ^ 2) {C : ℝ} (hC : ∀ i, R (w i) ≤ C) :
    HasStrictEquilibrium ε p s := by
  have hε := ε.2
  have hΦ : ContDiff ℝ ∞ (logQuot β σ) := (analyticOnNhd_logQuot hb hβ hσ).contDiff
  have hd2 : Differentiable ℝ (fderiv ℝ (logQuot β σ)) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hcr := fun i => fderiv_eq_zero_of_exp (hΦ.of_le (le_infty 2)) hS hR (hcrit i)
  have hV := velocity_of_factors hb hβ hσ h1 h2
  set M := ‖T‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  set C' := max C 1 with hC'
  have hC0 : 0 < C' := lt_max_of_lt_right one_pos
  refine ⟨n, z, a, (ε.1)⁻¹ * (c / (C' * M ^ 2)), hz, ha, hs, fun i => ?_, by positivity, fun i v => ?_⟩
  · rw [hV, ← hw, (hcr i).1, map_zero]
  · have h3 : HasFDerivAt (velocity ε s p)
        (riesz.comp ((fderiv ℝ (fderiv ℝ (logQuot β σ)) ((ε.1)⁻¹ • z i)).comp ((ε.1)⁻¹ • ContinuousLinearMap.id ℝ V)))
        (z i) := by
      rw [funext hV]
      exact riesz.hasFDerivAt.comp (z i) ((hd2 _).hasFDerivAt.comp (z i) ((hasFDerivAt_id (z i)).const_smul (ε.1)⁻¹))
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul,
      real_inner_smul_left, inner_riesz]
    have h4 := (hcr i).2 (S v)
    rw [hS, iteratedFDeriv_two_apply (logQuot β σ), hw] at h4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    have h5 := hneg i (S v)
    have hR0 : 0 < R (w i) := by rw [hR]; exact Real.exp_pos _
    have h6 : ‖v‖ ≤ M * ‖S v‖ := by
      have h7 := T.le_opNorm (S v)
      rw [hS] at h7
      exact h7.trans (by gcongr; linarith)
    have h8 : c * (‖v‖ / M) ^ 2 ≤ c * ‖S v‖ ^ 2 := by
      gcongr; rwa [div_le_iff₀ hM0, mul_comm]
    set q := fderiv ℝ (fderiv ℝ (logQuot β σ)) ((ε.1)⁻¹ • z i) v v
    have h9 : R (w i) * q ≤ -(c * (‖v‖ / M) ^ 2) := by rw [← h4]; linarith
    have h10 : q ≤ -(c * (‖v‖ / M) ^ 2) / C' := by
      rw [le_div_iff₀ hC0]
      have h11 : q ≤ 0 := by
        by_contra hq
        have : 0 < R (w i) * q := mul_pos hR0 (not_le.1 hq)
        have : 0 ≤ c * (‖v‖ / M) ^ 2 := by positivity
        linarith
      have h12 : R (w i) ≤ C' := (hC i).trans (le_max_left _ _)
      nlinarith
    calc (ε.1)⁻¹ * q ≤ (ε.1)⁻¹ * (-(c * (‖v‖ / M) ^ 2) / C') := by gcongr
      _ = -((ε.1)⁻¹ * (c / (C' * M ^ 2))) * ‖v‖ ^ 2 := by rw [div_pow]; field_simp
end SGF

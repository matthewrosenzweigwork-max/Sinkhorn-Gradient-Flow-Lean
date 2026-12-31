module
public import SinkhornGradientFlow.Linear.MeanZero
public import SinkhornGradientFlow.Linear.Separation
public import SinkhornGradientFlow.Linear.TestGradients
import SinkhornGradientFlow.Flow.Wellposed

/-! # The linearized operator of Theorem 2.5 (l. 5120–5261)

`A` is compact, symmetric, nonpositive and injective on `𝒢_p`, and `A ∇φ = -ε ∇(P u)` with `u - P² u = -ρ⁻¹ div(ρ ∇φ)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {ι : Type} [Fintype ι]

theorem integral_divF (b : OrthonormalBasis ι ℝ V) {U : V → ℝ} (hU : IsPotential m L p U) {φ : V → ℝ} (hφ : IsTest φ) :
    ∫ x, divF b (fun x => Real.exp (-U x)) φ x ∂p.meas = 0 := by
  have h := hU.integral_mul_divF b hφ.1 hφ.2 (v := fun _ => 1) contDiff_const
  simpa [gradient] using h

theorem memLp_divF (b : OrthonormalBasis ι ℝ V) {U : V → ℝ} (hU : IsPotential m L p U) {φ : V → ℝ} (hφ : IsTest φ) :
    MemLp (divF b (fun x => Real.exp (-U x)) φ) 2 p.meas :=
  (continuous_divF b hU.contDiff.neg.exp (fun x => Real.exp_pos _) hφ.1).memLp_of_hasCompactSupport (hasCompactSupport_divF b hφ.2)

/-- **the linearized operator** -/
theorem exists_linearized_operator (b : OrthonormalBasis ι ℝ V) (hm : 0 < m) (hmL : m < L) (hpc : p ∈ targetClass ⊤ m L) {U : V → ℝ}
    (hU : IsPotential m L p U) :
    ∃ A : GradientFields p →L[ℝ] GradientFields p,
      IsCompactOperator A ∧ (∀ H K, ⟪A H, K⟫ = ⟪H, A K⟫) ∧ (∀ H, ⟪A H, H⟫ ≤ 0) ∧ (∀ H, A H = 0 → H = 0) ∧
      ∀ (φ : V → ℝ) (hφ : IsTest φ), ∃ u : V → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
        (∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = divF b (fun x => Real.exp (-U x)) φ x) ∧
        (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (avg ε p u) x := by
  have hp := hU.isStronglyLogConcave
  have hG : HasGaussianMoment p.meas := hp.hasGaussianMoment hm
  have hd := exists_integrable_kern_diag (ε := ε) hm hmL hpc
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := exists_centred_smoothing hm hp hG hd
  obtain ⟨Q, hQc, hQ1, hQ2⟩ := exists_gradientSmoothing (ε := ε) b hm hU hd
  set Q' : GradientFields p →L[ℝ] Lp ℝ 2 (volume : Measure V) := Q ∘L (gradientSpace p).subtypeL with hQ'
  have hQ'a : ∀ H : GradientFields p, Q' H = Q H.toLp := fun H => rfl
  have hQ'c : IsCompactOperator Q' := hQc.comp_clm _
  have hinj : ∀ H, Q' H = 0 → H = 0 := fun H h0 => by
    refine eq_zero_of_inner_test H fun φ hφ => ?_
    have h1 : ∀ᵐ z ∂(volume : Measure V), ∫ y, ⟪gsm ε p z y, H.toLp y⟫ ∂p.meas = 0 := by
      filter_upwards [hQ1 H.toLp, Lp.coeFn_zero ℝ 2 (volume : Measure V)] with z h2 h3
      rw [← h2, ← hQ'a, h0, h3]; rfl
    have h2 := integral_inner_gradient_eq_zero hm hp hG (Lp.memLp H.toLp) h1 hφ.1 hφ.2
    rw [inner_eq_integral, ← h2]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_field p] with x hx
    rw [hx, real_inner_comm]
  obtain ⟨A, hAc, hAs, hAn, hAi, hA⟩ := exists_generator hS1 hQ'c hinj ε.2
  refine ⟨A, hAc, hAs, hAn, hAi, fun φ hφ => ?_⟩
  -- the right-hand side of a test function as an element of `L²`
  have key : ∀ (ψ : V → ℝ) (hψ : IsTest ψ), S (memLp_divF b hU hψ).toLp = Q' (hψ.field p) := fun ψ hψ => by
    have h0 : ∫ x, (memLp_divF b hU hψ).toLp (divF b (fun x => Real.exp (-U x)) ψ) x ∂p.meas = 0 := by
      rw [integral_congr_ae (memLp_divF b hU hψ).coeFn_toLp, integral_divF b hU hψ]
    refine Lp.ext ?_
    filter_upwards [hS2 _ h0, hQ1 (hψ.field p).toLp] with z h1 h2
    rw [h1, hQ'a, h2, hQ2 ψ _ hψ.1 hψ.2 (hψ.coeFn_field p) z]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_divF b hU hψ).coeFn_toLp] with y hy
    rw [hy]
  obtain ⟨u, hu⟩ := exists_solution hS1 (memLp_divF b hU hφ).toLp
  have huL := Lp.memLp u
  set w := ContinuousLinearMap.adjoint S (S u) with hw
  have hw0 : ∫ x, w x ∂p.meas = 0 := hS3 u
  have hu0 : ∫ x, u x ∂p.meas = 0 := by
    have h1 : u = (memLp_divF b hU hφ).toLp + ContinuousLinearMap.adjoint S (S w) := (sub_eq_iff_eq_add.1 hu)
    rw [← inner_oneL, h1, inner_add_right, inner_oneL, inner_oneL, hS3 w, integral_congr_ae (memLp_divF b hU hφ).coeFn_toLp,
      integral_divF b hU hφ, add_zero]
  have hwa : w =ᵐ[p.meas] avg ε p u := hS4 u hu0
  obtain ⟨ha1, ha2, -⟩ := integral_avg_sq_add_le (ε := ε) hm hp hG huL
  refine ⟨u, huL, hu0, ?_, ?_⟩
  · filter_upwards [hS4 w hw0, Lp.coeFn_sub u (ContinuousLinearMap.adjoint S (S w)), (memLp_divF b hU hφ).coeFn_toLp] with x h1 h2 h3
    rw [← h3, ← hu, h2, Pi.sub_apply, h1, avg_congr hwa]
  · -- the gradient of the average as an element of the space
    set K : GradientFields p := ⟨ha2.toLp, mem_gradientSpace (contDiff_avg hG huL) ha1 ha2⟩ with hK
    have hKL : K.toLp =ᵐ[p.meas] gradient (avg ε p u) := ha2.coeFn_toLp
    have h1 : A (hφ.field p) + ε.1 • K = 0 := by
      refine eq_zero_of_inner_test _ fun ψ hψ => ?_
      rw [inner_add_left, hA _ _ _ (key φ hφ) hu, ← key ψ hψ, ← ContinuousLinearMap.adjoint_inner_left, ← hw, inner_Lp_eq,
        real_inner_smul_left, inner_eq_integral]
      have h2 : ∫ x, w x * (memLp_divF b hU hψ).toLp (divF b (fun x => Real.exp (-U x)) ψ) x ∂p.meas =
          ∫ x, avg ε p u x * divF b (fun x => Real.exp (-U x)) ψ x ∂p.meas := by
        refine integral_congr_ae ?_
        filter_upwards [hwa, (memLp_divF b hU hψ).coeFn_toLp] with x h3 h4
        rw [h3, h4]
      have h5 : ∫ x, ⟪K.toLp x, (hψ.field p).toLp x⟫ ∂p.meas = ∫ x, ⟪gradient (avg ε p u) x, gradient ψ x⟫ ∂p.meas := by
        refine integral_congr_ae ?_
        filter_upwards [hKL, hψ.coeFn_field p] with x h3 h4
        rw [h3, h4]
      rw [h2, h5, hU.integral_mul_divF b hψ.1 hψ.2 ((contDiff_avg hG huL).of_le (by exact WithTop.coe_le_coe.2 le_top))]
      ring
    have h2 : A (hφ.field p) = (-ε.1) • K := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
    rw [h2]
    have h3 : ((-ε.1) • K).toLp = (-ε.1) • K.toLp := rfl
    rw [h3]
    filter_upwards [Lp.coeFn_smul (-ε.1) K.toLp, hKL] with x h4 h5
    rw [h4, Pi.smul_apply, h5]

end SGF.Lin

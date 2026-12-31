module
public import SinkhornGradientFlow.Linear.Operators
public import SinkhornGradientFlow.Linear.Construction
public import SinkhornGradientFlow.Linear.Semigroup

/-! # Compactness and sign of the linearized operator in the form of the text

The decomposition `∇P(I-P²)⁻¹ f_H = ∇P f_H + ∇P (I-P²)⁻¹ P (P f_H)` on all of `𝒢_p` (l. 5219–5224), and (lin:sign), l. 5225–5232. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {A : GradientFields p →L[ℝ] GradientFields p}

/-- the solution of `u - P² u = f_φ` as an element of `L²(p)` -/
theorem IsLinearization.exists_solution_Lp (hA : IsLinearization ε p U A) (hU : IsPotential m L p U) {f g : V → ℝ} (hfg : IsDualPair ε p p f g)
    {P : Lp ℝ 2 p.meas →L[ℝ] Lp ℝ 2 p.meas} (hP : ∀ u, P u =ᵐ[p.meas] rowAverage ε p g u) {φ : V → ℝ} (hφ : IsTest φ) :
    ∃ u F : Lp ℝ 2 p.meas, ∫ x, u x ∂p.meas = 0 ∧ F =ᵐ[p.meas] score U (gradient φ) ∧ u - P (P u) = F ∧
      (A (hφ.field p)).toLp =ᵐ[p.meas] fun x => -ε.1 • gradient (rowAverage ε p g u) x := by
  obtain ⟨u, h1, h2, h3, h4⟩ := hA φ hφ
  have hs := memLp_score hU (contDiff_gradient hφ.1) (hasCompactSupport_gradient hφ.2)
  have hr : ∀ v, rowAverage ε p g v = avg ε p v := fun v => rowAverage_eq_avg hfg v
  refine ⟨h1.toLp, hs.toLp, (integral_congr_ae h1.coeFn_toLp).trans h2, hs.coeFn_toLp, ?_, ?_⟩
  · refine Lp.ext ?_
    have e1 : P h1.toLp =ᵐ[p.meas] avg ε p u := (hP _).trans (by rw [hr, avg_congr h1.coeFn_toLp])
    filter_upwards [Lp.coeFn_sub h1.toLp (P (P h1.toLp)), h1.coeFn_toLp, hs.coeFn_toLp, hP (P h1.toLp), h3] with x x1 x2 x3 x4 x5
    rw [x1, Pi.sub_apply, x2, x3, x4, hr, avg_congr e1, x5]
  · rw [hr, avg_congr h1.coeFn_toLp]; exact h4

/-- the inequality `λ / (1 - λ²) ≥ λ²` for a nonnegative self-adjoint contraction, without the spectral theorem -/
theorem norm_sq_le_inner_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {P : E →L[ℝ] E} (hs : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (hp : ∀ u, 0 ≤ ⟪u, P u⟫) (hn : ∀ u, ‖P u‖ ≤ ‖u‖) (u : E) : ‖P (u - P (P u))‖ ^ 2 ≤ ⟪u - P (P u), P u⟫ := by
  have h1 : ∀ x, ‖P x‖ ^ 2 ≤ ⟪x, P x⟫ := fun x => by
    have h2 := norm_apply_sq_le_of_nonpos (A := -P) (fun x y => by simp [hs]) (fun x => by simp [real_inner_comm, hp]) x
    have h3 : ‖-P‖ ≤ 1 := by rw [norm_neg]; exact P.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact hn x
    rw [neg_apply, norm_neg, inner_neg_left, neg_neg, real_inner_comm] at h2
    exact h2.trans (mul_le_of_le_one_left (hp x) h3)
  set F := u - P (P u) with hF
  have e1 : P u = P F + P (P (P u)) := by rw [hF, map_sub]; abel
  have e2 : ⟪F, P (P (P u))⟫ = ⟪P u, P (P u)⟫ - ⟪P (P u), P (P (P u))⟫ := by rw [hF, inner_sub_left, ← hs u]
  have h4 : ⟪P (P u), P (P (P u))⟫ ≤ ⟪P u, P (P u)⟫ := by
    refine (real_inner_le_norm _ _).trans (le_trans ?_ (h1 (P u)))
    rw [sq]; exact mul_le_mul_of_nonneg_left (hn _) (norm_nonneg _)
  rw [e1, inner_add_right, e2]
  linarith [h1 F]

/-- **(lin:sign)**, the pairing for test gradients: `-⟨∇ψ, A ∇φ⟩ = ε ⟨f_ψ, P (I-P²)⁻¹ f_φ⟩` -/
theorem lin_sign_test (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) {f g : V → ℝ} (hfg : IsDualPair ε p p f g)
    {φ ψ : V → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    ∃ u : V → ℝ, MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧
      (∀ᵐ x ∂p.meas, u x - rowAverage ε p g (rowAverage ε p g u) x = score U (gradient φ) x) ∧
      -⟪hψ.field p, A (hφ.field p)⟫ = ε.1 * ∫ x, score U (gradient ψ) x * rowAverage ε p g u x ∂p.meas := by
  obtain ⟨u, h1, h2, h3, h4⟩ := hA φ hφ
  have hr : ∀ v, rowAverage ε p g v = avg ε p v := fun v => rowAverage_eq_avg hfg v
  have hG := hU.isStronglyLogConcave.hasGaussianMoment hm
  refine ⟨u, h1, h2, by simpa only [hr] using h3, ?_⟩
  have h5 := integral_mul_score hU (contDiff_gradient hψ.1) (hasCompactSupport_gradient hψ.2)
    ((contDiff_avg (ε := ε) hG h1).of_le (by exact WithTop.coe_le_coe.2 le_top))
  simp only [hr, mul_comm (score U (gradient ψ) _)]
  rw [h5, inner_eq_integral, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h4, hψ.coeFn_field p] with x x1 x2
  rw [x1, x2, real_inner_smul_right, neg_mul, neg_neg, real_inner_comm, ← inner_gradient, real_inner_comm]

/-- **compactness and sign of the linearized operator** (l. 5216–5232). `Q` is the extension of `H ↦ P f_H` to `𝒢_p` given by (linpf),
`R` that of `H ↦ ∇ P f_H`, and `D = ∇P`. -/
theorem linearized_operator_decomposition (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) (hU : IsPotential m L p U)
    (hA : IsLinearization ε p U A) {f g : V → ℝ} (hfg : IsDualPair ε p p f g) :
    ∃ (P : Lp ℝ 2 p.meas →L[ℝ] Lp ℝ 2 p.meas) (D : Lp ℝ 2 p.meas →L[ℝ] Lp V 2 p.meas) (Q : Lp V 2 p.meas →L[ℝ] Lp ℝ 2 p.meas)
      (R : Lp V 2 p.meas →L[ℝ] Lp V 2 p.meas),
      IsHilbertSchmidt P ∧ IsHilbertSchmidt D ∧ IsHilbertSchmidt Q ∧ IsHilbertSchmidt R ∧ IsHilbertSchmidt A ∧
      (∀ u, P u =ᵐ[p.meas] rowAverage ε p g u) ∧ (∀ u, D u =ᵐ[p.meas] gradient (rowAverage ε p g u)) ∧
      (∀ h, Q h =ᵐ[p.meas] fun x => (ε.1)⁻¹ * ∫ y, ⟪h y, x - condMean ε p p y⟫ ∂(rowLaw ε p g x)) ∧
      (∀ (φ : V → ℝ) (hφ : IsTest φ), Q (hφ.field p).toLp =ᵐ[p.meas] rowAverage ε p g (score U (gradient φ)) ∧
        R (hφ.field p).toLp =ᵐ[p.meas] gradient (rowAverage ε p g (score U (gradient φ)))) ∧
      (∀ H : GradientFields p, ∃ w : Lp ℝ 2 p.meas, ∫ x, w x ∂p.meas = 0 ∧ w - P (P w) = Q H.toLp ∧ (A H).toLp = (-ε.1) • (R H.toLp + D (P w))) ∧
      ∀ H : GradientFields p, ε.1 * ‖Q H.toLp‖ ^ 2 ≤ -⟪H, A H⟫ := by
  have hε := ε.2
  obtain ⟨P, hP, hPs, hPp, hPn, hPi, hP0, hP1, hPh⟩ := exists_conditionalExpectation hm hmL hp hfg
  obtain ⟨D, Q, R, hDh, hQh, hRh, hD, hQ, -, hQR⟩ := exists_hilbertSchmidt_derivatives hm hmL hp hU hfg
  have hG := hU.isStronglyLogConcave.hasGaussianMoment hm
  have hr : ∀ v, rowAverage ε p g v = avg ε p v := fun v => rowAverage_eq_avg hfg v
  have hT : ∀ (φ : V → ℝ) (hφ : IsTest φ), Q (hφ.field p).toLp =ᵐ[p.meas] rowAverage ε p g (score U (gradient φ)) ∧
      R (hφ.field p).toLp =ᵐ[p.meas] gradient (rowAverage ε p g (score U (gradient φ))) := fun φ hφ =>
    hQR _ _ (contDiff_gradient hφ.1) (hasCompactSupport_gradient hφ.2) (hφ.coeFn_field p)
  -- the inverse on functions of mean zero
  set P₀ := P ∘L cen p with hP₀
  have hP₀n : ‖P₀‖ < 1 := by
    refine (P₀.opNorm_le_bound (by positivity) fun u => ?_).trans_lt hP1
    exact (hP0 _ (integral_cen u)).trans (mul_le_mul_of_nonneg_left (norm_cen_le u) (by positivity))
  obtain ⟨T, hT1, hT2⟩ := exists_inverse_one_sub_sq hP₀n
  have h0 : ∀ u, ∫ x, u x ∂p.meas = 0 → P₀ u = P u := fun u hu => by rw [hP₀, ContinuousLinearMap.comp_apply, cen_of_integral_eq_zero hu]
  have hi : ∀ u, ∫ x, u x ∂p.meas = 0 → ∫ x, P u x ∂p.meas = 0 := fun u hu => (hPi u).trans hu
  have hi₀ : ∀ u, ∫ x, P₀ u x ∂p.meas = 0 := fun u => (hPi _).trans (integral_cen u)
  let J : GradientFields p →L[ℝ] Lp V 2 p.meas := (gradientSpace p).subtypeL
  have hJ : ∀ H, J H = H.toLp := fun H => rfl
  -- test gradients
  have key : ∀ (φ : V → ℝ) (hφ : IsTest φ), ∃ u F : Lp ℝ 2 p.meas, u - P (P u) = F ∧ Q (hφ.field p).toLp = P F ∧ T (P F) = P u ∧
      J (A (hφ.field p)) = (-ε.1) • D u ∧ R (hφ.field p).toLp = D F ∧ F =ᵐ[p.meas] score U (gradient φ) := fun φ hφ => by
    obtain ⟨u, F, u1, u2, u3, u4⟩ := hA.exists_solution_Lp hU hfg hP hφ
    refine ⟨u, F, u3, ?_, ?_, ?_, ?_, u2⟩
    · refine Lp.ext ((hT φ hφ).1.trans ((hP F).trans ?_).symm)
      rw [hr, hr, avg_congr u2]
    · have h2 := hT2 (P u)
      rwa [h0 _ (hi u u1), h0 _ (hi _ (hi u u1)), ← map_sub, u3] at h2
    · refine Lp.ext (u4.trans ?_)
      filter_upwards [Lp.coeFn_smul (-ε.1) (D u), hD u] with x x1 x2
      rw [x1, Pi.smul_apply, x2]
    · refine Lp.ext ((hT φ hφ).2.trans ((hD F).trans ?_).symm)
      rw [hr, hr, avg_congr u2]
  -- the decomposition as an identity of operators
  have hdec : ∀ H : GradientFields p, J (A H) = (-ε.1) • (R (J H) + D (P (T (Q (J H))))) := fun H => by
    let Φ : GradientFields p →L[ℝ] Lp V 2 p.meas := J ∘L A - (-ε.1) • ((R + D ∘L P ∘L T ∘L Q) ∘L J)
    have hΦ : ∀ (φ : V → ℝ) (hφ : IsTest φ), Φ (hφ.field p) = 0 := fun φ hφ => by
      obtain ⟨u, F, u1, u2, u3, u4, u5, -⟩ := key φ hφ
      change J (A (hφ.field p)) - (-ε.1) • (R (J (hφ.field p)) + D (P (T (Q (J (hφ.field p)))))) = 0
      rw [hJ (hφ.field p), u2, u3, u4, u5, ← map_add, ← u1, sub_add_cancel, sub_self]
    have h1 : Φ H = 0 := by
      refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
      obtain ⟨φ, hφ, hn⟩ := exists_test_near H (div_pos hη (by positivity : 0 < ‖Φ‖ + 1))
      have h2 : Φ H = Φ (H - hφ.field p) := by rw [map_sub, hΦ, sub_zero]
      rw [h2, zero_add]
      refine (Φ.le_opNorm _).trans ?_
      have h3 := mul_le_mul_of_nonneg_left hn.le (by positivity : 0 ≤ ‖Φ‖ + 1)
      rw [mul_div_cancel₀ _ (by positivity)] at h3
      nlinarith [norm_nonneg (H - hφ.field p)]
    exact sub_eq_zero.1 h1
  have hAh : IsHilbertSchmidt A := by
    have h1 : IsHilbertSchmidt (J ∘L A) := by
      have e : J ∘L A = ((-ε.1) • ContinuousLinearMap.id ℝ _) ∘L ((R + (D ∘L (P ∘L T ∘L Q))) ∘L J) := ContinuousLinearMap.ext hdec
      rw [e]
      exact ((hRh.add (hDh.comp_right _)).comp_right _).comp_left _
    obtain ⟨w, b, h2⟩ := h1
    refine ⟨w, b, ?_⟩
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def] at h2 ⊢
    exact h2
  refine ⟨P, D, Q, R, hPh, hDh, hQh, hRh, hAh, hP, hD, hQ, hT, fun H => ?_, fun H => ?_⟩
  · have h1 := hT1 (Q H.toLp)
    have h2 : ∫ x, Q H.toLp x ∂p.meas = 0 := by
      rw [← inner_oneL]
      let Ψ : GradientFields p →L[ℝ] ℝ := (innerSL ℝ (oneL p)) ∘L Q ∘L J
      have hΨ : ∀ (φ : V → ℝ) (hφ : IsTest φ), Ψ (hφ.field p) = 0 := fun φ hφ => by
        obtain ⟨u, F, u1, u2, u3, u4, u5, u6⟩ := key φ hφ
        change ⟪oneL p, Q (hφ.field p).toLp⟫ = 0
        rw [u2, inner_oneL, hPi, integral_congr_ae u6, integral_score hU (contDiff_gradient hφ.1) (hasCompactSupport_gradient hφ.2)]
      change Ψ H = 0
      refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_)
      obtain ⟨φ, hφ, hn⟩ := exists_test_near H (div_pos hη (by positivity : 0 < ‖Ψ‖ + 1))
      have h2 : Ψ H = Ψ (H - hφ.field p) := by rw [map_sub, hΨ, sub_zero]
      rw [h2, zero_add]
      refine (Ψ.le_opNorm _).trans ?_
      have h3 := mul_le_mul_of_nonneg_left hn.le (by positivity : 0 ≤ ‖Ψ‖ + 1)
      rw [mul_div_cancel₀ _ (by positivity)] at h3
      nlinarith [norm_nonneg (H - hφ.field p)]
    set w := T (Q H.toLp) with hw
    have h3 : ∫ x, w x ∂p.meas = 0 := by
      have e : w = Q H.toLp + P₀ (P₀ w) := sub_eq_iff_eq_add.1 h1
      rw [← inner_oneL, e, inner_add_right, inner_oneL, inner_oneL, h2, hi₀, add_zero]
    rw [h0 _ (hi₀ w), h0 _ h3] at h1
    exact ⟨w, h3, h1, hdec H⟩
  · -- the inequality, first for test gradients
    have hq : ∀ (φ : V → ℝ) (hφ : IsTest φ), ε.1 * ‖Q (J (hφ.field p))‖ ^ 2 ≤ -⟪hφ.field p, A (hφ.field p)⟫ := fun φ hφ => by
      obtain ⟨u, F, u1, u2, u3, u4, u5, u6⟩ := key φ hφ
      have h1 := norm_sq_le_inner_resolvent hPs hPp hPn u
      rw [u1] at h1
      have h2 : -⟪hφ.field p, A (hφ.field p)⟫ = ε.1 * ⟪F, P u⟫ := by
        have e1 : ⟪hφ.field p, A (hφ.field p)⟫ = ⟪(hφ.field p).toLp, J (A (hφ.field p))⟫ := rfl
        rw [e1, u4, real_inner_smul_right, neg_mul, neg_neg, L2.inner_def, inner_Lp_eq]
        congr 1
        have h5 := integral_mul_score hU (contDiff_gradient hφ.1) (hasCompactSupport_gradient hφ.2)
          ((contDiff_avg (ε := ε) hG (Lp.memLp u)).of_le (by exact WithTop.coe_le_coe.2 le_top))
        have h6 : ∫ x, F x * P u x ∂p.meas = ∫ x, avg ε p u x * score U (gradient φ) x ∂p.meas := by
          refine integral_congr_ae ?_
          filter_upwards [u6, hP u] with x x1 x2
          rw [x1, x2, hr, mul_comm]
        rw [h6, h5]
        refine integral_congr_ae ?_
        filter_upwards [hφ.coeFn_field p, hD u] with x x1 x2
        rw [x1, x2, hr, inner_gradient]
      rw [h2, hJ, u2]
      exact mul_le_mul_of_nonneg_left h1 hε.le
    have c1 : Continuous fun H : GradientFields p => ε.1 * ‖Q (J H)‖ ^ 2 := by fun_prop
    have c2 : Continuous fun H : GradientFields p => -⟪H, A H⟫ := by fun_prop
    have hcl : IsClosed {H : GradientFields p | ε.1 * ‖Q (J H)‖ ^ 2 ≤ -⟪H, A H⟫} := isClosed_le c1 c2
    have hsub : {H | ∃ (φ : V → ℝ) (hφ : IsTest φ), H = hφ.field p} ⊆ {H : GradientFields p | ε.1 * ‖Q (J H)‖ ^ 2 ≤ -⟪H, A H⟫} := by
      rintro _ ⟨φ, hφ, rfl⟩; exact hq φ hφ
    refine hcl.closure_subset_iff.2 hsub (Metric.mem_closure_iff.2 fun η hη => ?_)
    obtain ⟨φ, hφ, hn⟩ := exists_test_near H hη
    exact ⟨_, ⟨φ, hφ, rfl⟩, by rw [dist_eq_norm]; exact hn⟩

end SGF.Lin

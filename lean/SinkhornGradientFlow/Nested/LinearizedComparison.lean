module
public import SinkhornGradientFlow.Linear.Dynamics
public import SinkhornGradientFlow.Linear.DirectionalLimit
public import SinkhornGradientFlow.Linear.TestGradients
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # l. 5479–5498: the projected paths, the residual and the comparison with the characteristics -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
section abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- a one-sided bound with a residual, for two curves of which only the second fails to solve the equation; constant bound `r` on the residual -/
theorem norm_sub_le_of_residual {X Z X' Z' : ℝ → E} {T K : ℝ} (hK : 0 ≤ K) {r : ℝ → ℝ} (hr : ContinuousOn r (Icc 0 T))
    (hr0 : ∀ t ∈ Icc 0 T, 0 ≤ r t)
    (hX : ContinuousOn X (Icc 0 T)) (hZ : ContinuousOn Z (Icc 0 T)) (dX : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X' t) (Ici t) t)
    (dZ : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (h : ∀ t ∈ Ico 0 T, ⟪X t - Z t, X' t - Z' t⟫ ≤ K * ‖X t - Z t‖ ^ 2 + r t * ‖X t - Z t‖) :
    ∀ t ∈ Icc 0 T, ‖X t - Z t‖ ≤ Real.exp (K * T) * (‖X 0 - Z 0‖ + ∫ s in (0 : ℝ)..T, r s) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hri : ∀ x ∈ Icc 0 T, IntervalIntegrable r volume 0 x := fun x hx =>
    (hr.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hrm : ∀ x ∈ Icc 0 T, 0 ≤ ∫ s in (0 : ℝ)..x, r s := fun x hx =>
    intervalIntegral.integral_nonneg hx.1 fun u hu => hr0 u ⟨hu.1, hu.2.trans hx.2⟩
  have key : ∀ η : ℝ, 0 < η → ‖X t - Z t‖ ≤ Real.exp (K * T) * (‖X 0 - Z 0‖ + ∫ s in (0 : ℝ)..T, r s) + η * (Real.exp (K * T) * (T + 2)) := by
    intro η hη
    set N : ℝ → ℝ := fun x => ‖X x - Z x‖ ^ 2 + η ^ 2 with hN
    have hN0 : ∀ x, 0 < N x := fun x => by positivity
    have hsq : ∀ x, √(N x) ^ 2 = N x := fun x => Real.sq_sqrt (hN0 x).le
    have hNl : ∀ x, ‖X x - Z x‖ ≤ √(N x) := fun x => Real.le_sqrt_of_sq_le (by rw [hN]; nlinarith)
    have h1 := image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => √(N x))
      (f' := fun x => 2 * ⟪X x - Z x, X' x - Z' x⟫ / (2 * √(N x))) (a := 0) (b := T)
      (B := fun x => Real.exp (K * x) * (√(N 0) + (∫ s in (0 : ℝ)..x, r s) + η * x))
      (B' := fun x => Real.exp (K * x) * K * (√(N 0) + (∫ s in (0 : ℝ)..x, r s) + η * x) + Real.exp (K * x) * (r x + η))
      (((hX.sub hZ).norm.pow 2).add_const _).sqrt (fun x hx => ?_) (by simp) ?_ (fun x hx => ?_) (fun x hx hfB => ?_) ht
    · have h2 : √(N 0) ≤ ‖X 0 - Z 0‖ + η := by
        rw [Real.sqrt_le_left (by positivity)]
        simp only [hN]; nlinarith [norm_nonneg (X 0 - Z 0)]
      have h3 : ∫ s in (0 : ℝ)..t, r s ≤ ∫ s in (0 : ℝ)..T, r s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hri t ht) ((hri t ht).symm.trans (hri T ⟨hT, le_rfl⟩))]
        have := intervalIntegral.integral_nonneg (μ := volume) (f := r) ht.2 fun u hu => hr0 u ⟨ht.1.trans hu.1, hu.2⟩
        linarith
      have h4 : η * t ≤ η * T := mul_le_mul_of_nonneg_left ht.2 hη.le
      refine (hNl t).trans (h1.trans ?_)
      have h5 : Real.exp (K * t) ≤ Real.exp (K * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK)
      calc _ ≤ Real.exp (K * T) * (‖X 0 - Z 0‖ + η + (∫ s in (0 : ℝ)..T, r s) + η * T) := by
            refine mul_le_mul h5 (by linarith) ?_ (Real.exp_pos _).le
            have := hrm t ht
            have := ht.1
            positivity
        _ ≤ _ := by nlinarith [Real.exp_pos (K * T), mul_pos hη (Real.exp_pos (K * T))]
    · exact (((dX x hx).sub (dZ x hx)).norm_sq.add_const _).sqrt (hN0 x).ne'
    · refine ContinuousOn.mul (by fun_prop) ((continuousOn_const.add ?_).add (by fun_prop))
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := r) (a := 0) (b := T)
        (by rw [uIcc_of_le hT]; exact hr.integrableOn_Icc)
      rwa [uIcc_of_le hT] at this
    · have d1 : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, r s) (r x) (Ici x) x := by
        have hc : ContinuousWithinAt r (Ioi x) x :=
          (hr x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ioo_mem_nhdsGT hx.2) fun u (hu : u ∈ Ioo x T) => ⟨hx.1.trans hu.1.le, hu.2.le⟩)
        exact intervalIntegral.integral_hasDerivWithinAt_right (hri x ⟨hx.1, hx.2.le⟩)
          ⟨Ioo x T, Ioo_mem_nhdsGT hx.2, (hr.mono fun u (hu : u ∈ Ioo x T) => ⟨hx.1.trans hu.1.le, hu.2.le⟩).aestronglyMeasurable measurableSet_Ioo⟩ hc
      have d2 : HasDerivAt (fun u : ℝ => Real.exp (K * u)) (Real.exp (K * x) * K) x := by
        simpa using ((hasDerivAt_id x).const_mul K).exp
      have d3 : HasDerivAt (fun u : ℝ => η * u) η x := by simpa using (hasDerivAt_id x).const_mul η
      exact d2.hasDerivWithinAt.mul ((d1.const_add _).add d3.hasDerivWithinAt)
    · have hs : 0 < √(N x) := Real.sqrt_pos.2 (hN0 x)
      have h2 := h x hx
      have h3 := hr0 x ⟨hx.1, hx.2.le⟩
      have h4 : 2 * ⟪X x - Z x, X' x - Z' x⟫ / (2 * √(N x)) ≤ K * √(N x) + r x := by
        rw [mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ hs]
        have a1 : ‖X x - Z x‖ ^ 2 ≤ √(N x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hNl x) 2
        have a2 := mul_le_mul_of_nonneg_left a1 hK
        have a3 := mul_le_mul_of_nonneg_left (hNl x) h3
        nlinarith
      refine h4.trans_lt ?_
      have h5 : 1 ≤ Real.exp (K * x) := Real.one_le_exp (mul_nonneg hK hx.1)
      rw [show Real.exp (K * x) * K * (√(N 0) + (∫ s in (0 : ℝ)..x, r s) + η * x) = K * √(N x) by rw [hfB]; ring]
      nlinarith
  have hC : 0 < Real.exp (K * T) * (T + 2) := by positivity
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  have := key (θ / (Real.exp (K * T) * (T + 2))) (by positivity)
  rwa [div_mul_cancel₀ _ hC.ne'] at this

/-- orthogonal projections onto increasing subspaces with dense union converge uniformly on compact sets -/
theorem exists_starProjection_near {S : ℕ → Submodule ℝ E} [∀ n, (S n).HasOrthogonalProjection] (hS : Monotone S)
    (hd : ⊤ ≤ (⨆ n, S n).topologicalClosure) {𝒦 : Set E} (hc : IsCompact 𝒦) {η : ℝ} (hη : 0 < η) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ 𝒦, ‖(S n).starProjection x - x‖ ≤ η := by
  obtain ⟨s, -, hs, hcov⟩ := hc.finite_cover_balls (by positivity : 0 < η / 3)
  have h1 : ∀ᶠ n in atTop, ∀ y ∈ s, ‖(S n).starProjection y - y‖ < η / 3 :=
    (Filter.eventually_all_finite hs).2 fun y _ => by
      have h2 := (Submodule.starProjection_tendsto_self S hS y hd).sub_const y
      rw [sub_self] at h2
      simpa using (h2.norm).eventually (gt_mem_nhds (by rw [norm_zero]; positivity : ‖(0 : E)‖ < η / 3))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨N, fun n hn x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have h3 := hN n hn y hy
  have h4 : ‖(S n).starProjection (x - y)‖ ≤ ‖x - y‖ := (S n).norm_starProjection_apply_le _
  have : (S n).starProjection x - x = (S n).starProjection (x - y) + ((S n).starProjection y - y) - (x - y) := by rw [map_sub]; abel
  rw [this]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  linarith
end abstract

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ} {A : GradientFields p →L[ℝ] GradientFields p}

/-- **l. 5479–5480**: increasing finite spans of test gradients with dense union in `𝒢_p` -/
theorem exists_test_spans (p : PTwo V) : ∃ (φ : ℕ → V → ℝ) (hφ : ∀ k, IsTest (φ k)),
    Monotone (fun n => Submodule.span ℝ ((fun k => (hφ k).field p) '' Iio n)) ∧
      (∀ n, FiniteDimensional ℝ (Submodule.span ℝ ((fun k => (hφ k).field p) '' Iio n))) ∧
      ⊤ ≤ (⨆ n, Submodule.span ℝ ((fun k => (hφ k).field p) '' Iio n)).topologicalClosure := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have h1 : SecondCountableTopology (Lp V 2 p.meas) := inferInstance
  have h2 : SecondCountableTopology (GradientFields p) := inferInstanceAs (SecondCountableTopology (gradientSpace p))
  have h3 : Nonempty {J : GradientFields p // ∃ (φ : V → ℝ) (hφ : IsTest φ), hφ.field p = J} :=
    ⟨⟨_, fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero⟩, rfl⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq {J : GradientFields p // ∃ (φ : V → ℝ) (hφ : IsTest φ), hφ.field p = J}
  choose φ hφ hφu using fun k => (u k).2
  refine ⟨φ, hφ, fun a b hab => Submodule.span_mono (image_mono (Iio_subset_Iio hab)), fun n => ?_, fun J _ => ?_⟩
  · exact FiniteDimensional.span_of_finite ℝ ((finite_Iio n).image _)
  · refine Metric.mem_closure_iff.2 fun η hη => ?_
    obtain ⟨ψ, hψ, h4⟩ := exists_test_near J (half_pos hη)
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 hu ⟨hψ.field p, ψ, hψ, rfl⟩ (η / 2) (half_pos hη)
    refine ⟨(hφ k).field p, Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩), ?_⟩
    rw [Subtype.dist_eq, ← hφu k] at hk
    rw [← dist_eq_norm] at h4
    exact (dist_triangle _ _ _).trans_lt (by dsimp only at hk; linarith)

/-- **l. 5479–5481**: the projected paths `H_n(t)` and their derivatives converge uniformly on `[0,T]` -/
theorem projected_paths {S : ℕ → Submodule ℝ (GradientFields p)} [∀ n, FiniteDimensional ℝ (S n)] (hS : Monotone S)
    (hd : ⊤ ≤ (⨆ n, S n).topologicalClosure) (A : GradientFields p →L[ℝ] GradientFields p) (H : GradientFields p) (T : ℝ) :
    (∀ n t, HasDerivAt (fun s : ℝ => (S n).starProjection (NormedSpace.exp (s • A) H)) ((S n).starProjection (A (NormedSpace.exp (t • A) H))) t) ∧
      TendstoUniformlyOn (fun n (t : ℝ) => (S n).starProjection (NormedSpace.exp (t • A) H)) (fun t => NormedSpace.exp (t • A) H) atTop (Icc 0 T) ∧
      TendstoUniformlyOn (fun n (t : ℝ) => (S n).starProjection (A (NormedSpace.exp (t • A) H))) (fun t => A (NormedSpace.exp (t • A) H)) atTop
        (Icc 0 T) ∧
      TendstoUniformlyOn (fun n (t : ℝ) => (S n).starProjection (A (NormedSpace.exp (t • A) H)) - A ((S n).starProjection (NormedSpace.exp (t • A) H)))
        (fun _ => 0) atTop (Icc 0 T) := by
  have hcont : Continuous fun t : ℝ => NormedSpace.exp (t • A) H :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_apply A H t).continuousAt
  have key : ∀ γ : ℝ → GradientFields p, Continuous γ → ∀ η > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, ‖(S n).starProjection (γ t) - γ t‖ ≤ η := fun γ hγ η hη => by
    obtain ⟨N, hN⟩ := exists_starProjection_near hS hd ((isCompact_Icc (a := (0 : ℝ)) (b := T)).image hγ) hη
    exact ⟨N, fun n hn t ht => hN n hn _ (mem_image_of_mem _ ht)⟩
  have u : ∀ γ : ℝ → GradientFields p, Continuous γ → TendstoUniformlyOn (fun n t => (S n).starProjection (γ t)) γ atTop (Icc 0 T) := fun γ hγ =>
    Metric.tendstoUniformlyOn_iff.2 fun η hη => by
      obtain ⟨N, hN⟩ := key γ hγ (η / 2) (half_pos hη)
      filter_upwards [eventually_ge_atTop N] with n hn t ht
      rw [dist_comm, dist_eq_norm]; linarith [hN n hn t ht]
  refine ⟨fun n t => (S n).starProjection.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_apply A H t), u _ hcont, u _ (A.continuous.comp hcont), ?_⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
  obtain ⟨N, hN⟩ := key _ hcont (η / (2 * (‖A‖ + 1))) (by positivity)
  obtain ⟨N', hN'⟩ := key _ (A.continuous.comp hcont) (η / 4) (by positivity)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N'] with n hn hn' t ht
  have h1 := A.le_opNorm ((S n).starProjection (NormedSpace.exp (t • A) H) - NormedSpace.exp (t • A) H)
  have h2 : ‖A‖ * ‖(S n).starProjection (NormedSpace.exp (t • A) H) - NormedSpace.exp (t • A) H‖ ≤ η / 2 := by
    refine (mul_le_mul_of_nonneg_left (hN n hn t ht) (norm_nonneg A)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg A]
  have h3 := hN' n hn' t ht
  simp only [Function.comp_apply] at h3
  rw [dist_eq_norm, zero_sub, norm_neg]
  rw [show (S n).starProjection (A (NormedSpace.exp (t • A) H)) - A ((S n).starProjection (NormedSpace.exp (t • A) H)) =
    ((S n).starProjection (A (NormedSpace.exp (t • A) H)) - A (NormedSpace.exp (t • A) H)) -
      A ((S n).starProjection (NormedSpace.exp (t • A) H) - NormedSpace.exp (t • A) H) by rw [map_sub]; abel]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith

/-- **l. 5482–5486**: the residual of `Z_t = G + δ K(t)(G)` for a path `K` in `𝒢_p`; in the text `K = H_n` -/
theorem residual_le (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) {T : ℝ} {K K' : ℝ → GradientFields p}
    (hK : ∀ t ∈ Icc 0 T, HasDerivWithinAt K (K' t) (Icc 0 T) t) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : Lp V 2 P), lawOf G = p →
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => G + δ • compL (K t).toLp G) (δ • compL (K' t).toLp G) (Icc 0 T) t ∧
        ‖δ • compL (K' t).toLp G - drift ε p (G + δ • compL (K t).toLp G)‖ ≤ |δ| * ‖K' t - A (K t)‖ + η * |δ| := by
  obtain ⟨δ₀, h0, D⟩ := exists_drift_expansion_compact hm hU hA (isCompact_Icc.image_of_continuousOn fun t ht => (hK t ht).continuousWithinAt) hη
  refine ⟨δ₀, h0, fun δ hδ {Ω} _ {P} _ G hG t ht => ?_⟩
  obtain ⟨E, hE⟩ := exists_evalL hG
  simp only [← hE]
  refine ⟨((E.hasFDerivAt.comp_hasDerivWithinAt t (hK t ht)).const_smul δ).const_add G, ?_⟩
  have h1 := D δ hδ (K t) (mem_image_of_mem _ ht) G (G + δ • E (K t)) hG
  simp only [← hE, sub_self, norm_zero, mul_zero, zero_add] at h1
  have h2 : ‖δ • E (K' t) - δ • E (A (K t))‖ ≤ |δ| * ‖K' t - A (K t)‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, hE, hE]
    exact mul_le_mul_of_nonneg_left (norm_compL_toLp_sub_le hG _ _) (abs_nonneg _)
  rw [show δ • E (K' t) - drift ε p (G + δ • E (K t)) = (δ • E (K' t) - δ • E (A (K t))) - (drift ε p (G + δ • E (K t)) - δ • E (A (K t))) by abel]
  exact (norm_sub_le _ _).trans (add_le_add h2 h1)

/-- **l. 5487–5491**: comparison of a characteristic curve with a `C¹` curve -/
theorem norm_curve_sub_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : 0 < m) (hp : IsStronglyLogConcave m p)
    {X Z Z' : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve (fun _ => ε) p X) {T : ℝ}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (Z' t) (Icc 0 T) t) (hZ' : ContinuousOn Z' (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ‖X t - Z t‖ ≤ Real.exp (T / (m * ε.1)) * (‖X 0 - Z 0‖ + (∫ s in (0 : ℝ)..T, (‖Z' s - drift ε p (Z s)‖))) := by
  intro t ht
  have hε := ε.2
  have hZc : ContinuousOn Z (Icc 0 T) := fun s hs => (hZ s hs).continuousWithinAt
  have hd : Continuous fun Y : Lp V 2 P => drift ε p Y := (continuous_uncurry_drift (P := P) (ε := fun _ => ε) continuous_const p).comp (Continuous.prodMk_right (0 : ℝ))
  have h := norm_sub_le_of_residual (K := (m * ε.1)⁻¹) (r := fun s => ‖Z' s - drift ε p (Z s)‖) (by positivity)
    (hZ'.sub (hd.comp_continuousOn hZc)).norm (fun s _ => norm_nonneg _) (hX.continuousOn.mono Icc_subset_Ici_self) hZc
    (X' := fun s => drift ε p (X s)) (Z' := Z') (fun s hs => (hX.hasDerivWithinAt continuous_const hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s hs => (hZ s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) (fun s hs => ?_) t ht
  · rwa [mul_comm (m * ε.1)⁻¹ T, ← div_eq_mul_inv] at h
  · have h1 := inner_sub_drift_sub_le ε hm hp (X s) (Z s)
    have h2 := real_inner_le_norm (X s - Z s) (drift ε p (Z s) - Z' s)
    rw [norm_sub_rev (drift ε p (Z s))] at h2
    rw [show drift ε p (X s) - Z' s = (drift ε p (X s) - drift ε p (Z s)) + (drift ε p (Z s) - Z' s) by abel, inner_add_right]
    linarith

/-- **l. 5493–5498**: the estimate of the upper limit, with bounds `a` and `c` in place of the two suprema; in the text `K = H_n` -/
theorem characteristic_limsup_bound (hm : 0 < m) (hU : IsPotential m L p U) (hA : IsLinearization ε p U A) (H : GradientFields p) {T : ℝ}
    (hT : 0 ≤ T) {K K' : ℝ → GradientFields p} (hK : ∀ t ∈ Icc 0 T, HasDerivWithinAt K (K' t) (Icc 0 T) t) (hK' : ContinuousOn K' (Icc 0 T))
    {a c : ℝ} (ha : ∀ t ∈ Icc 0 T, ‖K t - NormedSpace.exp (t • A) H‖ ≤ a) (hc : ∀ t ∈ Icc 0 T, ‖K' t - A (K t)‖ ≤ c) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → δ ≠ 0 → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : Lp V 2 P), lawOf G = p →
      ∀ X : ℝ → Lp V 2 P, IsCharacteristicCurve (fun _ => ε) p X → X 0 = G + δ • compL H.toLp G → ∀ t ∈ Icc 0 T,
        ‖δ⁻¹ • (X t - G) - compL (NormedSpace.exp (t • A) H).toLp G‖ ≤ a + Real.exp (T / (m * ε.1)) * (‖H - K 0‖ + T * c) + η := by
  set M := Real.exp (T / (m * ε.1)) with hM
  have hM0 : 0 < M := Real.exp_pos _
  obtain ⟨δ₀, h0, D⟩ := residual_le hm hU hA hK (η := η / (M * T + 1)) (by positivity)
  refine ⟨δ₀, h0, fun δ hδ hδ0 {Ω} _ {P} _ G hG X hX hX0 t ht => ?_⟩
  obtain ⟨E, hE⟩ := exists_evalL hG
  have hEn : ∀ J : GradientFields p, ‖E J‖ ≤ ‖J‖ := fun J => by rw [hE]; exact norm_compL_toLp_le hG _
  have hδ' : 0 < |δ| := abs_pos.2 hδ0
  have h1 := norm_curve_sub_le hm hU.isStronglyLogConcave hX (fun t ht => (D δ hδ G hG t ht).1)
    (by simp only [← hE]; exact (E.continuous.comp_continuousOn hK').const_smul δ) t ht
  have hZc : ContinuousOn (fun s => ‖δ • compL (K' s).toLp G - drift ε p (G + δ • compL (K s).toLp G)‖) (Icc 0 T) := by
    have hd : Continuous fun Y : Lp V 2 P => drift ε p Y :=
      (continuous_uncurry_drift (P := P) (ε := fun _ => ε) continuous_const p).comp (Continuous.prodMk_right (0 : ℝ))
    simp only [← hE]
    exact (((E.continuous.comp_continuousOn hK').const_smul δ).sub (hd.comp_continuousOn
      (((E.continuous.comp_continuousOn fun s hs => (hK s hs).continuousWithinAt).const_smul δ).const_add G))).norm
  have h2 : (∫ s in (0 : ℝ)..T, (‖δ • compL (K' s).toLp G - drift ε p (G + δ • compL (K s).toLp G)‖)) ≤ T * (|δ| * c + η / (M * T + 1) * |δ|) := by
    refine (intervalIntegral.integral_mono_on hT (hZc.mono (by rw [uIcc_of_le hT])).intervalIntegrable intervalIntegrable_const fun s hs => ?_).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
    exact ((D δ hδ G hG s hs).2).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hc s hs) hδ'.le) _)
  simp only [← hE] at h1 h2 ⊢ hX0
  have h3 : ‖X 0 - (G + δ • E (K 0))‖ ≤ |δ| * ‖H - K 0‖ := by
    rw [hX0, show G + δ • E H - (G + δ • E (K 0)) = δ • E (H - K 0) by rw [map_sub, smul_sub]; abel, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hEn _) hδ'.le
  have h4 : ‖δ⁻¹ • (X t - (G + δ • E (K t)))‖ ≤ M * (‖H - K 0‖ + T * (c + η / (M * T + 1))) := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hδ']
    refine (h1.trans (mul_le_mul_of_nonneg_left (add_le_add h3 h2) hM0.le)).trans_eq (by ring)
  have h5 : M * T * (η / (M * T + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have h6 : δ⁻¹ • (X t - G) - E (NormedSpace.exp (t • A) H) = δ⁻¹ • (X t - (G + δ • E (K t))) + E (K t - NormedSpace.exp (t • A) H) := by
    rw [← sub_sub, smul_sub δ⁻¹ (X t - G), inv_smul_smul₀ hδ0, map_sub]; abel
  rw [h6]
  refine (norm_add_le _ _).trans ((add_le_add h4 ((hEn _).trans (ha t ht))).trans ?_)
  linarith
end SGF.Lin

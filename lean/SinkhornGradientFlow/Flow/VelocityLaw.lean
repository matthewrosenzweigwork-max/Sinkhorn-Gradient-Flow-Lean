module
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.Realize
import SinkhornGradientFlow.Flow.PolyGrowth
import SinkhornGradientFlow.Independent.TargetPrelim
import SinkhornGradientFlow.Independent.MomentExpansion
import SinkhornGradientFlow.Independent.MomentExpansionThm

/-! # The velocity as a function of the law, for a large coefficient

Manuscript, l. 18408–18415: at a fixed observation in a ball of radius `C₀ √log(1/t)` the scaled velocity is Lipschitz in the law. The
expansion of Lemma C.2 gives the velocity as a gradient; the polynomial part is Lipschitz in the moments, the remainder by the last
clause of the lemma. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- two gradients are close if the directional derivatives are -/
theorem norm_gradient_sub_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {f g : F → ℝ} {x : F} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v, |fderiv ℝ f x v - fderiv ℝ g x v| ≤ B * ‖v‖) : ‖gradient f x - gradient g x‖ ≤ B := by
  set w := gradient f x - gradient g x with hw
  have h1 := h w
  have h2 : fderiv ℝ f x w - fderiv ℝ g x w = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hw, inner_sub_left, gradient, gradient, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  rw [h2, abs_of_nonneg (by positivity)] at h1
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; exact hB
  · nlinarith

variable {ι : Type} [Fintype ι]

/-- the derivative of a monomial on a ball -/
theorem exists_fderiv_monomial_ball (α : ι →₀ ℕ) : ∃ N : ℕ, ∀ (L : ℝ) (x v : EuclideanSpace ℝ ι), 0 ≤ L → ‖x‖ ≤ L →
    DifferentiableAt ℝ (monomialAt α) x ∧ |fderiv ℝ (monomialAt α) x v| ≤ N * (1 + L) ^ N * ‖v‖ := by
  classical
  choose N hN using fun i : ι => exists_eval_ball (MvPolynomial.pderiv i (MvPolynomial.monomial α (1 : ℝ)))
  refine ⟨∑ i, N i, fun L x v hL hx => ?_⟩
  have h1 := SGF.Target.fderiv_eval (MvPolynomial.monomial α (1 : ℝ)) x
  have h2 : (fun z : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => z i) (MvPolynomial.monomial α (1 : ℝ))) = monomialAt α :=
    funext fun z => SGF.Mom.eval_monomial_one z α
  rw [h2] at h1
  refine ⟨h1.differentiableAt, ?_⟩
  rw [h1.fderiv, sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i, (N i * (1 + L) ^ N i) * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul (hN i L x x hL hx hx).1 (abs_coord_le v i) (abs_nonneg _) (by positivity)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (grow_sum_le _ _ hL) (norm_nonneg _)

/-- the laws considered: two bounded variables and a target with a Gaussian moment -/
theorem exists_momentPoint_grow {a : ℝ} (ha : 0 < a) (C₁ : ℝ) : ∃ b : MomentVar ι → ℕ, ∀ (p : PTwo (EuclideanSpace ℝ ι)),
    GaussianMomentLE a C₁ p.meas → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Lp (EuclideanSpace ℝ ι) 2 P) (L : ℝ), 0 ≤ L → (∀ᵐ w ∂P, ‖X w‖ ≤ L) → (∀ᵐ w ∂P, ‖Y w‖ ≤ L) → ∀ v,
      |momentPoint (lawOf X).meas p.meas v| ≤ b v * (1 + L) ^ b v ∧
        |momentPoint (lawOf X).meas p.meas v - momentPoint (lawOf Y).meas p.meas v| ≤ b v * (1 + L) ^ b v * ‖X - Y‖ := by
  choose N hN using exists_rawMoment_grow (ι := ι)
  choose M hM using exists_rawMoment_gaussianMoment (ι := ι) ha C₁
  refine ⟨Sum.elim N M, fun p hp Ω _ P _ X Y L hL hX hY v => ?_⟩
  rcases v with α | α
  · exact hN α Ω P X Y L hL hX hY
  · simp only [momentPoint, Sum.elim_inr, sub_self, abs_zero]
    exact ⟨(hM α p hp).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))), by positivity⟩

/-- the polynomial terms of the expansion -/
theorem exists_fderiv_momentJ_sub_le {a : ℝ} (ha : 0 < a) (C₁ : ℝ) (En : MvPolynomial (MomentVar ι) ℝ) (n : ℕ) :
    ∃ N : ℕ, ∀ (p : PTwo (EuclideanSpace ℝ ι)),
    GaussianMomentLE a C₁ p.meas → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Lp (EuclideanSpace ℝ ι) 2 P) (L : ℝ), 0 ≤ L → (∀ᵐ w ∂P, ‖X w‖ ≤ L) → (∀ᵐ w ∂P, ‖Y w‖ ≤ L) →
      ∀ x v : EuclideanSpace ℝ ι, ‖x‖ ≤ L →
        |fderiv ℝ (momentJ En n (lawOf X).meas p.meas) x v - fderiv ℝ (momentJ En n (lawOf Y).meas p.meas) x v| ≤
          N * (1 + L) ^ N * ‖X - Y‖ * ‖v‖ := by
  obtain ⟨b, hb⟩ := exists_momentPoint_grow (ι := ι) ha C₁
  choose N hN using fun α : ι →₀ ℕ => exists_eval_grow (MvPolynomial.pderiv (Sum.inl α) En) b
  choose M hM using exists_fderiv_monomial_ball (ι := ι)
  refine ⟨∑ k ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder ι k, (N α * M α + (N α + M α)), fun p hp Ω _ P _ X Y L hL hX hY x v hx => ?_⟩
  have e : ∀ Z : Lp (EuclideanSpace ℝ ι) 2 P, fderiv ℝ (momentJ En n (lawOf Z).meas p.meas) x v = ∑ k ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder ι k,
      MvPolynomial.eval (momentPoint (lawOf Z).meas p.meas) (MvPolynomial.pderiv (Sum.inl α) En) * fderiv ℝ (monomialAt α) x v := fun Z => by
    have h1 : HasFDerivAt (momentJ En n (lawOf Z).meas p.meas) (∑ k ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder ι k,
        MvPolynomial.eval (momentPoint (lawOf Z).meas p.meas) (MvPolynomial.pderiv (Sum.inl α) En) • fderiv ℝ (monomialAt α) x) x := by
      unfold momentJ
      exact HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun α _ => ((hM α L x v hL hx).1.hasFDerivAt).const_mul _
    rw [h1.fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [e, e, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  have h2 : ∀ α, |(MvPolynomial.eval (momentPoint (lawOf X).meas p.meas) (MvPolynomial.pderiv (Sum.inl α) En) -
      MvPolynomial.eval (momentPoint (lawOf Y).meas p.meas) (MvPolynomial.pderiv (Sum.inl α) En)) * fderiv ℝ (monomialAt α) x v| ≤
        ((N α * M α + (N α + M α) : ℕ) * (1 + L) ^ (N α * M α + (N α + M α))) * (‖X - Y‖ * ‖v‖) := fun α => by
    have h3 := (hN α L ‖X - Y‖ _ _ hL (norm_nonneg _) (fun v => (hb p hp Ω P X Y L hL hX hY v).1) (fun v => (hb p hp Ω P Y X L hL hY hX v).1)
      (fun v => (hb p hp Ω P X Y L hL hX hY v).2)).2.2
    rw [abs_mul]
    refine (mul_le_mul h3 (hM α L x v hL hx).2 (abs_nonneg _) (by positivity)).trans ?_
    calc _ = ((N α * (1 + L) ^ N α) * (M α * (1 + L) ^ M α)) * (‖X - Y‖ * ‖v‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (grow_mul_le _ _ hL) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => h2 α)).trans ?_)
  simp only [← Finset.sum_mul]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Finset.sum_le_sum fun k _ => grow_sum_le _ _ hL).trans (grow_sum_le _ _ hL)

/-- a bounded variable as an element of `L^∞` -/
theorem exists_bdd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X : Lp (EuclideanSpace ℝ ι) 2 P) {L : ℝ}
    (hL : 0 ≤ L) (hX : ∀ᵐ w ∂P, ‖X w‖ ≤ L) : ∃ X' : Lp (EuclideanSpace ℝ ι) ⊤ P, ‖X'‖ ≤ L ∧ lawOfBdd X' = lawOf X ∧ X' =ᵐ[P] X := by
  have h1 : MemLp X ⊤ P := memLp_top_of_bound (Lp.aestronglyMeasurable X) L hX
  have h2 := h1.coeFn_toLp
  refine ⟨h1.toLp X, ?_, ?_, h2⟩
  · refine Lp.norm_le_of_ae_bound_top hL ?_
    filter_upwards [h2, hX] with w h3 h4
    rw [h3]; exact h4
  · refine PTwo.ext_meas ?_
    rw [lawOfBdd, lawOf_meas, lawOf_meas]
    exact Measure.map_congr ((MemLp.coeFn_toLp _).trans h2)

theorem norm_le_of_mem_support_lawOf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Lp (EuclideanSpace ℝ ι) 2 P} {L : ℝ}
    (hX : ∀ᵐ w ∂P, ‖X w‖ ≤ L) : ∀ x ∈ (lawOf X).meas.support, ‖x‖ ≤ L := by
  have h1 : {x : EuclideanSpace ℝ ι | ‖x‖ ≤ L} ∈ ae (lawOf X).meas := by
    rw [lawOf_meas]
    exact (ae_map_iff (Lp.aestronglyMeasurable X).aemeasurable (measurableSet_le measurable_norm measurable_const)).2 hX
  exact Measure.support_subset_of_isClosed (isClosed_le continuous_norm continuous_const) h1

/-- the velocity on a ball of radius `L = C₀ √log(1/t)`, with a power of `1 + L` -/
theorem exists_velocity_sub_le (ι : Type) [Fintype ι] (C₀ a C₁ : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → t ≤ 1 → ∀ L, L = C₀ * √(Real.log (1 / t)) → 1 ≤ L → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p : PTwo (EuclideanSpace ℝ ι),
      GaussianMomentLE a C₁ p.meas → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X Y : Lp (EuclideanSpace ℝ ι) 2 P), (∀ᵐ w ∂P, ‖X w‖ ≤ L) → (∀ᵐ w ∂P, ‖Y w‖ ≤ L) → ∀ x, ‖x‖ ≤ L →
          ‖velocity ε (lawOf X) p x - velocity ε (lawOf Y) p x‖ ≤ N * (1 + L) ^ N * ‖X - Y‖ := by
  obtain ⟨En, Rl, -, -, H⟩ := moment_expansion
  obtain ⟨t₀, ht₀, H1, H2⟩ := H ι C₀ a C₁ ha
  obtain ⟨C, hC⟩ := H2 1
  choose N hN using fun n => exists_fderiv_momentJ_sub_le (ι := ι) ha C₁ (En ι n) n
  refine ⟨⌈|C|⌉₊ + ∑ n ∈ Finset.Icc 1 49, N n, t₀, ht₀, fun t h0 h1 h2 L hL hL1 ε hε p hp Ω _ P _ X Y hX hY x hx => ?_⟩
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  obtain ⟨X', nX, lX, -⟩ := exists_bdd X hL0 hX
  obtain ⟨Y', nY, lY, -⟩ := exists_bdd Y hL0 hY
  obtain ⟨sX, vX⟩ := H1 t h0 h1 (hL ▸ hL1) ε hε (lawOf X) p hp (hL ▸ norm_le_of_mem_support_lawOf hX)
  obtain ⟨sY, vY⟩ := H1 t h0 h1 (hL ▸ hL1) ε hε (lawOf Y) p hp (hL ▸ norm_le_of_mem_support_lawOf hY)
  have hεt : ε.1⁻¹ = t := by rw [hε, inv_inv]
  rw [vX, vY, neg_sub_neg, norm_sub_rev]
  refine norm_gradient_sub_le (by positivity) fun v => ?_
  have dJ : ∀ Z : Lp (EuclideanSpace ℝ ι) 2 P, ∀ n, DifferentiableAt ℝ (momentJ (En ι n) n (lawOf Z).meas p.meas) x := fun Z n => by
    unfold momentJ
    refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun α _ => DifferentiableAt.const_mul ?_ _
    obtain ⟨M, hM⟩ := exists_fderiv_monomial_ball α
    exact (hM L x v hL0 hx).1
  have eJ : ∀ Z : Lp (EuclideanSpace ℝ ι) 2 P, ContDiff ℝ ∞ (energyJ ε (lawOf Z) p) → fderiv ℝ (energyJ ε (lawOf Z) p) x v =
      iteratedFDeriv ℝ 1 (remainderJ (En ι) ε (lawOf Z) p) x (fun _ => v) +
        ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * fderiv ℝ (momentJ (En ι n) n (lawOf Z).meas p.meas) x v := fun Z hZ => by
    have h3 : HasFDerivAt (fun x => ∑ n ∈ Finset.Icc 1 49, ε.1⁻¹ ^ (n - 1) * momentJ (En ι n) n (lawOf Z).meas p.meas x)
        (∑ n ∈ Finset.Icc 1 49, ε.1⁻¹ ^ (n - 1) • fderiv ℝ (momentJ (En ι n) n (lawOf Z).meas p.meas) x) x :=
      HasFDerivAt.fun_sum fun n _ => (dJ Z n).hasFDerivAt.const_mul _
    have h4 : HasFDerivAt (remainderJ (En ι) ε (lawOf Z) p) (fderiv ℝ (energyJ ε (lawOf Z) p) x -
        ∑ n ∈ Finset.Icc 1 49, ε.1⁻¹ ^ (n - 1) • fderiv ℝ (momentJ (En ι n) n (lawOf Z).meas p.meas) x) x := by
      unfold remainderJ
      exact ((hZ.differentiable (by simp)) x).hasFDerivAt.sub h3
    rw [iteratedFDeriv_one_apply, h4.fderiv, hεt]
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, sub_add_cancel]
  have hR := (hC t L h0 h1 hL hL1 ε hε p hp Ω P X' Y' nX nY (fun _ => v) x hx).2.2
  simp only [lX, lY, Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one] at hR
  rw [eJ X sX, eJ Y sY, add_sub_add_comm, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have hR' : C * t ^ 49 * (1 + L) ^ C * dist (lawOf X) (lawOf Y) * ‖v‖ ≤ ⌈|C|⌉₊ * (1 + L) ^ ⌈|C|⌉₊ * (‖X - Y‖ * ‖v‖) := by
    have h5 : (1 + L) ^ C ≤ (1 + L) ^ ⌈|C|⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) ((le_abs_self C).trans (Nat.le_ceil _))
    have h6 : C * t ^ 49 ≤ ⌈|C|⌉₊ := by
      calc C * t ^ 49 ≤ |C| * 1 := mul_le_mul (le_abs_self C) (pow_le_one₀ h0.le h2) (by positivity) (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact Nat.le_ceil _
    rw [mul_assoc (_ * _) (dist _ _)]
    have h7 : 0 ≤ dist (lawOf X) (lawOf Y) * ‖v‖ := by positivity
    have h8 : 0 ≤ (1 + L) ^ C := by positivity
    refine mul_le_mul (mul_le_mul h6 h5 h8 (by positivity)) ?_ h7 (by positivity)
    exact mul_le_mul_of_nonneg_right (dist_lawOf_le X Y) (norm_nonneg _)
  have hS : |∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) * (fderiv ℝ (momentJ (En ι n) n (lawOf X).meas p.meas) x v -
      fderiv ℝ (momentJ (En ι n) n (lawOf Y).meas p.meas) x v)| ≤ (∑ n ∈ Finset.Icc 1 49, N n : ℕ) * (1 + L) ^ (∑ n ∈ Finset.Icc 1 49, N n) * (‖X - Y‖ * ‖v‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ n ∈ Finset.Icc 1 49, (N n * (1 + L) ^ N n) * (‖X - Y‖ * ‖v‖) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity), ← mul_assoc (_ * _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0.le h2)).trans (hN n p hp Ω P X Y L hL0 hX hY x v hx)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (grow_sum_le _ _ hL0) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (hR.trans hR') hS).trans ?_)
  rw [← add_mul, mul_assoc _ ‖X - Y‖]
  exact mul_le_mul_of_nonneg_right (grow_add_le _ _ hL0) (by positivity)

namespace EndText

/-- **l. 18408–18415**: at a fixed observation in a ball of radius `C₀ √log(1/t)` the scaled velocity is Lipschitz in
the law, with constant `t⁻¹ 𝒫` -/
theorem velocity_law_lipschitz (ι : Type) [Fintype ι] (C₀ a C₁ : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p : PTwo (EuclideanSpace ℝ ι),
      GaussianMomentLE a C₁ p.meas → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X R : Lp (EuclideanSpace ℝ ι) 2 P), (∀ᵐ w ∂P, ‖X w‖ ≤ C₀ * √(Real.log (1 / t))) →
        (∀ᵐ w ∂P, ‖R w‖ ≤ C₀ * √(Real.log (1 / t))) → ∀ x, ‖x‖ ≤ C₀ * √(Real.log (1 / t)) →
          ε.1 * ‖velocity ε (lawOf X) p x - velocity ε (lawOf R) p x‖ ≤
            t⁻¹ * (K * (1 + √(Real.log (1 / t))) ^ K) * ‖X - R‖ := by
  set c := max C₀ 1 with hc
  have hc1 : 1 ≤ c := le_max_right _ _
  obtain ⟨N, t₀, ht₀, H⟩ := exists_velocity_sub_le ι c a C₁ ha
  refine ⟨N * c ^ N + N, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ht₀),
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (Real.exp_pos (-1)))] with t h0 h1 h2 ε hε p hp Ω _ P _ X R hX hR x hx
  have h0 : 0 < t := h0
  have h2 : t ≤ Real.exp (-1) := h2
  set s := √(Real.log (1 / t)) with hs
  have hs1 : 1 ≤ s := by
    refine Real.one_le_sqrt.2 ?_
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h0]
    calc Real.exp 1 * t ≤ Real.exp 1 * Real.exp (-1) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have hle : C₀ * s ≤ c * s := by gcongr; exact le_max_left _ _
  have h3 := H t h0 h1 (h2.trans (Real.exp_le_one_iff.2 (by norm_num))) (c * s) rfl (one_le_mul_of_one_le_of_one_le hc1 hs1) ε hε p hp Ω P X R
    (hX.mono fun w hw => hw.trans hle) (hR.mono fun w hw => hw.trans hle) x (hx.trans hle)
  rw [hε, mul_assoc t⁻¹]
  refine mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (by positivity)
  have h4 : (1 + c * s) ^ N ≤ c ^ N * (1 + s) ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h5 : (1 + s) ^ N ≤ (1 + s) ^ (N * c ^ N + N : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_add_of_nonneg_left (by positivity))
  calc (N : ℝ) * (1 + c * s) ^ N ≤ N * (c ^ N * (1 + s) ^ N) := by gcongr
    _ = (N * c ^ N) * (1 + s) ^ N := by ring
    _ ≤ (N * c ^ N + N) * (1 + s) ^ (N * c ^ N + N : ℝ) := mul_le_mul (le_add_of_nonneg_right (by positivity)) h5 (by positivity) (by positivity)

end EndText
end SGF

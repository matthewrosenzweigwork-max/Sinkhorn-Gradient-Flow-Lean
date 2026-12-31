module

public import SinkhornGradientFlow.Slow.Remainder
public import SinkhornGradientFlow.Slow.Energy
import SinkhornGradientFlow.Independent.PairMoments
import SinkhornGradientFlow.Independent.ExpansionEnergy

/-! # Proposition C.11: the linear part and the expansion of the gradient of the energy (l. 17710–17720 and 17752–17756) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

section general

variable {ι : Type} [Fintype ι]

theorem gradient_momentJ (En : MvPolynomial (MomentVar ι) ℝ) (n : ℕ) (q p : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    gradient (momentJ En n q p) x = ∑ k ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder ι k, MvPolynomial.eval (momentPoint q p) (MvPolynomial.pderiv (Sum.inl α) En) • gradient (monomialAt α) x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [map_sum, map_smul]
  refine HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun α _ => ?_
  exact (((contDiff_monomialAt α (n := 1)).differentiable one_ne_zero x).hasGradientAt.hasFDerivAt).const_mul _

/-- the remainder in terms of `𝒫` -/
theorem remainder_cP (Ccut K : ℝ) {a : ℝ} (C₁ : ℝ) (ha : 0 < a) (hK : 1 ≤ K) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, 0 ≤ EndText.cutL Ccut t →
    ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ p q : PTwo (EuclideanSpace ℝ ι), GaussianMomentLE a C₁ p.meas → (∀ᵐ x ∂q.meas, ‖x‖ ≤ 3 * EndText.cutL Ccut t + K) →
      ∀ x, ‖x‖ ≤ 3 * EndText.cutL Ccut t + K →
        ‖gradient (energyJ ε q p) x - ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU ι n) n q.meas p.meas) x‖ ≤ Data.cP Ccut t C * t ^ 49 := by
  obtain ⟨C, C1, t₀, t0, h⟩ := remainder_gradient (ι := ι) (3 * |Ccut| + K) C₁ ha
  obtain ⟨C', -, hC'⟩ : Data.Pl Ccut fun t => C * (4 + K) ^ C * (1 + EndText.cutL Ccut t) ^ C := by pl
  refine ⟨C', min t₀ (Real.exp (-1)), lt_min t0 (Real.exp_pos _), fun t ht hL ε hε p q hp hq x hx => ?_⟩
  have lg : 1 ≤ √(Real.log (1 / t)) := by
    rw [Real.one_le_sqrt, one_div, Real.log_inv]
    have := Real.log_lt_log ht.1 (ht.2.trans_le (min_le_right _ _))
    rw [Real.log_exp] at this
    linarith
  have le : 3 * EndText.cutL Ccut t + K ≤ (3 * |Ccut| + K) * √(Real.log (1 / t)) := by
    rw [EndText.cutL, add_mul]
    refine add_le_add ?_ (le_mul_of_one_le_right (by linarith) lg)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)) (by norm_num)
  refine (h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ _ (by linarith) le ε hε p q hp hq x hx).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ ((le_abs_self _).trans (hC' t hL))) (pow_nonneg ht.1.le _)
  change _ ≤ C * (4 + K) ^ C * (1 + EndText.cutL Ccut t) ^ C
  rw [mul_assoc, ← Real.mul_rpow (by linarith) (by linarith)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by nlinarith) (by linarith)) (by linarith)

end general

variable {J e e' : ℕ}

theorem norm_joint_le (a : Blk J e) (b : Blk J e') : ‖(joint a b 0 : Jt J e e')‖ ≤ ‖a‖ + ‖b‖ := by
  refine (norm_le_blocks_add _).trans ?_
  rw [show lastCoord (joint a b 0 : Jt J e e') = 0 from rfl, abs_zero, add_zero]
  refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
  rw [norm_blocks_sq, show blockOne (joint a b 0 : Jt J e e') = a from rfl, show blockTwo (joint a b 0 : Jt J e e') = b from rfl]
  nlinarith [norm_nonneg a, norm_nonneg b]

theorem joint_sub (a a' : Blk J e) (b b' : Blk J e') : (joint a b 0 : Jt J e e') - joint a' b' 0 = joint (a - a') (b - b') 0 := by
  ext i
  rcases i with (i | i) | i
  · rfl
  · rfl
  · exact sub_zero (0 : ℝ)

theorem joint_sum {A : Type*} (I : Finset A) (c : A → ℝ) (a : A → Blk J e) (b : A → Blk J e') :
    ∑ n ∈ I, c n • (joint (a n) (b n) 0 : Jt J e e') = joint (∑ n ∈ I, c n • a n) (∑ n ∈ I, c n • b n) 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext i
    rcases i with (i | i) | i <;> rfl
  | insert n I hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn, Finset.sum_insert hn, ih]
    ext i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · change c n * 0 + 0 = (0 : ℝ)
      rw [mul_zero, add_zero]

/-- the law of three independent factors -/
theorem joint_law (a : Measure (Blk J e)) (b : Measure (Blk J e')) (g : Measure ℝ) [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure g] :
    ((a.prod b).prod g).map (fun w => (joint w.1.1 w.1.2 w.2 : Jt J e e')) = prodLaw (prodLaw a b) (g.map fun H => WithLp.toLp 2 fun _ : Unit => H) := by
  have m1 : Measurable fun H : ℝ => (WithLp.toLp 2 fun _ : Unit => H : EuclideanSpace ℝ Unit) :=
    (MeasurableEquiv.toLp 2 (Unit → ℝ)).measurable.comp (measurable_pi_iff.2 fun _ => measurable_id)
  have m2 : Measurable fun z : Blk J e × Blk J e' => joinE z.1 z.2 := Mom.measurable_joinE
  rw [prodLaw, prodLaw, Measure.map_prod_map _ _ m2 m1, Measure.map_map Mom.measurable_joinE (m2.prodMap m1)]
  rfl

theorem isProb_line (g : Measure ℝ) [IsProbabilityMeasure g] : IsProbabilityMeasure (g.map fun H => (WithLp.toLp 2 fun _ : Unit => H : EuclideanSpace ℝ Unit)) :=
  (Measure.isProbabilityMeasure_map_iff ((MeasurableEquiv.toLp 2 (Unit → ℝ)).measurable.comp (measurable_pi_iff.2 fun _ => measurable_id)).aemeasurable).2 inferInstance

variable [NeZero J]

theorem law_bounded {J e : ℕ} [NeZero J] (S : SiteArray J e) : ∃ K ≥ 1, ∀ᵐ x ∂S.law, ‖x‖ ≤ K := by
  refine ⟨1 + ∑ i, ‖S.x i‖, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  rw [SiteArray.law, ae_iff, sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have m : MeasurableSet {x : Blk J e | ¬‖x‖ ≤ 1 + ∑ i, ‖S.x i‖} := (measurableSet_le measurable_norm measurable_const).compl
  rw [smul_apply, Measure.dirac_apply' _ m, indicator_of_notMem, smul_zero]
  have h := Finset.single_le_sum (f := fun i => ‖S.x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  exact not_not.2 (h.trans (le_add_of_nonneg_left zero_le_one))

namespace Data

variable {D : Data J e e'}

/-- the common Gaussian factor cancels -/
theorem momentJ_star {t : ℝ} (ht : t ∈ Ioo 0 D.t₁) (n : ℕ) (y : Jt J e e') : momentJ (Mom.EnU _ n) n D.star (D.p0 t) y =
    momentJ (Mom.EnU _ n) n D.S.law (D.p₁ t).meas (blockOne y) + momentJ (Mom.EnU _ n) n D.S'.law (D.p₂ t).meas (blockTwo y) := by
  have := D.prob_law₁
  have := D.prob_law₂
  have : IsProbabilityMeasure (D.p₁ t).meas := (D.p₁ t : ProbabilityMeasure (Blk J e)).2
  have : IsProbabilityMeasure (D.p₂ t).meas := (D.p₂ t : ProbabilityMeasure (Blk J e')).2
  have : IsProbabilityMeasure (lineGaussian D.B) := by rw [CodePair.line_eq]; infer_instance
  have := isProb_line (lineGaussian D.B)
  have := Mom.isProb_prodLaw D.S.law D.S'.law
  have := Mom.isProb_prodLaw (D.p₁ t).meas (D.p₂ t).meas
  rw [D.star_eq, D.p0_eq ht, joint_law, joint_law]
  have e : y = joinE (joinE (blockOne y) (blockTwo y)) (WithLp.toLp 2 fun _ => lastCoord y) := by
    ext i
    rcases i with (i | i) | i <;> rfl
  conv_lhs => rw [e]
  rw [momentJ_two, momentJ_two]
  have z : momentJ (Mom.EnU Unit n) n ((lineGaussian D.B).map fun H => WithLp.toLp 2 fun _ : Unit => H) ((lineGaussian D.B).map fun H => WithLp.toLp 2 fun _ : Unit => H) (WithLp.toLp 2 fun _ => lastCoord y) = 0 := by
    classical
    unfold Mom.EnU
    have h := Mom.momentJ_En ((lineGaussian D.B).map fun H => (WithLp.toLp 2 fun _ : Unit => H : EuclideanSpace ℝ Unit)) ((lineGaussian D.B).map fun H => WithLp.toLp 2 fun _ : Unit => H) n (WithLp.toLp 2 fun _ => lastCoord y)
    rw [Mom.Jpoly, sub_self, map_zero] at h
    convert h
  rw [z, add_zero]

/-- **l. 17710–17720**: the common Gaussian factor cancels in the subtracted linear terms, which are the frozen block
variations up to `𝒫 t^49` -/
theorem linear_part (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ x : Jt J e e', ‖x‖ ≤ 3 * D.L Ccut t →
      (∀ n ∈ Finset.Icc 1 49, gradient (momentJ (Mom.EnU _ n) n D.star (D.p0 t)) x =
        gradient (fun y : Jt J e e' => momentJ (Mom.EnU _ n) n D.S.law (D.p₁ t).meas (blockOne y) +
          momentJ (Mom.EnU _ n) n D.S'.law (D.p₂ t).meas (blockTwo y)) x) ∧
      ‖∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU _ n) n D.star (D.p0 t)) x - gradient (D.J0 ε t) x‖ ≤
        cP Ccut t C * t ^ 49 := by
  obtain ⟨a, C₁, a0, -, hexp⟩ := D.exp_moments
  obtain ⟨K, K1, hK⟩ := law_bounded D.S
  obtain ⟨K', K1', hK'⟩ := law_bounded D.S'
  obtain ⟨C, t₀, t0, h⟩ := remainder_cP (ι := Fin (J - 1) ⊕ Fin e) Ccut K C₁ a0 K1
  obtain ⟨C', t₀', t0', h'⟩ := remainder_cP (ι := Fin (J - 1) ⊕ Fin e') Ccut K' C₁ a0 K1'
  obtain ⟨C'', -, hC⟩ : Pl Ccut fun t => cP Ccut t C + cP Ccut t C' := by pl
  refine ⟨C'', min t₀ t₀', lt_min t0 t0', fun t ht ht₁ ε hε x hx => ?_⟩
  have htD : t ∈ Ioo 0 D.t₁ := ⟨ht.1, ht₁⟩
  have hL : 0 ≤ EndText.cutL Ccut t := by
    have := (norm_nonneg x).trans hx
    linarith
  have gr : ∀ n, gradient (momentJ (Mom.EnU _ n) n D.star (D.p0 t)) x = joint (gradient (momentJ (Mom.EnU _ n) n D.S.law (D.p₁ t).meas) (blockOne x))
      (gradient (momentJ (Mom.EnU _ n) n D.S'.law (D.p₂ t).meas) (blockTwo x)) 0 := fun n => by
    rw [show momentJ (Mom.EnU _ n) n D.star (D.p0 t) = _ from funext (momentJ_star htD n)]
    exact (gradient_blocks ((contDiff_momentJ _ n _ _ (k := 1)).differentiable one_ne_zero) ((contDiff_momentJ _ n _ _ (k := 1)).differentiable one_ne_zero) x).gradient
  refine ⟨fun n _ => ?_, ?_⟩
  · rw [show momentJ (Mom.EnU _ n) n D.star (D.p0 t) = _ from funext (momentJ_star htD n)]
  · simp only [gr]
    rw [(D.hasGradientAt_J0 htD ε x).gradient, joint_sum, joint_sub]
    refine (norm_joint_le _ _).trans ?_
    have b1 := h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ hL ε hε (D.p₁ t) D.q₁ (hexp t htD).1.gaussianMomentLE
      (by rw [D.source₁]; exact hK.mono fun x hx => by linarith) (blockOne x) (((norm_blockOne_le x).trans (norm_blocks_le x)).trans (hx.trans (by linarith)))
    have b2 := h' t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ hL ε hε (D.p₂ t) D.q₂ (hexp t htD).2.1.gaussianMomentLE
      (by rw [D.source₂]; exact hK'.mono fun x hx => by linarith) (blockTwo x) (((norm_blockTwo_le x).trans (norm_blocks_le x)).trans (hx.trans (by linarith)))
    rw [D.source₁, norm_sub_rev] at b1
    rw [D.source₂, norm_sub_rev] at b2
    have b3 : cP Ccut t C * t ^ 49 + cP Ccut t C' * t ^ 49 ≤ cP Ccut t C'' * t ^ 49 := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC t hL)) (pow_nonneg ht.1.le _)
    refine le_trans (add_le_add ?_ ?_) b3
    · convert b1 using 4
    · convert b2 using 4

theorem sum_top49 {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ n ∈ Finset.Icc 1 49, f n = ∑ n ∈ Finset.Icc 1 48, f n + f 49 :=
  Finset.sum_Icc_succ_top (by norm_num) f

theorem sum_orders {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Ix J e e' → M) : ∑ k ∈ Finset.Icc 1 n, ∑ α ∈ ofOrder (Bx J e e' ⊕ Unit) k, f α = ∑ α ∈ orders J e e' 1 n, f α := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := orders J e e' 1 n) (g := fun γ : Ix J e e' => Finsupp.degree γ) (t := Finset.Icc 1 n) fun γ hγ => Finset.mem_Icc.2 (mem_orders.1 hγ)]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr (Finset.ext fun γ => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, mem_orders, mem_ofOrder]
  exact ⟨fun h => ⟨h ▸ Finset.mem_Icc.1 hj, h⟩, fun h => h.2⟩

/-- the gradient of the energy through the polynomials `J_n` of the current moments -/
theorem gradE_eq (Λ : D.Space) (t : ℝ) (ε : Coeff) {X : Λ.Ω → Jt J e e'} (hX : Measurable X) {q : PTwo (Jt J e e')} (hq : q.meas = Λ.P.map X) (w : Λ.Ω) :
    Λ.gradE ε t X w = gradient (D.J0 ε t) (X w) + (∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU _ n) n q.meas (D.p t).meas) (X w) -
      ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU _ n) n D.star (D.p0 t)) (X w)) := by
  have pt : D.point t (Λ.dRaw X) = momentPoint q.meas (D.p t).meas := by
    funext v
    rcases v with α | α
    · change rawMoment D.star α + (∫ w, monomialAt α (X w) ∂Λ.P - rawMoment D.star α) = rawMoment q.meas α
      rw [add_sub_cancel, hq, rawMoment, integral_map hX.aemeasurable (contDiff_monomialAt α (n := 0)).continuous.aestronglyMeasurable]
    · rfl
  have dif : ∀ n, gradient (momentJ (Mom.EnU _ n) n q.meas (D.p t).meas) (X w) - gradient (momentJ (Mom.EnU _ n) n D.star (D.p0 t)) (X w) =
      ∑ α ∈ orders J e e' 1 n, D.bregD t n α (Λ.dRaw X) • gradient (monomialAt α) (X w) := fun n => by
    rw [gradient_momentJ, gradient_momentJ, sum_orders, sum_orders, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← sub_smul, bregD, pt]
    rfl
  have ext48 : ∀ n ∈ Finset.Icc 1 48, ∑ α ∈ orders J e e' 1 n, D.bregD t n α (Λ.dRaw X) • gradient (monomialAt α) (X w) =
      ∑ α ∈ orders J e e' 1 48, D.bregD t n α (Λ.dRaw X) • gradient (monomialAt α) (X w) := fun n hn => by
    refine Finset.sum_subset (fun α hα => mem_orders.2 ⟨(mem_orders.1 hα).1, (mem_orders.1 hα).2.trans (Finset.mem_Icc.1 hn).2⟩) fun α hα hα' => ?_
    have : n < Finsupp.degree α := by
      by_contra c
      exact hα' (mem_orders.2 ⟨(mem_orders.1 hα).1, not_lt.1 c⟩)
    rw [bregD_zero this, zero_smul]
  have key : ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU _ n) n q.meas (D.p t).meas) (X w) -
      ∑ n ∈ Finset.Icc 1 49, t ^ (n - 1) • gradient (momentJ (Mom.EnU _ n) n D.star (D.p0 t)) (X w) =
      ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) • ∑ α ∈ orders J e e' 1 48, D.bregD t n α (Λ.dRaw X) • gradient (monomialAt α) (X w) +
        t ^ 48 • ∑ α ∈ orders J e e' 1 49, D.bregD t 49 α (Λ.dRaw X) • gradient (monomialAt α) (X w) := by
    rw [← Finset.sum_sub_distrib, sum_top49]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n hn => ?_) ?_
    · rw [← smul_sub, dif, ext48 n hn]
    · rw [← smul_sub, dif]
  have key2 : ∑ n ∈ Finset.Icc 1 48, t ^ (n - 1) • ∑ α ∈ orders J e e' 1 48, D.bregD t n α (Λ.dRaw X) • gradient (monomialAt α) (X w) =
      ∑ α ∈ orders J e e' 1 48, D.calBD t α (Λ.dRaw X) • gradient (monomialAt α) (X w) := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [calBD, Finset.sum_smul, smul_smul]
  rw [key, key2, Space.gradE, add_assoc]

/-- **l. 17752–17756**: `‖∇𝓔(X) + F_{p_t}(X)‖_∞ ≤ 𝒫 t^49` for every position in the ball of radius `3L` -/
theorem gradient_expansion (Ccut : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∀ (Λ : D.Space) (X : Λ.Ω → Jt J e e'), Measurable X → (∀ᵐ w ∂Λ.P, ‖X w‖ ≤ 3 * D.L Ccut t) →
      ∀ q : PTwo (Jt J e e'), q.meas = Λ.P.map X →
        ∀ᵐ w ∂Λ.P, ‖Λ.gradE ε t X w + velocity ε q (D.p t) (X w)‖ ≤ cP Ccut t C * t ^ 49 := by
  obtain ⟨a, C₁, a0, -, hexp⟩ := D.exp_moments
  obtain ⟨C, t₀, t0, h⟩ := remainder_cP (ι := Bx J e e' ⊕ Unit) Ccut 1 C₁ a0 le_rfl
  obtain ⟨C', t₀', t0', h'⟩ := linear_part (D := D) Ccut
  obtain ⟨C'', -, hC⟩ : Pl Ccut fun t => cP Ccut t C' + cP Ccut t C := by pl
  refine ⟨C'', min t₀ t₀', lt_min t0 t0', fun t ht ht₁ ε hε Λ X hX hXR q hq => ?_⟩
  have htD : t ∈ Ioo 0 D.t₁ := ⟨ht.1, ht₁⟩
  filter_upwards [hXR] with w hw
  have hL : 0 ≤ EndText.cutL Ccut t := by
    have := (norm_nonneg _).trans hw
    linarith
  have gm := (hexp t htD).2.2.2.gaussianMomentLE
  have b1 := (h' t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ ht₁ ε hε (X w) hw).2
  have qb : ∀ᵐ x ∂q.meas, ‖x‖ ≤ 3 * EndText.cutL Ccut t + 1 := by
    rw [hq, ae_map_iff hX.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    exact hXR.mono fun w hw => hw.trans (by linarith)
  have b2 := h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ hL ε hε (D.p t) q gm qb (X w) (hw.trans (by linarith))
  have : IsProbabilityMeasure (D.p t).meas := (D.p t : ProbabilityMeasure (Jt J e e')).2
  have vel : velocity ε q (D.p t) (X w) = -gradient (energyJ ε q (D.p t)) (X w) :=
    (energyJ_smooth_velocity ε q (D.p t) ⟨a, a0, (gaussianMoment_real a0 gm).1⟩).2 _
  rw [gradE_eq Λ t ε hX hq w, vel]
  have e : ∀ A B C D' : Jt J e e', A + (B - C) + -D' = -(C - A) + -(D' - B) := fun A B C D' => by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_neg]
  have b3 : cP Ccut t C' * t ^ 49 + cP Ccut t C * t ^ 49 ≤ cP Ccut t C'' * t ^ 49 := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC t hL)) (pow_nonneg ht.1.le _)
  refine le_trans (add_le_add ?_ ?_) b3
  · convert b1 using 4
  · convert b2 using 4

end Data

end SGF.SlowText

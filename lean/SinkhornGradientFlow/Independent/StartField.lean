module

public import SinkhornGradientFlow.Independent.StartFieldO

/-! # The field near the origin for a source in a small ball (lines 17400 to 17433) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- **l. 17400–17433**: the scaled field of a centred source in a ball of radius `r ≤ 1` is `Σx + O(r²)`, for a centred target
with covariance `Σ` and a Gaussian moment -/
theorem field_near_origin (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {a C₁ : ℝ} (ha : 0 < a) : ∃ C : ℝ, ∀ t, 0 < t → t ≤ 1 → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ (p : PTwo V) (Sg : V →L[ℝ] V),
      GaussianMomentLE a C₁ p.meas → ∫ y, y ∂p.meas = 0 → (∀ u w, covarianceBilin p.meas u w = ⟪Sg u, w⟫) →
      ∀ r, 0 < r → r ≤ 1 → ∀ q : PTwo V, q.meas (Metric.closedBall 0 r)ᶜ = 0 → ∫ x, x ∂q.meas = 0 → ∀ x, ‖x‖ ≤ r →
        ‖ε.1 • fderiv ℝ (velocity ε q p) x - Sg‖ ≤ C * (t * r + r ^ 2) ∧
        ‖ε.1 • velocity ε q p x - Sg x‖ ≤ C * (t * r ^ 2 + r ^ 3) := by
  set M : ℝ := 4 * max C₁ 1 with hM
  set K := Real.exp (16 / a) * M * Real.exp (2 * (1 / (4 * a) + M)) with hK
  set C₂ := 2 * ((K + K ^ 2) * Real.exp (2 * K)) with hC₂
  have M0 : 0 < M := by positivity
  have K0 : 0 ≤ K := by positivity
  have C20 : 0 ≤ C₂ := by
    have : 0 ≤ K + K ^ 2 := add_nonneg K0 (sq_nonneg K)
    positivity
  set C₃ := C₂ + C₂ ^ 2 + 2 with hC₃
  have C30 : 0 ≤ C₃ := by positivity
  refine ⟨2 * C₃, fun t t0 t1 ε hε p Sg mom mean cov r r0 r1 q ball qmean x hx => ?_⟩
  have εi : (ε.1)⁻¹ = t := by rw [hε, inv_inv]
  have gm : HasGaussianMoment p.meas := by
    refine ⟨a, ha, (by fun_prop : Continuous fun y : V => Real.exp (a * ‖y‖ ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => (Real.exp_pos _).le)]
    exact mom.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  obtain ⟨f', g', h'⟩ := exists_isDualPair ε q q
  have inball : ∀ᵐ z ∂q.meas, ‖z‖ ≤ r := by
    have : ∀ᵐ z ∂q.meas, z ∈ Metric.closedBall (0 : V) r := by
      rw [ae_iff]
      exact ball
    exact this.mono fun z hz => mem_closedBall_zero_iff.1 hz
  -- the base point
  have hF : Measurable fun z : V × V => ENNReal.ofReal (Real.exp (a * ‖z.2‖ ^ 2)) := by fun_prop
  have hπ := isCoupling_optimalPlan ε q p
  have planF : ∫⁻ z, ENNReal.ofReal (Real.exp (a * ‖z.2‖ ^ 2)) ∂optimalPlan ε q p ≤ ENNReal.ofReal (max C₁ 1) := by
    have e := hπ.measurePreserving_snd.lintegral_comp
      (show Measurable fun y : V => ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) by fun_prop)
    rw [e]
    exact mom.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨x₀, x0r, i0, b0⟩ := h.exists_base_le hF
    (ENNReal.ofReal_pos.2 (lt_of_lt_of_le one_pos (le_max_right C₁ 1))).ne' ENNReal.ofReal_ne_top planF (R := r)
    (by rw [ball]; exact zero_le)
  set ρ₀ := rowLaw ε p g x₀ with hρ₀
  have P0 : IsProbabilityMeasure ρ₀ := isProbabilityMeasure_tilted i0
  have b0' : ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂ρ₀ ≤ ENNReal.ofReal M := by
    refine b0.trans (le_of_eq ?_)
    rw [hM, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have mexp : Continuous fun y : V => Real.exp (a * ‖y‖ ^ 2) := by fun_prop
  have ie0 : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) ρ₀ := by
    refine ⟨mexp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => (Real.exp_pos _).le)]
    exact b0'.trans_lt ENNReal.ofReal_lt_top
  have ve0 : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂ρ₀ ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (Real.exp_pos _).le) mexp.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal M0.le b0'
  -- the rows
  have rowi : ∀ z, Integrable (fun y => Real.exp ((⟪z, y⟫ - g y) / ε.1)) p.meas := fun z => (h.rowFinite (.inl gm) z).1
  have Pρ : ∀ z, IsProbabilityMeasure (rowLaw ε p g z) := fun z => isProbabilityMeasure_tilted (rowi z)
  have mom_z : ∀ z, ‖z‖ ≤ r → Integrable (fun y => Real.exp (6 * ‖y‖)) (rowLaw ε p g z) ∧
      ∫ y, Real.exp (6 * ‖y‖) ∂(rowLaw ε p g z) ≤ K := fun z hz => by
    rw [rowLaw_eq_tilted i0 z]
    refine tilt_moment ha ie0 ve0 ?_
    rw [εi, norm_smul, Real.norm_of_nonneg t0.le]
    have : ‖z - x₀‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    exact (mul_le_of_le_one_left (norm_nonneg _) t1).trans this
  have avg : ∀ (G : V → ℝ), Integrable G p.meas → Integrable (fun z => ∫ y, G y ∂(rowLaw ε p g z)) q.meas ∧
      ∫ z, ∫ y, G y ∂(rowLaw ε p g z) ∂q.meas = ∫ y, G y ∂p.meas := by
    intro G iG
    have i2 : Integrable (fun z : V × V => G z.2) (optimalPlan ε q p) :=
      hπ.measurePreserving_snd.integrable_comp_of_integrable iG
    have v : ∫ z, G z.2 ∂optimalPlan ε q p = ∫ y, G y ∂p.meas := by
      rw [← hπ.measurePreserving_snd.map_eq, integral_map measurable_snd.aemeasurable]
      rw [hπ.measurePreserving_snd.map_eq]
      exact iG.aestronglyMeasurable
    rw [h.optimalPlan_eq_compProd] at i2 v
    refine ⟨Integrable.integral_compProd i2, ?_⟩
    rw [← v, Measure.integral_compProd i2]
    rfl
  have le_exp : ∀ y : V, ‖y‖ ≤ Real.exp ‖y‖ := fun y =>
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have le_exp2 : ∀ y : V, ‖y‖ ≤ Real.exp (2 * ‖y‖) := fun y =>
    (le_exp y).trans (Real.exp_le_exp.2 (by linarith [norm_nonneg y]))
  have sq_exp : ∀ y : V, ‖y‖ ^ 2 ≤ Real.exp (2 * ‖y‖) := fun y => by
    refine (pow_le_pow_left₀ (norm_nonneg y) (le_exp y) 2).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    norm_num
  have ip1 : Integrable (fun y : V => y) p.meas := p.memLp_id.integrable (by norm_num)
  have ip2 : Integrable (fun y : V => ‖y‖ ^ 2) p.meas := p.memLp_id.integrable_norm_pow two_ne_zero
  have meanv : ∀ v : V, ∫ y, ⟪y, v⟫ ∂p.meas = 0 := fun v => by
    have e : ∫ y, ⟪y, v⟫ ∂p.meas = ⟪v, ∫ y, y ∂p.meas⟫ := by
      rw [← integral_inner ip1]
      exact integral_congr_ae (.of_forall fun y => real_inner_comm _ _)
    rw [e, mean, inner_zero_right]
  have sigma : ∀ v w : V, ⟪Sg v, w⟫ = ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂p.meas := fun v w => by
    have m : ∫ y, id y ∂p.meas = 0 := mean
    rw [← cov, covarianceBilin_apply p.memLp_id]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [m, sub_zero, real_inner_comm, real_inner_comm w]
  -- the derivative
  have der : ∀ x, ‖x‖ ≤ r → (∀ (G : V → ℝ), Continuous G → Integrable G p.meas → ∀ c, 0 ≤ c →
      (∀ y, |G y| ≤ c * Real.exp (2 * ‖y‖)) →
      |∫ y, G y ∂(rowLaw ε p g x) - ∫ y, G y ∂p.meas| ≤ c * C₂ * (t * r)) →
      ‖ε.1 • fderiv ℝ (velocity ε q p) x - Sg‖ ≤ C₃ * (t * r + r ^ 2) := by
    intro x hx near
    have dc := (h.hasFDerivAt_condMean (.inl gm) x).differentiableAt
    have ds := (h'.hasFDerivAt_condMean (.inr rfl) x).differentiableAt
    have dv : fderiv ℝ (velocity ε q p) x = fderiv ℝ (condMean ε q p) x - fderiv ℝ (condMean ε q q) x := by
      have e : velocity ε q p = condMean ε q p - condMean ε q q := rfl
      rw [e, fderiv_sub dc ds]
    have cross : ∀ v w : V, |⟪(ε.1 • fderiv ℝ (velocity ε q p) x - Sg) v, w⟫| ≤ C₃ * (t * r + r ^ 2) * ‖v‖ * ‖w‖ := by
      intro v w
      have e1 := (h.inner_fderiv_condMean_eq_covariance (.inl gm) x v w).1
      have e2 := (h'.inner_fderiv_condMean_eq_covariance (.inr rfl) x v w).1
      have := Pρ x
      have P' : IsProbabilityMeasure (rowLaw ε q g' x) := isProbabilityMeasure_tilted (h'.rowFinite (.inr rfl) x).1
      -- the self row lives in the ball
      have sb : ∀ᵐ y ∂rowLaw ε q g' x, ‖y‖ ≤ r := (tilted_absolutelyContinuous _ _).ae_le inball
      have self1 : |∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂rowLaw ε q g' x| ≤ r ^ 2 * ‖v‖ * ‖w‖ := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_of_norm_le_const (C := r ^ 2 * ‖v‖ * ‖w‖) (sb.mono fun y hy => ?_)).trans_eq (by
          rw [probReal_univ, mul_one])
        rw [norm_mul]
        refine (mul_le_mul ((norm_inner_le_norm y v).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))
          ((norm_inner_le_norm y w).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have bs : ‖condMean ε q q x‖ ≤ r := by
        rw [h'.condMean_eq]
        refine (norm_integral_le_of_norm_le_const (C := r) sb).trans_eq ?_
        rw [probReal_univ, mul_one]
      have self2 : |⟪condMean ε q q x, v⟫ * ⟪condMean ε q q x, w⟫| ≤ r ^ 2 * ‖v‖ * ‖w‖ := by
        rw [abs_mul]
        refine (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bs (norm_nonneg _)))
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bs (norm_nonneg _))) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
      -- the cross row
      have cont1 : ∀ u : V, Continuous fun y : V => ⟪y, u⟫ := fun u => continuous_id.inner continuous_const
      have q2 : |∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂rowLaw ε p g x - ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂p.meas|
          ≤ ‖v‖ * ‖w‖ * C₂ * (t * r) := by
        have bd : ∀ y : V, |⟪y, v⟫ * ⟪y, w⟫| ≤ ‖v‖ * ‖w‖ * ‖y‖ ^ 2 := fun y => by
          rw [abs_mul]
          refine (mul_le_mul (abs_real_inner_le_norm y v) (abs_real_inner_le_norm y w) (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
        refine near _ ((cont1 v).mul (cont1 w)) ?_ _ (by positivity) fun y =>
          (bd y).trans (mul_le_mul_of_nonneg_left (sq_exp y) (by positivity))
        exact (ip2.const_mul (‖v‖ * ‖w‖)).mono' ((cont1 v).mul (cont1 w)).aestronglyMeasurable
          (.of_forall fun y => (Real.norm_eq_abs _).trans_le (bd y))
      have q1 : ∀ u : V, |⟪condMean ε q p x, u⟫| ≤ ‖u‖ * C₂ * (t * r) := fun u => by
        have i1 : Integrable (fun y : V => y) (rowLaw ε p g x) :=
          (mom_z x hx).1.mono' aestronglyMeasurable_id (.of_forall fun y =>
            (le_exp y).trans (Real.exp_le_exp.2 (by linarith [norm_nonneg y])))
        have e : ⟪condMean ε q p x, u⟫ = ∫ y, ⟪y, u⟫ ∂rowLaw ε p g x := by
          rw [h.condMean_eq, real_inner_comm, ← integral_inner i1]
          exact integral_congr_ae (.of_forall fun y => real_inner_comm _ _)
        have n := near _ (cont1 u) (ip1.inner_const u) ‖u‖ (norm_nonneg _) fun y =>
          (abs_real_inner_le_norm y u).trans ((mul_comm _ _).trans_le
            (mul_le_mul_of_nonneg_left (le_exp2 y) (norm_nonneg _)))
        rw [meanv, sub_zero] at n
        rwa [e]
      have q3 : |⟪condMean ε q p x, v⟫ * ⟪condMean ε q p x, w⟫| ≤ C₂ ^ 2 * r ^ 2 * ‖v‖ * ‖w‖ := by
        rw [abs_mul]
        refine (mul_le_mul (q1 v) (q1 w) (abs_nonneg _) (by positivity)).trans ?_
        have tr : (t * r) ^ 2 ≤ r ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg t0.le r0.le) (mul_le_of_le_one_left r0.le t1) 2
        have := mul_le_mul_of_nonneg_left tr (show 0 ≤ C₂ ^ 2 * ‖v‖ * ‖w‖ by positivity)
        linear_combination this
      have eq : ⟪(ε.1 • fderiv ℝ (velocity ε q p) x - Sg) v, w⟫
          = (∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂rowLaw ε p g x - ∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂p.meas)
            - ⟪condMean ε q p x, v⟫ * ⟪condMean ε q p x, w⟫
            - (∫ y, ⟪y, v⟫ * ⟪y, w⟫ ∂rowLaw ε q g' x)
            + ⟪condMean ε q q x, v⟫ * ⟪condMean ε q q x, w⟫ := by
        rw [dv, sub_apply, inner_sub_left, smul_apply, sub_apply, real_inner_smul_left, inner_sub_left, mul_sub,
          e1, e2, sigma]
        ring
      rw [eq]
      have tri : ∀ a b c d : ℝ, |a - b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
        rw [abs_le]
        constructor <;> linarith [le_abs_self a, le_abs_self b, le_abs_self c, le_abs_self d, neg_abs_le a,
          neg_abs_le b, neg_abs_le c, neg_abs_le d]
      refine (tri _ _ _ _).trans ?_
      refine (add_le_add (add_le_add (add_le_add q2 q3) self1) self2).trans ?_
      have p1 : 0 ≤ (C₂ ^ 2 + 2) * (t * r) * (‖v‖ * ‖w‖) := by
        have : 0 ≤ t * r := mul_nonneg t0.le r0.le
        positivity
      have p2 : 0 ≤ C₂ * r ^ 2 * (‖v‖ * ‖w‖) := by positivity
      rw [hC₃]
      linear_combination p1 + p2
    have c0 : 0 ≤ C₃ * (t * r + r ^ 2) := mul_nonneg C30 (add_nonneg (mul_nonneg t0.le r0.le) (sq_nonneg r))
    refine ContinuousLinearMap.opNorm_le_bound _ c0 fun v => ?_
    have h1 := (le_abs_self _).trans (cross v ((ε.1 • fderiv ℝ (velocity ε q p) x - Sg) v))
    rw [real_inner_self_eq_norm_sq] at h1
    rcases (norm_nonneg ((ε.1 • fderiv ℝ (velocity ε q p) x - Sg) v)).eq_or_lt with z | z
    · rw [← z]
      exact mul_nonneg c0 (norm_nonneg _)
    · exact le_of_mul_le_mul_right (by rwa [← sq]) z
  have near' : ∀ x, ‖x‖ ≤ r → ∀ (G : V → ℝ), Continuous G → Integrable G p.meas → ∀ c, 0 ≤ c →
      (∀ y, |G y| ≤ c * Real.exp (2 * ‖y‖)) →
      |∫ y, G y ∂(rowLaw ε p g x) - ∫ y, G y ∂p.meas| ≤ c * C₂ * (t * r) := by
    intro x' hx' G cG iG c c0 hG
    obtain ⟨j, v⟩ := avg G iG
    have dz : ∀ z, ‖z‖ ≤ r → |∫ y, G y ∂(rowLaw ε p g x') - ∫ y, G y ∂(rowLaw ε p g z)| ≤ c * C₂ * (t * r) := by
      intro z hz
      have := Pρ z
      have hs : ‖(ε.1)⁻¹ • (x' - z)‖ ≤ 2 * t * r := by
        rw [εi, norm_smul, Real.norm_of_nonneg t0.le]
        have : ‖x' - z‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
        exact (mul_le_mul_of_nonneg_left this t0.le).trans_eq (by ring)
      have two : 2 * t * r ≤ 2 := by
        have := mul_le_mul t1 r1 r0.le zero_le_one
        linarith
      rw [rowLaw_eq_tilted (rowi z) x']
      refine (tilt_difference (mom_z z hz).1 (mom_z z hz).2 hs two cG c0 hG).trans_eq ?_
      rw [hC₂]
      ring
    have e : ∫ y, G y ∂(rowLaw ε p g x') - ∫ y, G y ∂p.meas
        = ∫ z, (∫ y, G y ∂(rowLaw ε p g x') - ∫ y, G y ∂(rowLaw ε p g z)) ∂q.meas := by
      rw [integral_sub (integrable_const _) j, integral_const, probReal_univ, one_smul, v]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := c * C₂ * (t * r)) (inball.mono fun z hz => ?_)).trans_eq (by
      rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs]
    exact dz z hz
  have D : ∀ x, ‖x‖ ≤ r → ‖ε.1 • fderiv ℝ (velocity ε q p) x - Sg‖ ≤ C₃ * (t * r + r ^ 2) := fun x hx =>
    der x hx (near' x hx)
  have tr0 : 0 ≤ t * r + r ^ 2 := add_nonneg (mul_nonneg t0.le r0.le) (sq_nonneg r)
  refine ⟨(D x hx).trans (mul_le_mul_of_nonneg_right (by linarith) tr0), ?_⟩
  -- the value
  set F : V → V := fun x => ε.1 • velocity ε q p x - Sg x with hFd
  have dV : ∀ x, DifferentiableAt ℝ (velocity ε q p) x := fun x =>
    ((h.hasFDerivAt_condMean (.inl gm) x).differentiableAt).sub ((h'.hasFDerivAt_condMean (.inr rfl) x).differentiableAt)
  have dF : ∀ x, HasFDerivAt F (ε.1 • fderiv ℝ (velocity ε q p) x - Sg) x := fun x =>
    ((dV x).hasFDerivAt.const_smul ε.1).sub Sg.hasFDerivAt
  have lip : ∀ z, ‖z‖ ≤ r → ‖F x - F z‖ ≤ C₃ * (t * r + r ^ 2) * (2 * r) := by
    intro z hz
    have l := (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := F) (f' := fun x => ε.1 • fderiv ℝ (velocity ε q p) x - Sg) (C := C₃ * (t * r + r ^ 2))
      (fun y _ => (dF y).hasFDerivWithinAt) (fun y hy => D y (mem_closedBall_zero_iff.1 hy))
      (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hx)
    refine l.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (mul_nonneg C30 tr0))
  have cF : Continuous F := continuous_iff_continuousAt.2 fun x => (dF x).continuousAt
  have cB : ∀ {ν : PTwo V} {f g : V → ℝ}, IsDualPair ε q ν f g → HasGaussianMoment ν.meas ∨ ν = q →
      Integrable (condMean ε q ν) q.meas := by
    intro ν f g h hν
    have c : Continuous (condMean ε q ν) := continuous_iff_continuousAt.2 fun x => (h.hasFDerivAt_condMean hν x).continuousAt
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) r).exists_bound_of_continuousOn c.continuousOn
    exact (integrable_const C).mono' c.aestronglyMeasurable (inball.mono fun z hz => hC z (mem_closedBall_zero_iff.2 hz))
  have iq : Integrable (fun y : V => y) q.meas := q.memLp_id.integrable (by norm_num)
  have iV : Integrable (velocity ε q p) q.meas := (cB h (.inl gm)).sub (cB h' (.inr rfl))
  have iF : Integrable F q.meas := (iV.smul ε.1).sub (Sg.integrable_comp iq)
  have zF : ∫ z, F z ∂q.meas = 0 := by
    have v : ∫ z, velocity ε q p z ∂q.meas = 0 := by
      have e : ∫ z, velocity ε q p z ∂q.meas = ∫ z, condMean ε q p z ∂q.meas - ∫ z, condMean ε q q z ∂q.meas :=
        integral_sub (cB h (.inl gm)) (cB h' (.inr rfl))
      rw [e, integral_condMean, integral_condMean, mean, qmean, sub_zero]
    have e : ∫ z, F z ∂q.meas = ∫ z, ε.1 • velocity ε q p z ∂q.meas - ∫ z, Sg z ∂q.meas :=
      integral_sub (iV.smul ε.1) (Sg.integrable_comp iq)
    rw [e, integral_smul, v, smul_zero, Sg.integral_comp_comm iq, qmean, map_zero, sub_zero]
  have e : F x = ∫ z, (F x - F z) ∂q.meas := by
    rw [integral_sub (integrable_const _) iF, integral_const, probReal_univ, one_smul, zF, sub_zero]
  change ‖F x‖ ≤ _
  rw [e]
  refine (norm_integral_le_of_norm_le_const (C := C₃ * (t * r + r ^ 2) * (2 * r)) (inball.mono lip)).trans_eq ?_
  rw [probReal_univ, mul_one]
  ring

end SGF.StartText

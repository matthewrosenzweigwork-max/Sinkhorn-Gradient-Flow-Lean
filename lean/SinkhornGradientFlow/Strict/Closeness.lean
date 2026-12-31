module
public import SinkhornGradientFlow.Flow.Field
public import SinkhornGradientFlow.Plans.MeansConverge

/-! # Uniform comparison of velocity fields

(strict-error), l. 5786–5813: on a fixed ball, `V^{ε'}_{q,p'}` and `V^ε_{q̃,p}` are close in `C¹` if `ε', p'` are close to `ε, p` with a
common Gaussian moment, `q̃` lives on a fixed ball and `q, q̃` are close against bounded Lipschitz functions. No moment of
`q` enters. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `|∫ φ dq - ∫ φ dq̃| ≤ δ` for all `φ` bounded by one and `1`-Lipschitz -/
@[expose] def IsWeaklyClose (q r : PTwo V) (δ : ℝ) : Prop :=
  ∀ φ : V → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ → |∫ x, φ x ∂q.meas - ∫ x, φ x ∂r.meas| ≤ δ

theorem fderiv_velocity (ε : Coeff) (q : PTwo V) {p : PTwo V} (hp : HasGaussianMoment p.meas) (x : V) :
    fderiv ℝ (velocity ε q p) x = fderiv ℝ (condMean ε q p) x - fderiv ℝ (condMean ε q q) x :=
  fderiv_sub (analyticOnNhd_condMean ε (.inl hp) x (mem_univ x)).differentiableAt
    (analyticOnNhd_condMean ε (.inr rfl) x (mem_univ x)).differentiableAt

theorem hasGaussianMoment_of_lintegral_le {p : PTwo V} {lam : ℝ} (hl : 0 < lam) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∫⁻ y, ENNReal.ofReal (Real.exp (lam * ‖y‖ ^ 2)) ∂p.meas ≤ K) : HasGaussianMoment p.meas :=
  ⟨lam, hl, (integrable_iff_lintegral_ne_top lam).2 (h.trans_lt hK.lt_top).ne⟩

/-- convergence of the velocity and its derivative along convergent points -/
theorem tendsto_velocity_of_moment {εn : ℕ → Coeff} {ε : Coeff} {qn νn : ℕ → PTwo V} {q ν : PTwo V}
    (hε : Tendsto εn atTop (𝓝 ε)) (hq : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 q))
    (hν : Tendsto (fun n => (νn n : ProbabilityMeasure V)) atTop (𝓝 ν)) (hG : HasGaussianMoment ν.meas)
    {lam : ℝ} (hl : 0 < lam) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hmom : ∀ n, ∫⁻ y, ENNReal.ofReal (Real.exp (lam * ‖y‖ ^ 2)) ∂(νn n).meas ≤ K) {xn : ℕ → V} {x : V}
    (hx : Tendsto xn atTop (𝓝 x)) :
    Tendsto (fun n => velocity (εn n) (qn n) (νn n) (xn n)) atTop (𝓝 (velocity ε q ν x)) ∧
      Tendsto (fun n => fderiv ℝ (velocity (εn n) (qn n) (νn n)) (xn n)) atTop (𝓝 (fderiv ℝ (velocity ε q ν) x)) := by
  have h1 := tendsto_condMean_of_moment hε hq hν hl hK hmom x
  have h2 := tendsto_condMean_self hε hq x
  have hp : Tendsto (fun n => (n, xn n)) atTop (atTop ×ˢ 𝓝 x) := tendsto_id.prodMk hx
  refine ⟨(h1.tendsto.comp hp).sub (h2.tendsto.comp hp), ?_⟩
  simp only [fderiv_velocity _ _ hG, fun n => fderiv_velocity (εn n) (qn n) (hasGaussianMoment_of_lintegral_le hl hK (hmom n))]
  exact ((h1.tendsto_fderiv (by simp)).comp hp).sub ((h2.tendsto_fderiv (by simp)).comp hp)

/-- closeness against normalized functions controls weak limits -/
theorem tendsto_of_isWeaklyClose {qn rn : ℕ → PTwo V} {μ : ProbabilityMeasure V} {δn : ℕ → ℝ}
    (hr : Tendsto (fun n => (rn n : ProbabilityMeasure V)) atTop (𝓝 μ)) (hδ : Tendsto δn atTop (𝓝 0))
    (h : ∀ n, IsWeaklyClose (qn n) (rn n) (δn n)) : Tendsto (fun n => (qn n : ProbabilityMeasure V)) atTop (𝓝 μ) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hr ⊢
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have h1 := hr f ⟨C, hC⟩ ⟨L, hL⟩
  set M : ℝ := |C| + L + 1 with hM
  have hM0 : 0 < M := by positivity
  have hC' : ∀ x y, |f x - f y| ≤ M := fun x y => (hC x y).trans (by
    have := le_abs_self C; have := L.2; simp only [hM]; linarith [NNReal.coe_nonneg L])
  set φ : V → ℝ := fun x => M⁻¹ * (f x - f 0) with hφ
  have b : ∀ x, |φ x| ≤ 1 := fun x => by
    rw [hφ, abs_mul, abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0, mul_one]; exact hC' x 0
  have l : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, hφ, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0,
      NNReal.coe_one, one_mul]
    refine (hL.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    simp only [hM]; linarith [abs_nonneg C]
  have hi : ∀ (P : PTwo V), Integrable f P.meas := fun P => by
    refine Integrable.of_bound hL.continuous.aestronglyMeasurable (|f 0| + M) (ae_of_all _ fun x => ?_)
    have := hC' x 0
    rw [Real.norm_eq_abs]
    have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have e : ∀ P : PTwo V, ∫ x, φ x ∂P.meas = M⁻¹ * (∫ x, f x ∂P.meas - f 0) := fun P => by
    rw [hφ, integral_const_mul, integral_sub (hi P) (integrable_const _)]; simp
  have h3 : Tendsto (fun n => ∫ x, f x ∂(qn n).meas - ∫ x, f x ∂(rn n).meas) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => M * δn n) (fun n => ?_) (by simpa using hδ.const_mul M)
    have h4 := h n φ b l
    rw [e, e, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.2 hM0), inv_mul_le_iff₀ hM0] at h4
    exact h4
  simpa using h3.add h1

/-- (strict-error) -/
theorem exists_uniform_velocity_close (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (R : ℝ) {lam : ℝ} (hl : 0 < lam)
    (K : ℝ≥0) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, ∀ (ε' : Coeff) (p' q r : PTwo V), |ε'.1 - ε.1| ≤ δ → dist p' p ≤ δ →
      ∫⁻ y, ENNReal.ofReal (Real.exp (lam * ‖y‖ ^ 2)) ∂p'.meas ≤ K → r.meas (Metric.closedBall 0 R)ᶜ = 0 →
      IsWeaklyClose q r δ → ∀ x ∈ Metric.closedBall (0 : V) R,
        ‖velocity ε' q p' x - velocity ε r p x‖ ≤ e ∧
        ‖fderiv ℝ (velocity ε' q p') x - fderiv ℝ (velocity ε r p) x‖ ≤ e := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  choose εn pn qn rn h1 h2 h3 h4 h5 xn hxn h6 using fun n : ℕ => hcon (1 / (n + 1)) (hpos n)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- weak limit of the laws on the ball
  have hb : ∀ n, ∀ᵐ y ∂(rn n).meas, ‖y‖ ≤ R := fun n => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h4 n)] with y hy
    simpa using hy
  have g1 : ∀ n, Integrable (fun y : V => Real.exp (1 * ‖y‖ ^ 2)) (rn n).meas ∧
      ∫ y, Real.exp (1 * ‖y‖ ^ 2) ∂(rn n).meas ≤ Real.exp (R ^ 2) := fun n => by
    have h7 : ∀ᵐ y ∂(rn n).meas, Real.exp (1 * ‖y‖ ^ 2) ≤ Real.exp (R ^ 2) := by
      filter_upwards [hb n] with y hy
      rw [one_mul]; exact Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) hy 2)
    have h8 : Integrable (fun y : V => Real.exp (1 * ‖y‖ ^ 2)) (rn n).meas :=
      Integrable.of_bound (by fun_prop) (Real.exp (R ^ 2)) (h7.mono fun y hy => by
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
    exact ⟨h8, (integral_mono_ae h8 (integrable_const _) h7).trans (by simp)⟩
  obtain ⟨μ, σ, hσ, hμ⟩ := exists_subseq_of_gaussian (μn := fun n => (rn n : ProbabilityMeasure V)) one_pos
    (fun n => (g1 n).1) fun n => (g1 n).2
  have hμG := (gaussian_of_tendsto hμ (fun n => (g1 (σ n)).1) fun n => (g1 (σ n)).2).1
  have hμ2 : HasFiniteMoment 2 (μ : Measure V) := by
    refine hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ?_)
    refine hμG.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), id, one_mul]
    linarith [Real.add_one_le_exp (‖y‖ ^ 2)]
  set ql : PTwo V := WassersteinSpace.mk μ hμ2
  obtain ⟨x, -, τ, hτ, hx⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : V)) (r := R))
    (x := xn ∘ σ) fun n => hxn (σ n)
  set ρ : ℕ → ℕ := σ ∘ τ with hρ
  have hρt : Tendsto ρ atTop atTop := (hσ.comp hτ).tendsto_atTop
  have h0' := h0.comp hρt
  have l1 : Tendsto (fun n => εn (ρ n)) atTop (𝓝 ε) :=
    tendsto_subtype_rng.2 (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => h1 (ρ n)) h0'))
  have l2 : Tendsto (fun n => ((pn (ρ n) : PTwo V) : ProbabilityMeasure V)) atTop (𝓝 p) :=
    ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto p).comp
      (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => h2 (ρ n)) h0'))
  have l3 : Tendsto (fun n => ((rn (ρ n) : PTwo V) : ProbabilityMeasure V)) atTop (𝓝 ql) := by
    rw [WassersteinSpace.coe_mk]; exact hμ.comp hτ.tendsto_atTop
  have l4 : Tendsto (fun n => ((qn (ρ n) : PTwo V) : ProbabilityMeasure V)) atTop (𝓝 ql) :=
    tendsto_of_isWeaklyClose l3 h0' fun n => h5 (ρ n)
  obtain ⟨b, hb0, hG⟩ := id hp
  have t1 := tendsto_velocity_of_moment l1 l4 l2 hp hl ENNReal.coe_ne_top (fun n => h3 (ρ n)) hx
  have t2 := tendsto_velocity_of_moment (tendsto_const_nhds (x := ε)) l3 (tendsto_const_nhds (x := (p : ProbabilityMeasure V))) hp hb0
    ((integrable_iff_lintegral_ne_top b).1 hG) (fun n => le_rfl) hx
  have t3 := (t1.1.sub t2.1).norm
  have t4 := (t1.2.sub t2.2).norm
  rw [sub_self, norm_zero] at t3 t4
  obtain ⟨n, hn1, hn2⟩ := ((t3.eventually (gt_mem_nhds he)).and (t4.eventually (gt_mem_nhds he))).exists
  exact absurd hn2 (not_lt.2 (h6 (ρ n) hn1.le).le)

end SGF

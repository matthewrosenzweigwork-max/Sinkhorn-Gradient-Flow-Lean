module
public import SinkhornGradientFlow.Strict.TargetBounds
public import TauCeti.Analysis.Convex.Strong

/-! # N134, l. 5956–5973, with the constants of the text -/
/-! `uniform_moment_bounds` has all displays of the passage in one theorem; the others are its parts. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {p ps : PTwo V} {U : V → ℝ} {x₀ : V}

theorem existsUnique_isMinOn_target (hm : 0 < m) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) :
    ∃! x₀ : V, IsMinOn U univ x₀ := by
  have h := HessianGE.strongConvexOn hU h1
  obtain ⟨a, ha⟩ := Port.StrongConvexOn.exists_add_mul_sq_norm_le h (c := m / 4) (by linarith)
  have h3 : Tendsto (fun x : V => a + m / 4 * ‖x‖ ^ 2) (cocompact V) atTop :=
    tendsto_atTop_add_const_left _ _ (((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).const_mul_atTop (by positivity))
  obtain ⟨x₀, hx⟩ := hU.continuous.exists_forall_le (tendsto_atTop_mono ha h3)
  exact ⟨x₀, fun y _ => hx y, fun y hy => (h.strictConvexOn hm).eq_of_isMinOn hy (fun z _ => hx z) (mem_univ _) (mem_univ _)⟩

/-- first-order bounds of a potential with `m ≤ D²U ≤ L` about its minimiser -/
theorem target_first_order (hm : 0 < m) (hL : 0 < L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hx : IsMinOn U univ x₀) (y : V) :
    U x₀ + m / 2 * ‖y - x₀‖ ^ 2 ≤ U y ∧ U y ≤ U x₀ + L / 2 * ‖y - x₀‖ ^ 2 ∧ m * ‖y - x₀‖ ^ 2 ≤ fderiv ℝ U y (y - x₀) ∧
      ‖fderiv ℝ U y‖ ≤ L * ‖y - x₀‖ := by
  have hd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have c1 := HessianGE.strongConvexOn hU h1
  have h3 : HessianGE (-L) fun y => -U y := fun y v => by
    have e : iteratedFDeriv ℝ 2 (fun y => -U y) y = -iteratedFDeriv ℝ 2 U y := iteratedFDeriv_neg_apply (f := U)
    rw [e, neg_mul]
    exact neg_le_neg (h2 y v)
  have c2 : StrongConvexOn univ (-L) fun y => -U y := HessianGE.strongConvexOn hU.neg h3
  have h0 : fderiv ℝ U x₀ = 0 := (hx.isLocalMin univ_mem).fderiv_eq_zero
  have hup : ∀ x z : V, U z ≤ U x + fderiv ℝ U x (z - x) + L / 2 * ‖z - x‖ ^ 2 := fun x z => by
    have := c2.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ z) (hd x).hasFDerivAt.neg.hasFDerivWithinAt
    simp only [_root_.neg_apply] at this
    linarith
  have a1 := c1.add_add_le_of_hasFDerivWithinAt (mem_univ x₀) (mem_univ y) (hd x₀).hasFDerivAt.hasFDerivWithinAt
  have a2 := hup x₀ y
  have a3 := c1.le_sub_apply_of_hasFDerivWithinAt (mem_univ y) (mem_univ x₀) (hd y).hasFDerivAt.hasFDerivWithinAt
    (hd x₀).hasFDerivAt.hasFDerivWithinAt
  rw [h0] at a1 a2 a3
  simp only [_root_.zero_apply, add_zero, sub_zero] at a1 a2 a3
  refine ⟨a1, a2, a3, ?_⟩
  set G := gradient U y with hG
  have e1 : ∀ v, fderiv ℝ U y v = ⟪G, v⟫ := fun v => by
    rw [hG, gradient, InnerProductSpace.toDual_symm_apply]
  have e2 : ‖fderiv ℝ U y‖ = ‖G‖ := by rw [hG, gradient, LinearIsometryEquiv.norm_map]
  have a5 := hup y (y - L⁻¹ • G)
  have a6 := isMinOn_iff.1 hx (y - L⁻¹ • G) (mem_univ _)
  rw [sub_sub_cancel_left, map_neg, map_smul, e1, real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
    smul_eq_mul, mul_pow] at a5
  have a7 : L / 2 * (L⁻¹ ^ 2 * ‖G‖ ^ 2) = L⁻¹ * ‖G‖ ^ 2 / 2 := by field_simp
  rw [a7] at a5
  have a8 : L⁻¹ * ‖G‖ ^ 2 ≤ L * ‖y - x₀‖ ^ 2 := by linarith
  have a9 : ‖G‖ ^ 2 ≤ (L * ‖y - x₀‖) ^ 2 := by
    have := mul_le_mul_of_nonneg_left a8 hL.le
    rw [mul_inv_cancel_left₀ hL.ne'] at this
    linarith
  rw [e2]
  exact le_of_sq_le_sq a9 (by positivity)

/-- l. 5967–5969: the normaliser and the density -/
theorem target_density_le (hm : 0 < m) (hL : 0 < L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hx : IsMinOn U univ x₀) :
    Real.exp (-U x₀) * (2 * Real.pi / L) ^ ((Module.finrank ℝ V : ℝ) / 2) ≤ ∫ y, Real.exp (-U y) ∧
      ∀ y, Real.exp (-U y) / ∫ z, Real.exp (-U z) ≤
        (L / (2 * Real.pi)) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (-(m * ‖y - x₀‖ ^ 2) / 2) := by
  have hI := (target_moments hm hU h1).1
  have hπ := Real.pi_pos
  have h3 := exp_neg_mul_integral_le hU h2 hL hI x₀
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hL), show Real.pi / (L / 2) = 2 * Real.pi / L by field_simp] at h3
  refine ⟨h3, fun y => ?_⟩
  have hc : 0 < (2 * Real.pi / L) ^ ((Module.finrank ℝ V : ℝ) / 2) := by positivity
  have hZ : 0 < ∫ z, Real.exp (-U z) := lt_of_lt_of_le (by positivity) h3
  have e : (L / (2 * Real.pi)) ^ ((Module.finrank ℝ V : ℝ) / 2) = ((2 * Real.pi / L) ^ ((Module.finrank ℝ V : ℝ) / 2))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [e, div_le_iff₀ hZ]
  have h4 := (target_first_order hm hL hU h1 h2 hx y).1
  have h5 : Real.exp (-U y) ≤ Real.exp (-(m * ‖y - x₀‖ ^ 2) / 2) * Real.exp (-U x₀) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  calc _ ≤ Real.exp (-(m * ‖y - x₀‖ ^ 2) / 2) * Real.exp (-U x₀) := h5
    _ = ((2 * Real.pi / L) ^ ((Module.finrank ℝ V : ℝ) / 2))⁻¹ * Real.exp (-(m * ‖y - x₀‖ ^ 2) / 2) *
        (Real.exp (-U x₀) * (2 * Real.pi / L) ^ ((Module.finrank ℝ V : ℝ) / 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- l. 5962–5965: `m E|Y - x_*|² ≤ E[(Y - x_*)·∇U(Y)] = d` -/
theorem target_second_moment (hm : 0 < m) (hL : 0 < L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hx : IsMinOn U univ x₀) :
    Integrable (fun y => ⟪y - x₀, gradient U y⟫) p.meas ∧
    m * ∫ y, ‖y - x₀‖ ^ 2 ∂p.meas ≤ ∫ y, ⟪y - x₀, gradient U y⟫ ∂p.meas ∧
    ∫ y, ⟪y - x₀, gradient U y⟫ ∂p.meas = Module.finrank ℝ V := by
  have hd : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hI := (target_moments hm hU h1).1
  have hZ : 0 < ∫ z, Real.exp (-U z) := integral_exp_pos hI
  have hf := target_first_order hm hL hU h1 h2 hx
  have e1 : ∀ y v, ⟪v, gradient U y⟫ = fderiv ℝ U y v := fun y v => by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  have cf : Continuous (fderiv ℝ U) := hU.continuous_fderiv (by norm_num)
  have i2 : Integrable (fun y => ‖y - x₀‖ ^ 2) p.meas := (p.memLp_id.sub (memLp_const x₀)).integrable_norm_pow' 
  have key : ∀ (g : V → ℝ), Continuous g → (∀ y, |g y| ≤ L * ‖y - x₀‖ ^ 2) → Integrable g p.meas := fun g hg hb =>
    (i2.const_mul L).mono' hg.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have i1 : Integrable (fun y => ⟪y - x₀, gradient U y⟫) p.meas := by
    simp only [e1]
    refine key _ (by fun_prop) fun y => ?_
    refine ((fderiv ℝ U y).le_opNorm _).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf y).2.2.2 (norm_nonneg _)
  refine ⟨i1, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (i2.const_mul m) i1 fun y => by simpa only [e1] using (hf y).2.2.1
  -- integration by parts in every coordinate
  set b := stdOrthonormalBasis ℝ V with hb
  have tr : ∀ g : V → ℝ, Integrable g p.meas → Integrable (fun y => Real.exp (-U y) * g y) := fun g hg => by
    have := (integrable_tilted_iff hI g).1 (hp ▸ hg)
    simpa using this
  have e2 : ∀ g : V → ℝ, ∫ y, g y ∂p.meas = (∫ y, Real.exp (-U y) * g y) / ∫ z, Real.exp (-U z) := fun g => by
    rw [hp, integral_tilted, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul]; ring
  have hE : ∀ y v, fderiv ℝ (fun y => Real.exp (-U y)) y v = -(Real.exp (-U y) * fderiv ℝ U y v) := fun y v => by
    have : HasFDerivAt (fun y => Real.exp (-U y)) (Real.exp (-U y) • -fderiv ℝ U y) y := (hd y).hasFDerivAt.neg.exp
    rw [this.fderiv]; simp
  have hN : ∀ i y, ⟪b i, y - x₀⟫ ^ 2 ≤ ‖y - x₀‖ ^ 2 := fun i y => by
    have := abs_real_inner_le_norm (b i) (y - x₀)
    rw [b.orthonormal.1 i, one_mul] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have ibp : ∀ i, ∫ y, Real.exp (-U y) * (⟪b i, y - x₀⟫ * fderiv ℝ U y (b i)) = ∫ z, Real.exp (-U z) := fun i => by
    have hF' : ∀ y, HasFDerivAt (fun y => ⟪b i, y - x₀⟫) (innerSL ℝ (b i)) y := fun y => by
      have h := (innerSL ℝ (b i)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    have hF : ∀ y v, fderiv ℝ (fun y => ⟪b i, y - x₀⟫) y v = ⟪b i, v⟫ := fun y v => by
      rw [(hF' y).fderiv]; simp
    have j1 : Integrable (fun y => ⟪b i, y - x₀⟫ * fderiv ℝ U y (b i)) p.meas := key _ (by fun_prop) fun y => by
      rw [abs_mul]
      have k1 := abs_real_inner_le_norm (b i) (y - x₀)
      have k2 := (fderiv ℝ U y).le_opNorm (b i)
      rw [b.orthonormal.1 i, one_mul] at k1
      rw [b.orthonormal.1 i, mul_one, Real.norm_eq_abs] at k2
      calc _ ≤ ‖y - x₀‖ * (L * ‖y - x₀‖) := mul_le_mul k1 (k2.trans (hf y).2.2.2) (abs_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have j2 : Integrable (fun y => ⟪b i, y - x₀⟫) p.meas := by
      have := (p.memLp_id.integrable (by norm_num)).sub (integrable_const x₀) |>.const_inner (𝕜 := ℝ) (b i)
      exact this
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V)) (v := b i)
      (f := fun y => ⟪b i, y - x₀⟫) (g := fun y => Real.exp (-U y)) ?_ ?_ ?_ (fun y _ => (hF' y).differentiableAt) (fun y _ => (hd y).neg.exp)
    · simp only [hE, hF, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h
      have h' : ∫ y, ⟪b i, y - x₀⟫ * -(Real.exp (-U y) * fderiv ℝ U y (b i)) =
          -∫ y, Real.exp (-U y) * (⟪b i, y - x₀⟫ * fderiv ℝ U y (b i)) := by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun y => by ring)
      rw [h'] at h
      have := neg_injective h
      simpa using this
    · simp only [hF, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      simpa using hI
    · simp only [hE]
      refine (tr _ j1).neg.congr (ae_of_all _ fun y => ?_)
      simp only [Pi.neg_apply]; ring
    · refine (tr _ j2).congr (ae_of_all _ fun y => by ring)
  have e3 : ∀ y, ⟪y - x₀, gradient U y⟫ = ∑ i, ⟪b i, y - x₀⟫ * fderiv ℝ U y (b i) := fun y => by
    rw [e1]
    conv_lhs => rw [← b.sum_repr (y - x₀), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, b.repr_apply_apply]
  have j1 : ∀ i, Integrable (fun y => ⟪b i, y - x₀⟫ * fderiv ℝ U y (b i)) p.meas := fun i => key _ (by fun_prop) fun y => by
    rw [abs_mul]
    have k1 := abs_real_inner_le_norm (b i) (y - x₀)
    have k2 := (fderiv ℝ U y).le_opNorm (b i)
    rw [b.orthonormal.1 i, one_mul] at k1
    rw [b.orthonormal.1 i, mul_one, Real.norm_eq_abs] at k2
    calc _ ≤ ‖y - x₀‖ * (L * ‖y - x₀‖) := mul_le_mul k1 (k2.trans (hf y).2.2.2) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  simp only [e3]
  rw [integral_finsetSum _ fun i _ => j1 i]
  simp only [e2, ibp, div_self hZ.ne']
  simp

/-- l. 5966–5967: `|x_*| ≤ |∫ y dp_*| + 1 + √(d/m)` in the unit ball about `p_*` -/
theorem norm_minimiser_le (hm : 0 < m) (hL : 0 < L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hx : IsMinOn U univ x₀) (hd : dist p ps ≤ 1) :
    ‖x₀‖ ≤ ‖∫ y, y ∂ps.meas‖ + 1 + √(Module.finrank ℝ V / m) := by
  obtain ⟨-, k1, k2⟩ := target_second_moment hm hL hU h1 h2 hp hx
  have hid : Integrable (fun x : V => x) p.meas := p.memLp_id.integrable (by norm_num)
  have h3 := (norm_integral_sub_le_dist p ps).trans hd
  have mem : MemLp (fun y : V => y - x₀) 2 p.meas := p.memLp_id.sub (memLp_const x₀)
  have h4 : ‖(∫ y, y ∂p.meas) - x₀‖ ≤ √(Module.finrank ℝ V / m) := by
    have e : (∫ y, y ∂p.meas) - x₀ = ∫ y, (y - x₀) ∂p.meas := by
      rw [integral_sub hid (integrable_const _)]; simp
    refine Real.le_sqrt_of_sq_le ?_
    rw [e, le_div_iff₀ hm]
    have h5 : ‖∫ y, (y - x₀) ∂p.meas‖ ^ 2 ≤ ∫ y, ‖y - x₀‖ ^ 2 ∂p.meas := by
      have a := norm_integral_le_integral_norm (μ := p.meas) fun y => y - x₀
      have c := variance_nonneg (fun y => ‖y - x₀‖) p.meas
      rw [variance_eq_sub mem.norm] at c
      simp only [Pi.pow_apply] at c
      nlinarith [norm_nonneg (∫ y, (y - x₀) ∂p.meas)]
    rw [k2] at k1
    nlinarith
  have h5 := norm_sub_norm_le x₀ (∫ y, y ∂p.meas)
  have h6 := norm_sub_norm_le (∫ y, y ∂p.meas) (∫ y, y ∂ps.meas)
  rw [norm_sub_rev] at h5
  linarith

/-- l. 5969–5972: with `λ = m/32`, `E e^{4λ|Y|²} ≤ (2L/m)^{d/2} e^{m R_*²/4}` -/
theorem target_gaussian_moment_le (hm : 0 < m) (hL : 0 < L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hd : dist p ps ≤ 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (4 * (m / 32) * ‖y‖ ^ 2)) ∂p.meas ≤
      ENNReal.ofReal ((2 * L / m) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (m * (‖∫ y, y ∂ps.meas‖ + 1 + √(Module.finrank ℝ V / m)) ^ 2 / 4)) := by
  obtain ⟨x₀, hx, -⟩ := existsUnique_isMinOn_target hm hU h1
  have h3 := norm_minimiser_le hm hL hU h1 h2 hp hx hd
  set R := ‖∫ y, y ∂ps.meas‖ + 1 + √(Module.finrank ℝ V / m) with hR
  have h4 := (target_density_le hm hL hU h1 h2 hx).2
  have hπ := Real.pi_pos
  set c := (L / (2 * Real.pi)) ^ ((Module.finrank ℝ V : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  have i1 : Integrable fun y : V => Real.exp (-(m / 4) * ‖y - x₀‖ ^ 2) :=
    (integrable_exp_neg_mul_sq_norm (V := V) (b := m / 4) (by positivity)).comp_sub_right x₀
  have hUc := hU.continuous
  rw [hp, Measure.tilted, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (c * Real.exp (m * R ^ 2 / 4) * Real.exp (-(m / 4) * ‖y - x₀‖ ^ 2)) := by
        refine lintegral_mono fun y => ?_
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right (h4 y) (Real.exp_pos _).le).trans ?_
        rw [mul_assoc c, mul_assoc c, ← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc0.le
        have a1 : ‖y‖ ^ 2 ≤ 2 * ‖y - x₀‖ ^ 2 + 2 * R ^ 2 := by
          have b1 : ‖y‖ ≤ ‖y - x₀‖ + R := (norm_le_norm_sub_add y x₀).trans (by linarith)
          nlinarith [sq_nonneg (‖y - x₀‖ - R), norm_nonneg y]
        nlinarith
    _ = ENNReal.ofReal (c * Real.exp (m * R ^ 2 / 4) * ∫ y, Real.exp (-(m / 4) * ‖y - x₀‖ ^ 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (i1.const_mul _) (ae_of_all _ fun y => by positivity), integral_const_mul]
    _ = _ := by
        rw [integral_sub_right_eq_self (fun y : V => Real.exp (-(m / 4) * ‖y‖ ^ 2)) x₀,
          GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < m / 4)]
        congr 1
        have : (2 * L / m) ^ ((Module.finrank ℝ V : ℝ) / 2) = c * (Real.pi / (m / 4)) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
          rw [hc, ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp; norm_num
        rw [this]; ring

/-- **N134, l. 5959–5973, the displays of the passage in one theorem.** For `p` with density proportional to `e^{-U}`,
`mI ≤ D²U ≤ LI`, in the `W₂` ball of radius one about `p_*`: the minimiser `x_*` of `U`, `m E|Y - x_*|² ≤ E[(Y - x_*)·∇U(Y)] = d`,
`|x_*| ≤ R_*`, the lower bound of the normalizer, the bound of the density, and `E e^{4λ|Y|²} ≤ (2L/m)^{d/2} e^{m R_*²/4}` with
`λ = m/32` -/
theorem uniform_moment_bounds (hm : 0 < m) (hmL : m ≤ L) (ps : PTwo V) {R : ℝ}
    (hR : R = ‖∫ y, y ∂ps.meas‖ + 1 + √(Module.finrank ℝ V / m)) (hd : dist p ps ≤ 1) (hU : ContDiff ℝ 2 U)
    (h1 : HessianGE m U) (h2 : HessianLE L U) (hp : HasPotential p U) :
    ∃ xs : V, IsMinOn U univ xs ∧ (∀ x, IsMinOn U univ x → x = xs) ∧
      Integrable (fun y => ‖y - xs‖ ^ 2) p.meas ∧ Integrable (fun y => ⟪y - xs, gradient U y⟫) p.meas ∧
      m * ∫ y, ‖y - xs‖ ^ 2 ∂p.meas ≤ ∫ y, ⟪y - xs, gradient U y⟫ ∂p.meas ∧
      ∫ y, ⟪y - xs, gradient U y⟫ ∂p.meas = Module.finrank ℝ V ∧
      ‖xs‖ ≤ R ∧
      Real.exp (-U xs) * (2 * Real.pi / L) ^ ((Module.finrank ℝ V : ℝ) / 2) ≤ ∫ y, Real.exp (-U y) ∧
      p.meas = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-U y) / ∫ z, Real.exp (-U z))) ∧
      (∀ y, Real.exp (-U y) / ∫ z, Real.exp (-U z) ≤
        (L / (2 * Real.pi)) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (-(m * ‖y - xs‖ ^ 2) / 2)) ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (4 * (m / 32) * ‖y‖ ^ 2)) ∂p.meas ≤
        ENNReal.ofReal ((2 * L / m) ^ ((Module.finrank ℝ V : ℝ) / 2) * Real.exp (m * R ^ 2 / 4)) := by
  have hL : 0 < L := hm.trans_le hmL
  obtain ⟨xs, hx, hu⟩ := existsUnique_isMinOn_target hm hU h1
  obtain ⟨a1, a2, a3⟩ := target_second_moment hm hL hU h1 h2 hp hx
  obtain ⟨b1, b2⟩ := target_density_le hm hL hU h1 h2 hx
  subst hR
  have i1 : MemLp (fun y : V => y - xs) 2 p.meas := p.memLp_id.sub (memLp_const xs)
  exact ⟨xs, hx, hu, i1.integrable_norm_pow (by norm_num), a1, a2, a3, norm_minimiser_le hm hL hU h1 h2 hp hx hd, b1, hp, b2,
    target_gaussian_moment_le hm hL hU h1 h2 hp hd⟩

end SGF

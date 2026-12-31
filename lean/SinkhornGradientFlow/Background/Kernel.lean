module
public import SinkhornGradientFlow.Background.Poisson
public import TauCeti.Analysis.Analytic.ExponentialIntegral
public import SinkhornGradientFlow.Defs.Basic

/-! # Gaussian superpositions and their derivatives

Support for Proposition 5.5 (manuscript, Section 5.4, "Truncation of the self factor", from line 6480). For
`f(y) = ∫ e^{-|y - Z|²/2} w dν` all derivatives are bounded by `∫ (1 + |Z - y|)^n e^{-|y - Z|²/2} |w| dν`, with a
constant that depends on `n` only. This covers the finite arrays, the periodic arrays and the heat integrals. -/

@[expose] public section
open MeasureTheory Filter Topology Set TauCeti
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Type*} [MeasurableSpace X]
  {ν : Measure X} {Z : X → V} {w : X → ℝ}

theorem gauss_pos (x : V) : 0 < gauss x := Real.exp_pos _
theorem gauss_le_one (x : V) : gauss x ≤ 1 := Real.exp_le_one_iff.2 (by simp; positivity)
theorem gauss_neg (x : V) : gauss (-x) = gauss x := by simp [gauss]
theorem gauss_sub_comm (x y : V) : gauss (x - y) = gauss (y - x) := by rw [← gauss_neg, neg_sub]
@[fun_prop] theorem continuous_gauss : Continuous (gauss : V → ℝ) := by unfold gauss; fun_prop
theorem contDiff_gauss {n : WithTop ℕ∞} : ContDiff ℝ n (gauss : V → ℝ) := by
  unfold gauss; exact (((contDiff_norm_sq ℝ).div_const 2).neg).exp

theorem gauss_add_sub (y h z : V) : gauss (y + h - z) = gauss h * (Real.exp ⟪h, z - y⟫ * gauss (y - z)) := by
  unfold gauss
  rw [← Real.exp_add, ← Real.exp_add]; congr 1
  have h1 : y + h - z = h - (z - y) := by abel
  rw [h1, norm_sub_sq_real, norm_sub_rev z y]; ring

/-- the derivatives of the Gaussian at the origin -/
theorem norm_iteratedFDeriv_gauss_zero_le (n : ℕ) : ‖iteratedFDeriv ℝ n (gauss : V → ℝ) 0‖ ≤ n ! := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) fun x : V => -(‖x‖ ^ 2 / 2) := (((contDiff_norm_sq ℝ).div_const 2).neg)
  have hd : fderiv ℝ (fun x : V => -(‖x‖ ^ 2 / 2)) = fun x => (-innerSL ℝ) x := by
    funext x
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).mul_const (2 : ℝ)⁻¹).neg
    refine HasFDerivAt.fderiv (h.congr_fderiv ?_)
    ext v; simp
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun x : V => -(‖x‖ ^ 2 / 2)) 0‖ ≤ 1 ^ i := by
    intro i hi _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [← norm_iteratedFDeriv_fderiv, hd, one_pow]
    rcases j with _ | j
    · simp
    · rw [← norm_iteratedFDeriv_fderiv]
      have : fderiv ℝ (fun x : V => (-innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) x) = fun _ => -innerSL ℝ := by
        funext x; exact ContinuousLinearMap.fderiv _
      rw [this]
      rcases j with _ | j
      · rw [norm_iteratedFDeriv_zero, norm_neg]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul, innerSL_apply_norm]
      · rw [iteratedFDeriv_const_of_ne (by lia)]; simp
  have h := norm_iteratedFDeriv_comp_le (g := Real.exp) (n := n) (N := (⊤ : ℕ∞)) Real.contDiff_exp hf
    (by exact_mod_cast le_top) (0 : V) (C := 1) (D := 1) (fun i _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]; simp) hD
  rw [mul_one, one_pow, mul_one] at h
  exact h

/-- derivatives of an exponential integral -/
theorem norm_iteratedFDeriv_expInt_le {T : X → V} (hT : AEStronglyMeasurable T ν) (hw : AEStronglyMeasurable w ν)
    {t : V} (h : Integrable (fun x ↦ Real.exp (⟪t, T x⟫ + ((1 : ℝ≥0) : ℝ) * ‖T x‖) * ‖w x‖) ν) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun t => ∫ x, Real.exp ⟪t, T x⟫ * w x ∂ν) t‖ ≤
      ∫ x, ‖T x‖ ^ k * (Real.exp ⟪t, T x⟫ * ‖w x‖) ∂ν := by
  have hI : Integrable (fun x => ‖T x‖ ^ k / k ! * (Real.exp ⟪t, T x⟫ * ‖w x‖)) ν :=
    h.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity), Real.exp_add, NNReal.coe_one, one_mul,
        mul_comm (Real.exp ⟪t, T x⟫) (Real.exp ‖T x‖), mul_assoc]
      gcongr; exact Real.pow_div_factorial_le_exp _ (norm_nonneg _) k)
  have h2 : (k ! : ℝ) * ∫ x, ‖T x‖ ^ k / k ! * (Real.exp ⟪t, T x⟫ * ‖w x‖) ∂ν =
      ∫ x, ‖T x‖ ^ k * (Real.exp ⟪t, T x⟫ * ‖w x‖) ∂ν := by
    rw [← integral_const_mul]; congr 1; funext x; field_simp
  have h0 : 0 ≤ ∫ x, ‖T x‖ ^ k / k ! * (Real.exp ⟪t, T x⟫ * ‖w x‖) ∂ν := integral_nonneg fun x => by positivity
  rw [← h2]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [(hasFPowerSeriesOnBall_exponentialIntegral hT hw zero_lt_one h).iteratedFDeriv_eq_sum_of_completeSpace]
  have key : ∀ σ : Equiv.Perm (Fin k), ‖exponentialIntegralSeries ν T w t k (fun i => v (σ i))‖ ≤
      (∫ x, ‖T x‖ ^ k / k ! * (Real.exp ⟪t, T x⟫ * ‖w x‖) ∂ν) * ∏ i, ‖v i‖ := by
    intro σ
    rw [exponentialIntegralSeries_apply hT hw zero_lt_one h, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hI.mul_const _) (ae_of_all _ fun y => ?_)
    have h1 : |∏ i, ⟪T y, v (σ i)⟫| ≤ ‖T y‖ ^ k * ∏ i, ‖v i‖ := by
      rw [Finset.abs_prod, ← Equiv.prod_comp σ fun i => ‖v i‖]
      calc _ ≤ ∏ i : Fin k, ‖T y‖ * ‖v (σ i)‖ :=
            Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_real_inner_le_norm _ _
        _ = _ := by rw [Finset.prod_mul_distrib]; simp
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs (_ / _), abs_div, Nat.abs_cast]
    calc _ ≤ Real.exp ⟪t, T y⟫ * ‖w y‖ * ((‖T y‖ ^ k * ∏ i, ‖v i‖) / k !) := by gcongr
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ => key σ).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring

/-- the superposition `y ↦ ∫ e^{-|y - Z|²/2} w dν` -/
def gconv (ν : Measure X) (Z : X → V) (w : X → ℝ) (y : V) : ℝ := ∫ x, gauss (y - Z x) * w x ∂ν

/-- the weight has all exponential moments relative to the Gaussian -/
def HasTail (ν : Measure X) (Z : X → V) (w : X → ℝ) : Prop :=
  AEStronglyMeasurable Z ν ∧ AEStronglyMeasurable w ν ∧
    ∀ r : ℝ, Integrable (fun x => Real.exp (r * ‖Z x‖) * (gauss (Z x) * ‖w x‖)) ν

theorem HasTail.integrable (h : HasTail ν Z w) (y : V) (r : ℝ) :
    Integrable (fun x => Real.exp (r * ‖Z x - y‖) * (gauss (y - Z x) * ‖w x‖)) ν := by
  obtain ⟨hZ, hw, hr⟩ := h
  have hg : AEStronglyMeasurable (fun x => gauss (y - Z x)) ν :=
    continuous_gauss.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hZ)
  refine ((hr (|r| + ‖y‖)).const_mul (Real.exp (|r| * ‖y‖))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by have := gauss_pos (y - Z x); positivity), ← mul_assoc, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  unfold gauss
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, norm_sub_sq_real]
  have h1 := real_inner_le_norm y (Z x)
  have h2 : r * ‖Z x - y‖ ≤ |r| * (‖Z x‖ + ‖y‖) := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg _)).trans ?_
    gcongr; exact norm_sub_le _ _
  nlinarith [sq_nonneg ‖y‖]

theorem gconv_shift (ν : Measure X) (Z : X → V) (w : X → ℝ) (y : V) : (fun t => gconv ν Z w (y + t)) =
    fun t => gauss t * ∫ x, Real.exp ⟪t, Z x - y⟫ * (gauss (y - Z x) * w x) ∂ν := by
  funext t
  rw [gconv, ← integral_const_mul]; congr 1; funext x; rw [gauss_add_sub]; ring

private theorem HasTail.envelope (h : HasTail ν Z w) (y t : V) :
    Integrable (fun x ↦ Real.exp (⟪t, Z x - y⟫ + ((1 : ℝ≥0) : ℝ) * ‖Z x - y‖) * ‖gauss (y - Z x) * w x‖) ν := by
  have hZ := h.1
  have hw := h.2.1
  have hg : AEStronglyMeasurable (fun x => gauss (y - Z x)) ν :=
    continuous_gauss.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hZ)
  refine (h.integrable y (‖t‖ + 1)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, Real.norm_of_nonneg (gauss_pos _).le]
  have := gauss_pos (y - Z x)
  gcongr
  rw [NNReal.coe_one, add_mul]
  gcongr
  exact real_inner_le_norm _ _

theorem analyticOnNhd_gconv (h : HasTail ν Z w) : AnalyticOnNhd ℝ (gconv ν Z w) univ := by
  intro y _
  have hZ := h.1
  have hw := h.2.1
  have hg : AEStronglyMeasurable (fun x => gauss (y - Z x)) ν :=
    continuous_gauss.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hZ)
  have h1 : AnalyticAt ℝ (fun t => gconv ν Z w (y + t)) 0 := by
    rw [gconv_shift ν Z w y]
    refine AnalyticAt.mul ?_ (hasFPowerSeriesOnBall_exponentialIntegral (T := fun x => Z x - y)
      (hZ.sub aestronglyMeasurable_const) (hg.mul hw) zero_lt_one (h.envelope y 0)).analyticAt
    exact (contDiff_gauss (n := ω)).contDiffAt.analyticAt
  have h2 : AnalyticAt ℝ (fun x : V => x - y) y := analyticAt_id.sub analyticAt_const
  have h3 := AnalyticAt.comp_of_eq h1 h2 (sub_self y)
  refine h3.congr (Eventually.of_forall fun x => ?_)
  simp

theorem contDiff_gconv (h : HasTail ν Z w) {n : WithTop ℕ∞} : ContDiff ℝ n (gconv ν Z w) :=
  (analyticOnNhd_gconv h).contDiff

/-- derivatives of a Gaussian superposition -/
theorem norm_iteratedFDeriv_gconv_le (h : HasTail ν Z w) (n : ℕ) (y : V) : ‖iteratedFDeriv ℝ n (gconv ν Z w) y‖ ≤
    2 ^ n * n ! * ∫ x, (1 + ‖Z x - y‖) ^ n * (gauss (y - Z x) * ‖w x‖) ∂ν := by
  have hZ := h.1
  have hw := h.2.1
  have hg : AEStronglyMeasurable (fun x => gauss (y - Z x)) ν :=
    continuous_gauss.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub hZ)
  have hI : ∀ k : ℕ, Integrable (fun x => (1 + ‖Z x - y‖) ^ k * (gauss (y - Z x) * ‖w x‖)) ν := fun k => by
    refine (h.integrable y k).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have := gauss_pos (y - Z x)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
    gcongr
    linarith [Real.add_one_le_exp ‖Z x - y‖]
  set L : V → ℝ := fun t => ∫ x, Real.exp ⟪t, Z x - y⟫ * (gauss (y - Z x) * w x) ∂ν with hL
  have hLc : ContDiff ℝ (⊤ : ℕ∞) L := by
    rw [contDiff_iff_contDiffAt]
    exact fun t => (hasFPowerSeriesOnBall_exponentialIntegral (T := fun x => Z x - y)
      (hZ.sub aestronglyMeasurable_const) (hg.mul hw) zero_lt_one (h.envelope y t)).analyticAt.contDiffAt
  have hLb : ∀ k ≤ n, ‖iteratedFDeriv ℝ k L 0‖ ≤ ∫ x, (1 + ‖Z x - y‖) ^ n * (gauss (y - Z x) * ‖w x‖) ∂ν := by
    intro k hk
    refine (norm_iteratedFDeriv_expInt_le (T := fun x => Z x - y) (hZ.sub aestronglyMeasurable_const) (hg.mul hw)
      (h.envelope y 0) k).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hI n) (ae_of_all _ fun x => ?_)
    have := gauss_pos (y - Z x)
    simp only [inner_zero_left, Real.exp_zero, one_mul, Pi.mul_apply, norm_mul, Real.norm_of_nonneg this.le]
    gcongr
    calc ‖Z x - y‖ ^ k ≤ (1 + ‖Z x - y‖) ^ k := by gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg (Z x - y)]) hk
  have h1 : iteratedFDeriv ℝ n (gconv ν Z w) y = iteratedFDeriv ℝ n (fun t => gauss t * L t) 0 := by
    have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := gconv ν Z w) n y
    have h2 := this 0
    rw [add_zero] at h2
    rw [← h2, gconv_shift ν Z w y]
  rw [h1]
  refine (norm_iteratedFDeriv_mul_le (N := (⊤ : ℕ∞)) contDiff_gauss hLc 0 (by exact_mod_cast le_top)).trans ?_
  set B := ∫ x, (1 + ‖Z x - y‖) ^ n * (gauss (y - Z x) * ‖w x‖) ∂ν
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * n ! * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range_succ_iff.1 hi
        gcongr
        · exact (norm_iteratedFDeriv_gauss_zero_le i).trans (by exact_mod_cast Nat.factorial_le hi')
        · exact hLb _ (Nat.sub_le _ _)
    _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
        exact_mod_cast Nat.sum_range_choose n
end SGF

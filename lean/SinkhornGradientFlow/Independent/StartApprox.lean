module

public import SinkhornGradientFlow.Independent.StartApproxI

/-! # The bounded approximate trajectory (lines 17157 to 17373) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- `approx_trajectory` together with the sign of the residual bound -/
theorem approx_trajectory_nonneg {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀)
    (K : ℝ) : ∃ C t₀ α₀ : ℝ, 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ w, IsScalar B t w → ∀ α, 0 < α → α < α₀ → ∀ Ws : ℝ → EuclideanSpace ℝ ι, Measurable Ws → (∀ u, Ws (-u) = Ws u) →
      ∫ u, Ws u ∂gaussianReal 0 1 = 0 → eLpNorm Ws 40 (gaussianReal 0 1) ≤ ENNReal.ofReal K → ∀ κ > 0, ∀ᶠ T in atTop, ∃ m, IsProfile m κ ∧
        B - w T ≤ α ^ (1.4 : ℝ) ∧ ∀ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)),
          HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) → ∃ vh vh₁ R, IsApproxPath ε p' w T vh vh₁ R ∧ (∀ s, 0 ≤ R s) ∧
            (∀ τ ≤ T, ∀ u, ‖vh τ u‖ ≤ 2 * α ^ (0.95 : ℝ)) ∧
            √(∫ u, ‖vh T u - α • Ws u‖ ^ 2 ∂gaussianReal 0 1) ≤ C * α ^ (1.4 : ℝ) ∧
            IntegrableOn (fun s => Real.exp (0.91⁻¹ * (T - s)) * R s) (Iic T) ∧
            ∫ s in Iic T, Real.exp (0.91⁻¹ * (T - s)) * R s ≤ C * α ^ (1.425 : ℝ) ∧
            ∃ CT, ∀ τ ≤ 0, √(∫ u, ‖vh τ u‖ ^ 2 ∂gaussianReal 0 1) ≤ CT * Real.exp (2 * B ^ 2 * τ) := by
  set K1 := max K 0 with hK1
  have K10 : 0 ≤ K1 := le_max_right _ _
  obtain ⟨Cp, t₁, t10, pb⟩ := profile_bounds (ι := ι) hB hB1 hB2 hθ K1
  obtain ⟨Ct, tp⟩ := truncated_profile ι hB1 hB2
  obtain ⟨Cr, t₂, δ₀, κ₀, t20, δ00, κ00, res⟩ := residual_estimate (ι := ι) (K₀ := K₀) hB hB1 hB2 hθ hc₀
  obtain ⟨t₃, t30, ode⟩ := profile_ode (ι := ι) hB hB1 hB2 hθ
  obtain ⟨t₄, t40, ri⟩ := response_integral hB hB1 hB2 hθ
  set av := |Cr (Ct Cp)| with hav
  have av0 : 0 ≤ av := abs_nonneg _
  set L := (0.91 : ℝ)⁻¹ with hL
  have L1 : 1 ≤ L := by
    rw [hL]
    norm_num
  have L11 : L ≤ 1.099 := by
    rw [hL]
    norm_num
  set c1 := 0.99 * 1.425 - L with hc1
  have c10 : 0 < c1 := by
    rw [hc1]
    norm_num at L11 ⊢ <;> linarith
  set δm := min 1 (δ₀ / 2) with hδm
  have δm0 : 0 < δm := lt_min one_pos (half_pos δ00)
  refine ⟨max (|Ct Cp| + 1) (2 * av / c1 + 1), min t₁ (min t₂ (min t₃ (min t₄ 1))), δm ^ 2,
    lt_min t10 (lt_min t20 (lt_min t30 (lt_min t40 one_pos))), pow_pos δm0 2, ?_⟩
  intro t t0 tt ε hε p r hp w hw α α0 αlt Ws mWs evWs cenWs nWs κ κpos
  have tt1 : t < t₁ := tt.trans_le (min_le_left _ _)
  have tt2 : t < t₂ := tt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have tt3 : t < t₃ := tt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have tt4 : t < t₄ :=
    tt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have t1 : t ≤ 1 :=
    (tt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))).le
  have α1 : α ≤ 1 := by
    have h : δm ^ 2 ≤ 1 := pow_le_one₀ δm0.le (min_le_left _ _)
    exact αlt.le.trans h
  have αI : α ∈ Ioc (0 : ℝ) 1 := ⟨α0, α1⟩
  have α95 : 2 * α ^ (0.95 : ℝ) ≤ δ₀ := by
    have h1 : α ^ (0.95 : ℝ) ≤ α ^ ((2 : ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_ge α0 α1 (by norm_num)
    have h2 : α ^ ((2 : ℝ)⁻¹) ≤ δm := by
      refine (Real.rpow_le_rpow α0.le αlt.le (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast δm 2, ← Real.rpow_mul δm0.le]
      norm_num
    have h3 : δm ≤ δ₀ / 2 := min_le_right _ _
    linarith
  -- the polynomial approximation
  have LWs : MemLp Ws 40 (gaussianReal 0 1) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (nWs.trans_lt ENNReal.ofReal_lt_top)
  set η := min 1 (α ^ (0.4 : ℝ)) with hη
  have η0 : 0 < η := lt_min one_pos (Real.rpow_pos_of_pos α0 _)
  obtain ⟨N, a, poly⟩ := (polynomial_dense Ws (Or.inr rfl) LWs η0).2 evWs cenWs
  have nW : eLpNorm (hermSum N a) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (K1 + 1) := by
    have e : hermSum N a = Ws - fun u => Ws u - hermSum N a u := by
      funext u
      simp
    rw [e, ENNReal.ofReal_add K10 zero_le_one]
    refine (eLpNorm_sub_le (by norm_num)).trans (add_le_add ?_ ?_)
    · exact nWs.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact poly.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨τs, Cs, τs0, bounds⟩ := pb t t0 tt1 w hw N a nW
  set bv := |Cr (Ct Cs)| with hbv
  have bv0 : 0 ≤ bv := abs_nonneg _
  -- the input
  have coef : ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧ (1 ≤ j → ∀ T, 0 ≤ T → c * Real.exp (0.99 * T) ≤ respI θ₀ B t w (2 * j) T) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨c, C, c0, h⟩ := ri t t0 tt4 w hw j hj
      exact ⟨c, c0, fun _ T T0 => (h T).2.2.2.1 T0⟩
    · exact ⟨1, one_pos, fun h => absurd h hj⟩
  choose cj cj0 cjb using coef
  set K' := ∑ j ∈ Finset.Icc 1 N, ‖a j‖ / cj j with hK'
  obtain ⟨Cm, T₀, smooth⟩ := smooth_input (ι := ι) N K'
  set κT := fun T : ℝ => Cm * (1 + T) ^ Cm * α * Real.exp (-0.99 * T) with hκT
  obtain ⟨-, -, w', w0, dw, uniq, mem, sm, -, limtop, -⟩ := scalar_trajectory hB t0
  have ew : w = w' := uniq w hw.start hw.deriv
  obtain ⟨Kw, Kw0, hKw⟩ := isScalar_le_exp hB t0 hw
  set Mw := B ^ 2 + Kw ^ 2 with hMw
  set d := L - 0.99 * 0.95 with hd
  have d0 : 0 ≤ d := by
    rw [hd]
    norm_num at L1 ⊢ <;> linarith
  have d9 : d < 0.9 := by
    rw [hd]
    norm_num at L11 ⊢ <;> linarith
  set E1 := fun T : ℝ => B ^ 2 * Mw * Real.exp (-4 * T) * (Real.exp (L * T) * (1 / (2 - L) + T)) with hE1
  set E2 := fun T : ℝ => κT T * (Real.exp (d * T) * (1 / (0.9 - d) + T)) with hE2
  set E4 := fun T : ℝ => α ^ (1.425 : ℝ) * (Real.exp (-(c1 * (T - τs))) / c1) with hE4
  have lκ : Tendsto κT atTop (𝓝 0) := by
    have h := (tendsto_pow_exp (Cm - 1) 1 (c := 0.99) (by norm_num)).const_mul (Cm * α)
    rw [mul_zero] at h
    refine h.congr' ((eventually_ge_atTop 0).mono fun T T0 => ?_)
    have T1 : 0 < 1 + T := by linarith
    have e : (1 + T) ^ (Cm - 1) * (T + 1) = (1 + T) ^ Cm := by
      rw [add_comm T 1, ← Real.rpow_add_one T1.ne', sub_add_cancel]
    simp only [hκT]
    rw [e, neg_mul]
    ring
  have l1 : Tendsto E1 atTop (𝓝 0) := by
    have c4 : 0 < 4 - L := by
      norm_num at L11 ⊢ <;> linarith
    have h := (tendsto_pow_exp 0 (1 / (2 - L)) c4).const_mul (B ^ 2 * Mw)
    rw [mul_zero] at h
    refine h.congr fun T => ?_
    have e : Real.exp (-((4 - L) * T)) = Real.exp (-4 * T) * Real.exp (L * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [hE1]
    rw [Real.rpow_zero, e]
    ring
  have l2 : Tendsto E2 atTop (𝓝 0) := by
    have c4 : 0 < 0.99 - d := by
      norm_num at d9 ⊢ <;> linarith
    have h := (tendsto_pow_exp Cm (1 / (0.9 - d)) c4).const_mul (Cm * α)
    rw [mul_zero] at h
    refine h.congr fun T => ?_
    have e : Real.exp (-((0.99 - d) * T)) = Real.exp (-0.99 * T) * Real.exp (d * T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [hE2, hκT]
    rw [e]
    ring
  have l4 : Tendsto E4 atTop (𝓝 0) := by
    have s : Tendsto (fun T : ℝ => c1 * (T - τs)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-τs) tendsto_id).const_mul_atTop c10
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp s).div_const c1).const_mul (α ^ (1.425 : ℝ))
    rw [zero_div, mul_zero] at h
    exact h
  have lsum : Tendsto (fun T => (av + bv) * (E1 T + E2 T) + 2 * bv * E4 T) atTop (𝓝 0) := by
    have h := ((l1.add l2).const_mul (av + bv)).add (l4.const_mul (2 * bv))
    rw [add_zero, mul_zero, mul_zero, add_zero] at h
    exact h
  have wev : ∀ᶠ T in atTop, B - w T ≤ α ^ (1.4 : ℝ) := by
    have h : Tendsto w atTop (𝓝 B) := by
      rw [ew]
      exact limtop
    have l : B - α ^ (1.4 : ℝ) < B := sub_lt_self _ (Real.rpow_pos_of_pos α0 _)
    exact (h.eventually_const_le l).mono fun T hT => by linarith
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop T₀, eventually_gt_atTop τs,
    lκ.eventually_le_const (lt_min κpos κ00), wev,
    lsum.eventually_le_const (Real.rpow_pos_of_pos α0 (1.425 : ℝ))] with T T1 TT₀ Tτs κle wT small
  have T0 : 0 ≤ T := zero_le_one.trans T1.le
  set mc := fun j => (α / respI θ₀ B t w (2 * j) T) • a j with hmc
  have mcb : ∀ j ∈ Finset.Icc 1 N, ‖mc j‖ ≤ K' * α * Real.exp (-0.99 * T) := by
    intro j hj
    have j1 := (Finset.mem_Icc.1 hj).1
    have low := cjb j j1 T T0
    have pos : 0 < cj j * Real.exp (0.99 * T) := mul_pos (cj0 j) (Real.exp_pos _)
    have Ip := pos.trans_le low
    have e : ‖mc j‖ = α * ‖a j‖ / respI θ₀ B t w (2 * j) T := by
      simp only [hmc]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg α0.le Ip.le), div_mul_eq_mul_div]
    have h1 : ‖mc j‖ ≤ α * ‖a j‖ / (cj j * Real.exp (0.99 * T)) := by
      rw [e]
      exact div_le_div_of_nonneg_left (mul_nonneg α0.le (norm_nonneg _)) pos low
    have h2 : α * ‖a j‖ / (cj j * Real.exp (0.99 * T)) = ‖a j‖ / cj j * α * Real.exp (-0.99 * T) := by
      rw [neg_mul, Real.exp_neg]
      have := (cj0 j).ne'
      field_simp
    have h3 : ‖a j‖ / cj j ≤ K' := by
      rw [hK']
      exact Finset.single_le_sum (f := fun j => ‖a j‖ / cj j) (fun i _ => div_nonneg (norm_nonneg _) (cj0 i).le) hj
    refine (h1.trans_eq h2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 α0.le) (Real.exp_pos _).le
  obtain ⟨m, prof, approx⟩ := smooth T TT₀ α αI mc mcb
  have mono : ∀ k', κT T ≤ k' → IsProfile m k' := fun k' h =>
    ⟨prof.analytic, prof.even, prof.centered, fun k hk x => (prof.bound k hk x).trans h⟩
  have mb : ∀ x, ‖m x‖ ≤ κT T := fun x => by
    have h := prof.bound 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero] at h
  have κT0 : 0 ≤ κT T := (norm_nonneg _).trans (mb 0)
  refine ⟨m, mono κ (κle.trans (min_le_left _ _)), wT, fun p' dens => ?_⟩
  -- the profile
  set v := profile θ₀ B t w N a α T with hv
  set v₁ := profileRate θ₀ B t w N a α T with hv₁
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (hw.deriv x).continuousAt
  have cco : Continuous fun s => corrF (t * w s * B) := continuous_corrF.comp ((continuous_const.mul cw).mul continuous_const)
  have cdd : Continuous fun s => corrF (t * w s ^ 2) := continuous_corrF.comp (continuous_const.mul (cw.pow 2))
  have cI : ∀ j ∈ Finset.Icc 1 N, Continuous (respI θ₀ B t w (2 * j)) := fun j hj => by
    obtain ⟨c, C, -, h⟩ := ri t t0 tt4 w hw j (Finset.mem_Icc.1 hj).1
    exact continuous_iff_continuousAt.2 fun x => (h x).2.2.1.continuousAt
  have ceig : ∀ n : ℕ, Continuous (eigenAt θ₀ B t w n) := fun n => by
    unfold eigenAt eigen
    exact (continuous_const.mul (continuous_const.sub (cco.pow _))).sub (continuous_const.mul (cdd.pow _))
  have veq : ∀ τ u, v τ u = ∑ j ∈ Finset.Icc 1 N, He (2 * j) u •
      ((respI θ₀ B t w (2 * j) τ * (α / respI θ₀ B t w (2 * j) T)) • a j) := fun τ u => rfl
  have v₁eq : ∀ τ u, v₁ τ u = ∑ j ∈ Finset.Icc 1 N, He (2 * j) u •
      (((eigenAt θ₀ B t w (2 * j) τ * respI θ₀ B t w (2 * j) τ + t⁻¹ * corrF (t * w τ * B) ^ (2 * j)) *
        (α / respI θ₀ B t w (2 * j) T)) • a j) := by
    intro τ u
    refine ((ode t t0 tt3 w hw N a α T).2 τ u).unique ?_
    have f : (fun s => profile θ₀ B t w N a α T s u) = fun s => ∑ j ∈ Finset.Icc 1 N, He (2 * j) u •
        ((respI θ₀ B t w (2 * j) s * (α / respI θ₀ B t w (2 * j) T)) • a j) := rfl
    rw [f]
    refine HasDerivAt.fun_sum fun j hj => ?_
    obtain ⟨c, C, -, h⟩ := ri t t0 tt4 w hw j (Finset.mem_Icc.1 hj).1
    exact (((h τ).2.2.1.mul_const _).smul_const (a j)).const_smul (He (2 * j) u)
  have cv : Continuous (Function.uncurry v) := by
    have e : Function.uncurry v = fun z : ℝ × ℝ => ∑ j ∈ Finset.Icc 1 N, He (2 * j) z.2 •
        ((respI θ₀ B t w (2 * j) z.1 * (α / respI θ₀ B t w (2 * j) T)) • a j) := funext fun z => veq z.1 z.2
    rw [e]
    refine continuous_finsetSum _ fun j hj => ?_
    exact ((continuous_He _).comp continuous_snd).smul
      ((((cI j hj).comp continuous_fst).mul continuous_const).smul continuous_const)
  have cv₁ : Continuous (Function.uncurry v₁) := by
    have e : Function.uncurry v₁ = fun z : ℝ × ℝ => ∑ j ∈ Finset.Icc 1 N, He (2 * j) z.2 •
        (((eigenAt θ₀ B t w (2 * j) z.1 * respI θ₀ B t w (2 * j) z.1 + t⁻¹ * corrF (t * w z.1 * B) ^ (2 * j)) *
          (α / respI θ₀ B t w (2 * j) T)) • a j) := funext fun z => v₁eq z.1 z.2
    rw [e]
    refine continuous_finsetSum _ fun j hj => ?_
    have a1 := (ceig (2 * j)).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have a2 := (cI j hj).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have a3 := (cco.pow (2 * j)).comp (continuous_fst (X := ℝ) (Y := ℝ))
    exact ((continuous_He _).comp continuous_snd).smul
      (((((a1.mul a2).add (continuous_const.mul a3)).mul continuous_const)).smul continuous_const)
  have dv : ∀ τ u, HasDerivAt (fun s => v s u) (v₁ τ u) τ := (ode t t0 tt3 w hw N a α T).2
  have vev : ∀ τ u, v τ (-u) = v τ u := fun τ u => by
    rw [veq, veq]
    exact Finset.sum_congr rfl fun j _ => by rw [He_neg_even]
  have vcen : ∀ τ, ∫ u, v τ u ∂gaussianReal 0 1 = 0 := fun τ => integral_hermSum _ _
  have prof_bd : ∀ τ ≤ T, eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1) ≤
      ENNReal.ofReal ((if τs ≤ τ then Cp else Cs) * ell B α T τ) := fun τ τT => bounds α α0 T T1 τ τT
  have ite_le : ∀ τ : ℝ, (if τs ≤ τ then Cp else Cs) ≤ |Cp| + |Cs| := fun τ => by
    split_ifs
    · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have loc : ∀ r, ∃ M : ℝ, ∀ τ ∈ Icc r T,
      eLpNorm (v τ) 40 (gaussianReal 0 1) + eLpNorm (v₁ τ) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal M := by
    intro r
    refine ⟨(|Cp| + |Cs|) * α, fun τ hτ => (prof_bd τ hτ.2).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul (ite_le τ) (ell_le α0.le hτ.2) (ell_nonneg α0.le) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  obtain ⟨vh, vh₁, mvh, mvh₁, pt, prim, err⟩ := tp α αI T v v₁ cv cv₁ dv vev vcen loc
  have err1 := err Cp (Ioo τs T) (fun τ h => h.2.le) fun τ h => by
    have := prof_bd τ h.2.le
    rwa [ite_eq_left h.1.le] at this
  have err2 := err Cs (Iio τs) (fun τ h => (h.trans Tτs).le) fun τ h => by
    have := prof_bd τ (h.trans Tτs).le
    rwa [ite_eq_right (not_le.2 h)] at this
  have mvhτ : ∀ τ, Measurable (vh τ) := fun τ => mvh.comp (measurable_const.prodMk measurable_id)
  have cvτ : ∀ τ, Continuous (v τ) := fun τ => cv.comp (continuous_const.prodMk continuous_id)
  have cvh : ∀ τ ≤ T, ∀ u, ContinuousWithinAt (fun s => vh s u) (Iic τ) τ := by
    intro τ τT u
    have l : τ - 1 ≤ τ := by linarith
    have ii := (prim (τ - 1) τ u l τT).1
    have c := intervalIntegral.continuousOn_primitive_interval (a := τ - 1) (b := τ) (μ := volume)
      (f := fun s => vh₁ s u) (by
        rw [uIcc_of_le l]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le l).1 ii)
    rw [uIcc_of_le l] at c
    have h : ContinuousWithinAt (fun s => vh (τ - 1) u + ∫ x in (τ - 1)..s, vh₁ x u) (Icc (τ - 1) τ) τ :=
      (continuousWithinAt_const).add (c τ (right_mem_Icc.2 l))
    have h' : ContinuousWithinAt (fun s => vh s u) (Icc (τ - 1) τ) τ :=
      h.congr (fun s hs => (prim (τ - 1) s u hs.1 (hs.2.trans τT)).2)
        (prim (τ - 1) τ u l τT).2
    exact h'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
  have point : ∀ τ ≤ T, ∀ A M : ℝ, A < τ → (∀ᵐ s : ℝ, s ∈ Ioo A τ →
      eLpNorm (fun u => vh s u - v s u) 2 (gaussianReal 0 1) +
        eLpNorm (fun u => vh₁ s u - v₁ s u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (M * ell B α T s ^ (1.95 : ℝ))) →
      eLpNorm (fun u => vh τ u - v τ u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (M * ell B α T τ ^ (1.95 : ℝ)) := by
    intro τ τT A M Aτ h
    refine eLpNorm_le_of_ae_left Aτ (f := fun s u => vh s u - v s u) (b := fun s => M * ell B α T s ^ (1.95 : ℝ))
      (fun s => ((mvhτ s).sub (cvτ s).measurable).aestronglyMeasurable) (fun u => ?_)
      (continuous_const.mul ((continuous_ell B α T).rpow_const fun _ => Or.inr (by norm_num)))
      (h.mono fun s hs m => le_self_add.trans (hs m))
    exact (cvh τ τT u).sub (dv τ u).continuousAt.continuousWithinAt
  -- the residual
  set G := fun τ => ell B α T τ ^ (1.95 : ℝ) + t⁻¹ * corrF (t * w τ * B) ^ 2 * Real.exp (-4 * T) +
    ell B α T τ ^ (1.425 : ℝ) + ell B α T τ ^ (0.95 : ℝ) * κT T with hG
  set R := fun τ => (if τs ≤ τ then av else bv) * G τ with hR
  have G0 : ∀ τ, 0 ≤ G τ := fun τ => by
    have l0 : 0 ≤ ell B α T τ := ell_nonneg α0.le
    have a1 := Real.rpow_nonneg l0 (1.95 : ℝ)
    have a2 : 0 ≤ t⁻¹ * corrF (t * w τ * B) ^ 2 * Real.exp (-4 * T) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 t0.le) (sq_nonneg _)) (Real.exp_pos _).le
    have a3 := Real.rpow_nonneg l0 (1.425 : ℝ)
    have a4 := mul_nonneg (Real.rpow_nonneg l0 (0.95 : ℝ)) κT0
    positivity
  have path : IsApproxPath ε p' w T vh vh₁ R := by
    refine ⟨mvh, mvh₁, fun τ τT => (pt τ τT).1, fun τ τT => (pt τ τT).2.1, prim, ?_⟩
    have ne : ∀ x : ℝ, ∀ᵐ τ : ℝ, τ ≠ x := fun x => by simp [ae_iff]
    filter_upwards [err1, err2, ne τs, ne T] with τ h1 h2 n1 n2 τT q hq
    have τT' : τ < T := lt_of_le_of_ne τT n2
    have l95 : ell B α T τ ^ (0.95 : ℝ) ≤ α ^ (0.95 : ℝ) :=
      Real.rpow_le_rpow (ell_nonneg α0.le) (ell_le α0.le τT) (by norm_num)
    have small : 2 * ell B α T τ ^ (0.95 : ℝ) ≤ δ₀ := (mul_le_mul_of_nonneg_left l95 zero_le_two).trans α95
    have main : ∀ M : ℝ, eLpNorm (fun u => vh τ u - v τ u) 2 (gaussianReal 0 1) +
        eLpNorm (fun u => vh₁ τ u - v₁ τ u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (M * ell B α T τ ^ (1.95 : ℝ)) →
        eLpNorm (fun u => withLast (vh₁ τ u) (deriv w τ * u) - ε.1 • velocity ε q p' (withLast (vh τ u) (w τ * u))) 2
          (gaussianReal 0 1) ≤ ENNReal.ofReal (|Cr M| * G τ) := by
      intro M hM
      have h := res t t0 tt2 ε hε p p' r hp m (κT T) (mono κ₀ (κle.trans (min_le_right _ _))) mb dens w hw N a α αI
        T T1 approx M τ (vh τ) (vh₁ τ) τT (mvhτ τ) (pt τ τT).1 (pt τ τT).2.1 small (pt τ τT).2.2 hM q hq
      exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (G0 τ)))
    rcases lt_or_gt_of_ne n1 with h | h
    · simp only [hR]
      rw [ite_eq_right (not_le.2 h)]
      exact main _ (h2 h)
    · simp only [hR]
      rw [ite_eq_left h.le]
      exact main _ (h1 ⟨h, τT'⟩)
  have vhb : ∀ τ ≤ T, ∀ u, ‖vh τ u‖ ≤ 2 * α ^ (0.95 : ℝ) := fun τ τT u =>
    ((pt τ τT).2.2 u).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ell_nonneg α0.le) (ell_le α0.le τT) (by norm_num)) zero_le_two)
  have Lvh : ∀ τ ≤ T, MemLp (vh τ) 2 (gaussianReal 0 1) := fun τ τT =>
    (memLp_const (2 * α ^ (0.95 : ℝ))).mono' (mvhτ τ).aestronglyMeasurable (.of_forall (vhb τ τT))
  have toR : ∀ (f : ℝ → EuclideanSpace ℝ ι) (C : ℝ), MemLp f 2 (gaussianReal 0 1) → 0 ≤ C →
      eLpNorm f 2 (gaussianReal 0 1) ≤ ENNReal.ofReal C → √(∫ u, ‖f u‖ ^ 2 ∂gaussianReal 0 1) ≤ C :=
    fun f C Lf C0 h => by
      rw [eLpNorm_two_eq Lf] at h
      exact (ENNReal.ofReal_le_ofReal_iff C0).1 h
  -- the end of the trajectory
  have endb : √(∫ u, ‖vh T u - α • Ws u‖ ^ 2 ∂gaussianReal 0 1) ≤ (|Ct Cp| + 1) * α ^ (1.4 : ℝ) := by
    have pT := point T le_rfl τs (Ct Cp) Tτs err1
    have vT : v T = fun u => α • hermSum N a u := (ode t t0 tt3 w hw N a α T).1
    have mW : AEStronglyMeasurable Ws (gaussianReal 0 1) := mWs.aestronglyMeasurable
    have L2W : MemLp Ws 2 (gaussianReal 0 1) := LWs.mono_exponent (by norm_num)
    have Lf : MemLp (fun u => vh T u - α • Ws u) 2 (gaussianReal 0 1) := (Lvh T le_rfl).sub (L2W.const_smul α)
    have nn : 0 ≤ (|Ct Cp| + 1) * α ^ (1.4 : ℝ) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg α0.le _)
    refine toR _ _ Lf nn ?_
    have e : (fun u => vh T u - α • Ws u) = (fun u => vh T u - v T u) + α • fun u => hermSum N a u - Ws u := by
      funext u
      rw [Pi.add_apply, Pi.smul_apply, vT, smul_sub]
      abel
    have d2 : eLpNorm (fun u => hermSum N a u - Ws u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (α ^ (0.4 : ℝ)) := by
      change eLpNorm (hermSum N a - Ws) 2 (gaussianReal 0 1) ≤ _
      rw [eLpNorm_sub_comm]
      have h : eLpNorm (Ws - hermSum N a) 2 (gaussianReal 0 1) ≤ eLpNorm (Ws - hermSum N a) 40 (gaussianReal 0 1) :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      exact h.trans (poly.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have l195 : ell B α T T ^ (1.95 : ℝ) ≤ α ^ (1.4 : ℝ) :=
      (Real.rpow_le_rpow (ell_nonneg α0.le) (ell_le α0.le le_rfl) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_ge α0 α1 (by norm_num))
    have a1 : eLpNorm (fun u => vh T u - v T u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (|Ct Cp| * α ^ (1.4 : ℝ)) :=
      pT.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self _) l195
        (Real.rpow_nonneg (ell_nonneg α0.le) _) (abs_nonneg _)))
    have a2 : eLpNorm (α • fun u => hermSum N a u - Ws u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (α ^ (1.4 : ℝ)) := by
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg α0.le]
      refine (mul_le_mul_right d2 _).trans_eq ?_
      rw [← ENNReal.ofReal_mul α0.le]
      congr 1
      rw [show (1.4 : ℝ) = 1 + 0.4 by norm_num, Real.rpow_add α0, Real.rpow_one]
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add a1 a2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg α0.le _)) (Real.rpow_nonneg α0.le _),
      add_mul, one_mul]
  -- the tail
  have tailb : ∃ CT, ∀ τ ≤ 0, √(∫ u, ‖vh τ u‖ ^ 2 ∂gaussianReal 0 1) ≤ CT * Real.exp (2 * B ^ 2 * τ) := by
    refine ⟨|Ct Cs| + (|Cp| + |Cs|), fun τ τ0 => ?_⟩
    have ττs : τ ≤ τs := τ0.trans τs0
    have τT : τ ≤ T := ττs.trans Tτs.le
    have C0 : 0 ≤ |Ct Cs| + (|Cp| + |Cs|) := by positivity
    have pτ := point τ τT (τ - 1) (Ct Cs) (by linarith)
      (err2.mono fun s hs m => hs (lt_of_lt_of_le m.2 ττs))
    have l0 : 0 ≤ ell B α T τ := ell_nonneg α0.le
    have l1 : ell B α T τ ≤ 1 := (ell_le α0.le τT).trans α1
    have lexp : ell B α T τ ≤ Real.exp (2 * B ^ 2 * τ) := by
      have h : ell B α T τ ≤ 1 * Real.exp (-0.99 * (T - τ)) * Real.exp ((2 * B ^ 2 - 0.99) * τ) := by
        unfold ell
        refine mul_le_mul (mul_le_mul_of_nonneg_right α1 (Real.exp_pos _).le) (min_le_right _ _)
          (le_min zero_le_one (Real.exp_pos _).le) (mul_nonneg zero_le_one (Real.exp_pos _).le)
      refine h.trans ?_
      rw [one_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have a1 : eLpNorm (fun u => vh τ u - v τ u) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (|Ct Cs| * ell B α T τ) := by
      refine pτ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg l0 _) (abs_nonneg _)))
      refine (Real.rpow_le_rpow_of_exponent_ge' l0 l1 zero_le_one (show (1 : ℝ) ≤ 1.95 by norm_num)).trans_eq ?_
      exact Real.rpow_one _
    have a2 : eLpNorm (v τ) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal ((|Cp| + |Cs|) * ell B α T τ) := by
      refine (eLpNorm_le_eLpNorm_of_exponent_le (show (2 : ℝ≥0∞) ≤ 40 by norm_num)).trans ?_
      refine le_self_add.trans ((prof_bd τ τT).trans (ENNReal.ofReal_le_ofReal ?_))
      exact mul_le_mul_of_nonneg_right (ite_le τ) l0
    have h := toR (vh τ) _ (Lvh τ τT) (mul_nonneg C0 l0) (by
      have e : vh τ = (fun u => vh τ u - v τ u) + v τ := by
        funext u
        simp
      rw [e]
      refine (eLpNorm_add_le one_le_two).trans ?_
      refine (add_le_add a1 a2).trans_eq ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) l0)
        (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) l0), ← add_mul])
    exact h.trans (mul_le_mul_of_nonneg_left lexp C0)
  obtain ⟨iR, intR⟩ := residual_integral (κv := κT T) hB hB1 t0 t1 α0 α1 T0 Tτs av0 bv0 κT0 cw hw.mem hKw small
  have Rnn : ∀ s, 0 ≤ R s := fun s => by
    refine mul_nonneg ?_ (G0 s)
    split_ifs
    exacts [av0, bv0]
  refine ⟨vh, vh₁, R, path, Rnn, vhb, ?_, iR, ?_, tailb⟩
  · exact endb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg α0.le _))
  · exact intR.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg α0.le _))

/-- **l. 17157–17373 together**: for every even centred `W_*` with `‖W_*‖_40 ≤ K` and every tolerance `κ` there is, for all large
`T`, an input `m` with an approximate trajectory that ends near `(α W_*(U), BU)` and has a small integrated residual -/
theorem approx_trajectory {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀)
    (K : ℝ) : ∃ C t₀ α₀ : ℝ, 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ w, IsScalar B t w → ∀ α, 0 < α → α < α₀ → ∀ Ws : ℝ → EuclideanSpace ℝ ι, Measurable Ws → (∀ u, Ws (-u) = Ws u) →
      ∫ u, Ws u ∂gaussianReal 0 1 = 0 → eLpNorm Ws 40 (gaussianReal 0 1) ≤ ENNReal.ofReal K → ∀ κ > 0, ∀ᶠ T in atTop, ∃ m, IsProfile m κ ∧
        B - w T ≤ α ^ (1.4 : ℝ) ∧ ∀ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)),
          HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) → ∃ vh vh₁ R, IsApproxPath ε p' w T vh vh₁ R ∧
            (∀ τ ≤ T, ∀ u, ‖vh τ u‖ ≤ 2 * α ^ (0.95 : ℝ)) ∧
            √(∫ u, ‖vh T u - α • Ws u‖ ^ 2 ∂gaussianReal 0 1) ≤ C * α ^ (1.4 : ℝ) ∧
            IntegrableOn (fun s => Real.exp (0.91⁻¹ * (T - s)) * R s) (Iic T) ∧
            ∫ s in Iic T, Real.exp (0.91⁻¹ * (T - s)) * R s ≤ C * α ^ (1.425 : ℝ) ∧
            ∃ CT, ∀ τ ≤ 0, √(∫ u, ‖vh τ u‖ ^ 2 ∂gaussianReal 0 1) ≤ CT * Real.exp (2 * B ^ 2 * τ) := by
  obtain ⟨C, t₀, α₀, t00, α00, h⟩ := approx_trajectory_nonneg (ι := ι) (K₀ := K₀) hB hB1 hB2 hθ hc₀ K
  refine ⟨C, t₀, α₀, t00, α00, fun t t0 tt ε hε p r hp w hw α α0 αlt Ws m1 m2 m3 m4 κ κ0 => ?_⟩
  refine (h t t0 tt ε hε p r hp w hw α α0 αlt Ws m1 m2 m3 m4 κ κ0).mono fun T ⟨m, prof, wT, q⟩ =>
    ⟨m, prof, wT, fun p' dens => ?_⟩
  obtain ⟨vh, vh₁, R, path, -, rest⟩ := q p' dens
  exact ⟨vh, vh₁, R, path, rest⟩

end SGF.StartText

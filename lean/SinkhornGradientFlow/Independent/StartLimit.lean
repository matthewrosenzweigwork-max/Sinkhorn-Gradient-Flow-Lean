module

public import SinkhornGradientFlow.Independent.StartEarlyL

/-! # The state at the time `τ_u` for the curve from `σ(G,U)` (lines 17377 to 17398 and 17461 to 17479) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- **l. 17377–17398 and 17461–17479**: at the time `τ_u` the curve from `σ(G,U)` is so close to `(v̂(τ_u), u_σ U)` that the
distance, multiplied by `e^{L(T-τ_u)}`, tends to zero with `σ`; `T`, the target and the bound of `v̂` are fixed -/
theorem early_limit {B b a C₁ t : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hb : 0 ≤ b) (hbB : b ≤ 1) (ha : 0 < a)
    (ht : 0 < t) (ht1 : t ≤ 1) {w : ℝ → ℝ} (hw : IsScalar B t w) {ε : Coeff} (hε : ε.1 = t⁻¹) (T CT δ : ℝ) (hδ : 0 < δ)
    {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))} (hp : IsStageTarget B b a C₁ p) : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (lab : Ω → EuclideanSpace ℝ (ι ⊕ Unit))
        (X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (τσ τu : ℝ), HasLaw lab (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))) P →
      w τσ = σ → w τu = Real.log (1 / σ) ^ (-3 : ℝ) → τσ ≤ τu ∧ τu ≤ T ∧ (IsScaledCurve ε p X τσ τu →
        X τσ =ᵐ[P] (fun ω => σ • lab ω) → ∀ vh : ℝ → EuclideanSpace ℝ ι, Measurable vh →
          eLpNorm vh 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (CT * Real.exp (2 * B ^ 2 * τu)) →
          Real.exp (0.91⁻¹ * (T - τu)) * √(∫ ω, ‖X τu ω - withLast (vh (lastPart (lab ω))) (w τu * lastPart (lab ω))‖ ^ 2 ∂P) ≤ δ ∧
          ∀ τ ∈ Icc τσ τu, √(∫ ω, ‖firstPart (X τ ω)‖ ^ 2 ∂P) ≤ δ) := by
  obtain ⟨c, c0, K, K0, tail⟩ := exists_tail ι
  set A₀ := max 1 (8 / c) with hA₀
  have A1 : 1 ≤ A₀ := le_max_left _ _
  have A0 : 0 < A₀ := one_pos.trans_le A1
  have cA : 8 ≤ c * A₀ ^ 2 := by
    have h := le_max_right 1 (8 / c)
    rw [← hA₀, div_le_iff₀ c0] at h
    have q : A₀ ≤ A₀ ^ 2 := le_self_pow₀ A1 two_ne_zero
    have := mul_le_mul_of_nonneg_left q c0.le
    linarith
  obtain ⟨C, hC⟩ := early_stage (ι := ι) hB hB1 hb hbB ha ht ht1 hw hε A₀
  obtain ⟨Cr, hCr⟩ := scalar_ratio hB ht hw
  obtain ⟨Kw, Kw0, hKw⟩ := isScalar_le_exp hB ht hw
  obtain ⟨-, -, w', w0, dw, uniq, mem, sm, -⟩ := scalar_trajectory hB ht
  have ew : w = w' := uniq w hw.start hw.deriv
  have mono : StrictMono w := by rw [ew]; exact sm
  have wpos : ∀ s, 0 < w s := fun s => (hw.mem s).1
  set q := (0.91 : ℝ)⁻¹ * (B ^ 2)⁻¹ with hq
  have B2 : 0 < B ^ 2 := by positivity
  have qB : q * B ^ 2 = (0.91 : ℝ)⁻¹ := by rw [hq, mul_assoc, inv_mul_cancel₀ B2.ne', mul_one]
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1.1 := by
    have h : (B ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1.le
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (0.91 : ℝ)⁻¹ by norm_num)
    rw [mul_one, ← hq] at this
    exact this.trans (by norm_num)
  set β := 1 - (B ^ 2)⁻¹ with hβ
  have β0 : 0 < β := by
    have : (B ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB1
    rw [hβ]
    linarith
  have β1 : β ≤ 1 := by
    have : 0 ≤ (B ^ 2)⁻¹ := by positivity
    rw [hβ]
    linarith
  set M := 5 * √K + 2 * A₀ + |C| + 2 * |Cr| * A₀ + 4 * |CT| / B ^ 2 + 1 with hM
  set KE := Real.exp ((0.91 : ℝ)⁻¹ * T) * max 1 Kw ^ 2 with hKE
  have KE0 : 0 < KE := by positivity
  have M0 : 0 < M := by positivity
  set δ' := δ / (max 1 KE * M) with hδ'
  have δ0 : 0 < δ' := by positivity
  have lim : Tendsto (fun L : ℝ => L ^ 5 * Real.exp (-(β * L)) + L⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 5 β β0).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [add_zero] at h
    refine h.congr' ((eventually_ge_atTop 0).mono fun L _ => ?_)
    rw [show ((5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
  have wT : 0 < min (B / 2) (w T) := lt_min (half_pos hB) (wpos T)
  have big : ∀ᶠ L : ℝ in atTop, 24 ≤ L ∧ 2 * |Cr| ≤ L ∧ (min (B / 2) (w T))⁻¹ < L ∧
      L ^ 5 * Real.exp (-(β * L)) + L⁻¹ ≤ δ' :=
    (eventually_ge_atTop 24).and ((eventually_ge_atTop (2 * |Cr|)).and
      ((eventually_gt_atTop _).and (lim.eventually_le_const δ0)))
  have tlog : Tendsto (fun σ : ℝ => Real.log (1 / σ)) (𝓝[>] 0) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    refine h.congr fun σ => ?_
    rw [Function.comp_apply, one_div, Real.log_inv]
  filter_upwards [hC, tlog.eventually big, Ioo_mem_nhdsGT one_pos] with σ early hL hσ
  intro Ω _ P _ lab X τσ τu law wσ wu
  set L := Real.log (1 / σ) with hLd
  obtain ⟨L24, LCr, LwT, Lδ⟩ := hL
  have σ0 : 0 < σ := hσ.1
  have σ1 : σ < 1 := hσ.2
  have L1 : 1 ≤ L := le_trans (by norm_num) L24
  have L0 : 0 < L := one_pos.trans_le L1
  have σe : σ = Real.exp (-L) := by
    rw [hLd, one_div, Real.log_inv, neg_neg, Real.exp_log σ0]
  set u := L ^ (-3 : ℝ) with hu
  have ue : u = (L ^ 3)⁻¹ := by
    rw [hu, Real.rpow_neg L0.le]
    norm_num
  have u0 : 0 < u := by positivity
  have uL : u ≤ L⁻¹ := by
    rw [ue]
    exact inv_anti₀ L0 (le_self_pow₀ L1 three_ne_zero)
  have u1 : u ≤ 1 := uL.trans (inv_le_one_of_one_le₀ L1)
  have umin : u < min (B / 2) (w T) := by
    refine uL.trans_lt ?_
    exact inv_lt_of_inv_lt₀ wT LwT
  have σu : σ ≤ u := by
    rw [σe, ue, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    refine le_trans ?_ (Real.pow_div_factorial_le_exp L L0.le 4)
    rw [le_div_iff₀ (by positivity), show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial], pow_succ L 3]
    exact mul_le_mul_of_nonneg_left L24 (pow_nonneg L0.le 3)
  have τle : τσ ≤ τu := mono.le_iff_le.1 (by rw [wσ, wu]; exact σu)
  have τT : τu ≤ T := (mono.lt_iff_lt.1 (by rw [wu]; exact umin.trans_le (min_le_right _ _))).le
  have τ0 : τu ≤ 0 := (mono.lt_iff_lt.1 (by rw [wu, hw.start]; exact umin.trans_le (min_le_left _ _))).le
  refine ⟨τle, τT, fun curve init vh mvh hvh => ?_⟩
  set R := A₀ * √L with hR
  have R0 : 0 ≤ R := mul_nonneg A0.le (Real.sqrt_nonneg _)
  have RL : R ≤ A₀ * L := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.2 ⟨L0.le, le_self_pow₀ L1 two_ne_zero⟩) A0.le
  -- the truncated variable
  set χ := (Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R).indicator id with hχ
  have mχ : Measurable χ := measurable_id.indicator Metric.isClosed_closedBall.measurableSet
  have χR : ∀ x, ‖χ x‖ ≤ R := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (ι ⊕ Unit)) R
    · rw [hχ, indicator_of_mem hx]
      exact mem_closedBall_zero_iff.1 hx
    · rw [hχ, indicator_of_notMem hx, norm_zero]
      exact R0
  have mlab : AEMeasurable lab P := law.aemeasurable
  have mχl : AEStronglyMeasurable (fun ω => χ (lab ω)) P := (mχ.comp_aemeasurable mlab).aestronglyMeasurable
  have Lt : MemLp (fun ω => χ (lab ω)) 2 P := (memLp_const R).mono' mχl (.of_forall fun ω => χR _)
  have Llab : MemLp lab 2 P := by
    have h : MemLp id 2 (P.map lab) := by
      rw [law.map_eq]
      exact IsGaussian.memLp_two_id
    exact h.comp_of_map mlab
  have mean_t : ∫ ω, χ (lab ω) ∂P = 0 := integral_trunc law R
  set N := (eLpNorm (fun ω => ‖lab ω - χ (lab ω)‖) 2 P).toReal with hN
  have md : MemLp (fun ω => ‖lab ω - χ (lab ω)‖) 2 P := (Llab.sub Lt).norm
  have N0 : 0 ≤ N := ENNReal.toReal_nonneg
  have Nb : N ≤ √K * σ ^ 2 := by
    have ex : Real.exp (-(c * R ^ 2 / 2)) ≤ (σ ^ 2) ^ 2 := by
      rw [← pow_mul, σe, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      rw [hR, mul_pow, Real.sq_sqrt L0.le]
      have := mul_le_mul_of_nonneg_right cA L0.le
      push_cast
      linarith
    exact norm_trunc_le law md (sq_nonneg σ) K0 ((tail R R0).trans (mul_le_mul_of_nonneg_left ex K0))
  -- the truncated curve
  obtain ⟨Y, Y0, curveY⟩ := exists_scaled (by norm_num : (0 : ℝ) < 0.91) hp.curvature (ε := ε)
    ((Lt.const_smul σ).toLp _) τσ τu
  have Yc : Y τσ =ᵐ[P] fun ω => σ • χ (lab ω) := by
    rw [Y0]
    exact (Lt.const_smul σ).coeFn_toLp
  have Ymean : ∫ ω, Y τσ ω ∂P = 0 := by
    rw [integral_congr_ae Yc, integral_smul, mean_t, smul_zero]
  have Ybd : ∀ᵐ ω ∂P, ‖Y τσ ω‖ ≤ σ * (A₀ * √L) := Yc.mono fun ω h => by
    rw [h, norm_smul, Real.norm_of_nonneg σ0.le, ← hR]
    exact mul_le_mul_of_nonneg_left (χR _) σ0.le
  have eY := early p hp Ω P Y τσ τu wσ wu curveY Ymean Ybd
  -- the distance of the two curves
  have d0 : ‖X τσ - Y τσ‖ ≤ √K * σ ^ 3 := by
    have e : X τσ - Y τσ =ᵐ[P] fun ω => σ • (lab ω - χ (lab ω)) := by
      filter_upwards [Lp.coeFn_sub (X τσ) (Y τσ), init, Yc] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, smul_sub]
    have n : ‖X τσ - Y τσ‖ = σ * N := by
      rw [Lp.norm_def, eLpNorm_congr_ae e]
      have f : (fun ω => σ • (lab ω - χ (lab ω))) = σ • fun ω => lab ω - χ (lab ω) := rfl
      rw [f, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg σ0.le, hN,
        eLpNorm_norm (fun ω => lab ω - χ (lab ω)) (Llab.sub Lt).aestronglyMeasurable]
    rw [n]
    exact (mul_le_mul_of_nonneg_left Nb σ0.le).trans_eq (by ring)
  have wu2 : |Cr| * u ^ 2 ≤ 1 / 2 := by
    have h : u ^ 2 ≤ L⁻¹ := (pow_le_of_le_one u0.le u1 two_ne_zero).trans uL
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ L0]
    linarith
  have ratio := hCr τσ τu τle
  rw [wσ, wu] at ratio
  set G := Real.exp (B ^ 2 * (τu - τσ)) with hG
  have G0 : 0 < G := Real.exp_pos _
  have ratio' : |u / σ - G| ≤ |Cr| * u ^ 2 * G :=
    ratio.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) G0.le)
  have Gle : G ≤ 2 * u / σ := by
    have h := (abs_le.1 ratio').1
    have k := mul_le_mul_of_nonneg_right wu2 G0.le
    have e : 2 * u / σ = 2 * (u / σ) := by ring
    rw [e]
    linarith
  have Gs : |G * σ - u| ≤ 2 * |Cr| * u ^ 3 := by
    have e : G * σ - u = -(σ * (u / σ - G)) := by
      have := σ0.ne'
      field_simp
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos σ0]
    refine (mul_le_mul_of_nonneg_left ratio' σ0.le).trans ?_
    have h := mul_le_mul_of_nonneg_left Gle (show 0 ≤ σ * (|Cr| * u ^ 2) by positivity)
    refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
    have := σ0.ne'
    field_simp
  have pw : ∀ k : ℝ, 0 ≤ k → Real.exp (k * (B ^ 2 * (τu - τσ))) ≤ (2 * u / σ) ^ k := fun k k0 => by
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow G0.le Gle k0
  have two : ∀ k : ℝ, 0 ≤ k → (2 * u / σ) ^ k ≤ 2 ^ k * σ ^ (-k) := fun k k0 => by
    rw [Real.div_rpow (by positivity) σ0.le, Real.rpow_neg σ0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) k0)
      (Real.rpow_nonneg σ0.le _)
  have dist : ∀ s ∈ Icc τσ τu, ‖X s - Y s‖ ≤ 4 * √K * σ := by
    intro s hs
    refine (scaled_distance (by norm_num : (0 : ℝ) < 0.91) hp.curvature curve curveY s hs).trans ?_
    have e1 : Real.exp ((0.91 : ℝ)⁻¹ * (s - τσ)) ≤ 4 * σ ^ (-2 : ℝ) := by
      have a1 : Real.exp ((0.91 : ℝ)⁻¹ * (s - τσ)) ≤ Real.exp (q * (B ^ 2 * (τu - τσ))) := by
        refine Real.exp_le_exp.2 ?_
        rw [← mul_assoc, qB]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) (by norm_num)
      refine a1.trans ((pw q q0).trans ((two q q0).trans ?_))
      have b1 : (2 : ℝ) ^ q ≤ 4 := by
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show q ≤ 2 by linarith)).trans_eq ?_
        norm_num
      have b2 : σ ^ (-q) ≤ σ ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge σ0 σ1.le (by linarith)
      exact mul_le_mul b1 b2 (Real.rpow_nonneg σ0.le _) (by norm_num)
    refine (mul_le_mul e1 d0 (norm_nonneg _) (by positivity)).trans_eq ?_
    have : σ ^ (-2 : ℝ) = (σ ^ 2)⁻¹ := by
      rw [Real.rpow_neg σ0.le]
      norm_num
    rw [this]
    have := σ0.ne'
    field_simp
  have firstlin : ∀ s ∈ Icc τσ τu, Real.exp (b * (s - τσ)) * σ * R ≤ 2 * A₀ * (L * Real.exp (-(β * L))) := by
    intro s hs
    have k0 : 0 ≤ (B ^ 2)⁻¹ := by positivity
    have k1 : (B ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1.le
    have a1 : Real.exp (b * (s - τσ)) ≤ Real.exp ((B ^ 2)⁻¹ * (B ^ 2 * (τu - τσ))) := by
      refine Real.exp_le_exp.2 ?_
      rw [← mul_assoc, inv_mul_cancel₀ B2.ne', one_mul]
      exact (mul_le_of_le_one_left (sub_nonneg.2 hs.1) hbB).trans (sub_le_sub_right hs.2 _)
    have a2 : Real.exp (b * (s - τσ)) ≤ 2 * σ ^ (-(B ^ 2)⁻¹) := by
      refine a1.trans ((pw _ k0).trans ((two _ k0).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg σ0.le _))))
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two k1).trans_eq (Real.rpow_one 2)
    have a3 : σ ^ (-(B ^ 2)⁻¹) * σ = Real.exp (-(β * L)) := by
      nth_rw 2 [← Real.rpow_one σ]
      rw [← Real.rpow_add σ0, neg_add_eq_sub, ← hβ]
      nth_rw 1 [σe]
      rw [← Real.exp_mul]
      congr 1
      ring
    have h := mul_le_mul (mul_le_mul_of_nonneg_right a2 σ0.le) RL R0
      (show 0 ≤ 2 * σ ^ (-(B ^ 2)⁻¹) * σ by
        have := Real.rpow_nonneg σ0.le (-(B ^ 2)⁻¹)
        positivity)
    refine h.trans_eq ?_
    rw [mul_assoc 2, a3]
    ring
  -- the last coordinate of the labels
  set U := fun ω => lastPart (lab ω) with hU
  have mlast : Measurable (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := by
    unfold lastPart
    fun_prop
  have mU : AEMeasurable U P := mlast.comp_aemeasurable mlab
  have lawU : P.map U = gaussianReal 0 1 := by
    have h := AEMeasurable.map_map_of_aemeasurable (g := lastPart (ι := ι)) (f := lab) mlast.aemeasurable mlab
    change _ = P.map U at h
    rw [← h, law.map_eq, map_lastPart_std]
  have vhU : eLpNorm (fun ω => ‖vh (U ω)‖) 2 P = eLpNorm vh 2 (gaussianReal 0 1) := by
    have m : AEStronglyMeasurable (fun ω => vh (U ω)) P := (mvh.comp_aemeasurable mU).aestronglyMeasurable
    rw [eLpNorm_norm (fun ω => vh (U ω)) m, ← lawU, eLpNorm_map_measure mvh.aestronglyMeasurable mU]
    rfl
  have mV : MemLp (fun ω => ‖vh (U ω)‖) 2 P := by
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    rw [vhU]
    exact hvh.trans_lt ENNReal.ofReal_lt_top
  have eτ : Real.exp (B ^ 2 * τu) ≤ 2 * u / B := by
    have h := antitone_scalar_log hB ht hw τ0
    simp only [mul_zero, sub_zero, hw.start] at h
    rw [wu] at h
    have h' : Real.log (B / 2) + B ^ 2 * τu ≤ Real.log u := by linarith
    have := Real.exp_le_exp.2 h'
    rw [Real.exp_add, Real.exp_log (half_pos hB), Real.exp_log u0] at this
    rw [le_div_iff₀ hB]
    linarith
  have Vb : (eLpNorm (fun ω => ‖vh (U ω)‖) 2 P).toReal ≤ 4 * |CT| / B ^ 2 * u ^ 2 := by
    rw [vhU]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvh
    rw [ENNReal.toReal_ofReal'] at h
    refine h.trans (max_le ?_ (by positivity))
    have e2 : Real.exp (2 * B ^ 2 * τu) ≤ (2 * u / B) ^ 2 := by
      have e : Real.exp (2 * B ^ 2 * τu) = Real.exp (B ^ 2 * τu) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [e]
      exact pow_le_pow_left₀ (Real.exp_pos _).le eτ 2
    refine (mul_le_mul (le_abs_self CT) e2 (Real.exp_pos _).le (abs_nonneg _)).trans_eq ?_
    have := hB.ne'
    field_simp
    ring
  -- the two estimates
  set base := L * Real.exp (-(β * L)) + (L ^ 5)⁻¹ with hbase
  have expos : 0 ≤ L * Real.exp (-(β * L)) := mul_nonneg L0.le (Real.exp_pos _).le
  have inv5 : 0 ≤ (L ^ 5)⁻¹ := by positivity
  have σle : σ ≤ L * Real.exp (-(β * L)) := by
    have h : σ ≤ Real.exp (-(β * L)) := by
      rw [σe]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_left L0.le β1))
    exact h.trans (le_mul_of_one_le_left (Real.exp_pos _).le L1)
  have CLu : |C| * L * u ^ 2 = |C| * (L ^ 5)⁻¹ := by
    have e : L * u ^ 2 = (L ^ 5)⁻¹ := by
      rw [ue, inv_pow, ← pow_mul, pow_succ' L 5, mul_inv, ← mul_assoc, mul_inv_cancel₀ L0.ne', one_mul]
    rw [mul_assoc, e]
  have u2 : u ^ 2 ≤ (L ^ 5)⁻¹ := by
    rw [ue, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ L1 (by norm_num))
  have u3L : u ^ 3 * R ≤ A₀ * (L ^ 5)⁻¹ := by
    have h : u ^ 3 * L ≤ (L ^ 5)⁻¹ := by
      have e : u ^ 3 * L = (L ^ 8)⁻¹ := by
        rw [ue, inv_pow, ← pow_mul, pow_succ L 8, mul_inv, mul_assoc, inv_mul_cancel₀ L0.ne', mul_one]
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ L1 (by norm_num))
    refine (mul_le_mul_of_nonneg_left RL (pow_nonneg u0.le 3)).trans ?_
    have := mul_le_mul_of_nonneg_left h A0.le
    linear_combination this
  have G5 : L ^ 4 * base = L ^ 5 * Real.exp (-(β * L)) + L⁻¹ := by
    have e : L ^ 4 * (L ^ 5)⁻¹ = L⁻¹ := by
      rw [pow_succ L 4, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ L0.ne'), one_mul]
    rw [hbase, mul_add, e]
    ring
  have base0 : 0 ≤ base := add_nonneg expos inv5
  have final : KE * L ^ 4 * (M * base) ≤ δ := by
    have e : KE * L ^ 4 * (M * base) = KE * M * (L ^ 4 * base) := by ring
    rw [e, G5]
    have h := mul_le_mul_of_nonneg_left Lδ (mul_nonneg KE0.le M0.le)
    refine h.trans ?_
    have h2 : KE * M * δ' ≤ max 1 KE * M * δ' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) M0.le) δ0.le
    refine h2.trans_eq ?_
    rw [hδ']
    have := M0.ne'
    have := (lt_of_lt_of_le one_pos (le_max_left 1 KE)).ne'
    field_simp
  have M1 : M * base ≤ δ := by
    have l4 : base ≤ L ^ 4 * base := le_mul_of_one_le_left base0 (one_le_pow₀ L1)
    rw [G5] at l4
    refine (mul_le_mul_of_nonneg_left (l4.trans Lδ) M0.le).trans ?_
    have e : M * δ' = δ / max 1 KE := by
      rw [hδ']
      have := M0.ne'
      have := (lt_of_lt_of_le one_pos (le_max_left 1 KE)).ne'
      field_simp
    rw [e]
    exact div_le_self hδ.le (le_max_left 1 KE)
  have sK : 0 ≤ √K := Real.sqrt_nonneg _
  have CLu' : ∀ s ∈ Icc τσ τu, C * L * w s ^ 2 ≤ |C| * (L ^ 5)⁻¹ := fun s hs => by
    have ws : w s ≤ u := by
      rw [← wu]
      exact mono.monotone hs.2
    have h := mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) L0.le)
      (pow_le_pow_left₀ (wpos s).le ws 2) (sq_nonneg _) (mul_nonneg (abs_nonneg _) L0.le)
    exact h.trans_eq CLu
  have nfirst : ∀ v : EuclideanSpace ℝ (ι ⊕ Unit), ‖firstPart v‖ ≤ ‖v‖ := fun v => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_parts_sq v]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have nlast : ∀ v : EuclideanSpace ℝ (ι ⊕ Unit), |lastPart v| ≤ ‖v‖ := fun v => by
    refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_parts_sq v, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have nwith : ∀ (y : EuclideanSpace ℝ ι) (h : ℝ), ‖withLast y h‖ ≤ ‖y‖ + |h| := fun y h => by
    refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).1 ?_
    rw [norm_parts_sq, firstPart_withLast, lastPart_withLast, ← sq_abs h]
    have := mul_nonneg (norm_nonneg y) (abs_nonneg h)
    linear_combination 2 * this
  have mD : ∀ s, MemLp (fun ω => ‖(X s - Y s) ω‖) 2 P := fun s => (Lp.memLp _).norm
  have nD : ∀ s, (eLpNorm (fun ω => ‖(X s - Y s) ω‖) 2 P).toReal = ‖X s - Y s‖ := fun s => by
    rw [Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
  have nk : ∀ k : ℝ, 0 ≤ k → (eLpNorm (fun _ : Ω => k) 2 P).toReal = k := fun k k0 => by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow, mul_one,
      toReal_eNorm, Real.norm_of_nonneg k0]
  have tri : ∀ f g : Ω → ℝ, MemLp f 2 P → MemLp g 2 P →
      (eLpNorm (fun ω => f ω + g ω) 2 P).toReal ≤ (eLpNorm f 2 P).toReal + (eLpNorm g 2 P).toReal :=
    fun f g hf hg => by
      rw [← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
        (eLpNorm_add_le one_le_two)
  have diffX : ∀ s, ∀ᵐ ω ∂P, ‖X s ω - Y s ω‖ = ‖(X s - Y s) ω‖ := fun s =>
    (Lp.coeFn_sub (X s) (Y s)).mono fun ω h => by rw [h, Pi.sub_apply]
  constructor
  · set k := |C| * (L ^ 5)⁻¹ + 2 * A₀ * (L * Real.exp (-(β * L))) + 2 * |Cr| * u ^ 3 * R with hk
    have k0 : 0 ≤ k := by
      have a1 : 0 ≤ |C| * (L ^ 5)⁻¹ := mul_nonneg (abs_nonneg _) inv5
      have a2 : 0 ≤ 2 * A₀ * (L * Real.exp (-(β * L))) := mul_nonneg (by positivity) expos
      have a3 : 0 ≤ 2 * |Cr| * u ^ 3 * R := mul_nonneg (by positivity) R0
      positivity
    set g := fun ω => ‖(X τu - Y τu) ω‖ + k + u * ‖lab ω - χ (lab ω)‖ + ‖vh (U ω)‖ with hgd
    have m1 : MemLp (fun ω => ‖(X τu - Y τu) ω‖ + k) 2 P := (mD τu).add (memLp_const k)
    have m2 : MemLp (fun ω => u * ‖lab ω - χ (lab ω)‖) 2 P := md.const_mul u
    have m12 : MemLp (fun ω => ‖(X τu - Y τu) ω‖ + k + u * ‖lab ω - χ (lab ω)‖) 2 P := m1.add m2
    have mg : MemLp g 2 P := m12.add mV
    have dom : ∀ᵐ ω ∂P, ‖X τu ω - withLast (vh (lastPart (lab ω))) (w τu * lastPart (lab ω))‖ ≤ g ω := by
      filter_upwards [eY τu (right_mem_Icc.2 τle), Yc, diffX τu] with ω h1 h2 h3
      have pos : (L : ℝ) = Real.log (1 / σ) := hLd
      have lin := h1.2
      rw [h2] at lin
      set z := χ (lab ω) with hz
      set lin1 := withLast (Real.exp (b * (τu - τσ)) • firstPart (σ • z))
        (Real.exp (B ^ 2 * (τu - τσ)) * lastPart (σ • z)) with hlin
      have split : X τu ω - withLast (vh (lastPart (lab ω))) (w τu * lastPart (lab ω))
          = (X τu ω - Y τu ω) + (Y τu ω - lin1)
            + (withLast (Real.exp (b * (τu - τσ)) • firstPart (σ • z))
              ((G * σ - u) * lastPart z + u * (lastPart z - U ω))) - withLast (vh (U ω)) 0 := by
        have e : lin1 - withLast (vh (lastPart (lab ω))) (w τu * lastPart (lab ω))
            = withLast (Real.exp (b * (τu - τσ)) • firstPart (σ • z))
              ((G * σ - u) * lastPart z + u * (lastPart z - U ω)) - withLast (vh (U ω)) 0 := by
          rw [hlin, wu]
          ext (i | i)
          · simp [withLast, joinE, hU]
          · have l : lastPart (σ • z) = σ * lastPart z := rfl
            simp [withLast, joinE, hU, hG, l]
            ring
        rw [eq_add_of_sub_eq e]
        abel
      have t1 : ‖Y τu ω - lin1‖ ≤ |C| * (L ^ 5)⁻¹ := lin.trans (CLu' τu (right_mem_Icc.2 τle))
      have t2 : ‖Real.exp (b * (τu - τσ)) • firstPart (σ • z)‖ ≤ 2 * A₀ * (L * Real.exp (-(β * L))) := by
        have f : firstPart (σ • z) = σ • firstPart z := rfl
        rw [f, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg σ0.le, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left ((nfirst z).trans (χR _)) (mul_nonneg (Real.exp_pos _).le σ0.le)).trans
          (firstlin τu (right_mem_Icc.2 τle))
      have t3 : |(G * σ - u) * lastPart z + u * (lastPart z - U ω)|
          ≤ 2 * |Cr| * u ^ 3 * R + u * ‖lab ω - z‖ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul Gs ((nlast z).trans (χR _)) (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_of_pos u0]
          refine mul_le_mul_of_nonneg_left ?_ u0.le
          have e : lastPart z - U ω = -lastPart (lab ω - z) := by
            rw [hU, show lastPart (lab ω - z) = lastPart (lab ω) - lastPart z from rfl]
            ring
          rw [e, abs_neg]
          exact nlast _
      have t4 : ‖withLast (vh (U ω)) 0‖ ≤ ‖vh (U ω)‖ := by
        refine (nwith _ _).trans_eq ?_
        rw [abs_zero, add_zero]
      rw [split]
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add ((norm_add₃_le).trans (add_le_add (add_le_add h3.le t1)
        ((nwith _ _).trans (add_le_add t2 t3)))) t4).trans_eq ?_
      rw [hgd, hk]
      ring
    have Ng : (eLpNorm g 2 P).toReal ≤ M * base := by
      have a1 := tri _ _ m12 mV
      have a2 := tri _ _ m1 m2
      have a3 := tri _ _ (mD τu) (memLp_const k)
      have a4 : (eLpNorm (fun ω => u * ‖lab ω - χ (lab ω)‖) 2 P).toReal = u * N := by
        have f : (fun ω => u * ‖lab ω - χ (lab ω)‖) = u • fun ω => ‖lab ω - χ (lab ω)‖ := rfl
        rw [f, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg u0.le, hN]
      have a5 := dist τu (right_mem_Icc.2 τle)
      have a6 : u * N ≤ √K * (L * Real.exp (-(β * L))) := by
        have h : u * N ≤ 1 * (√K * σ ^ 2) := mul_le_mul u1 Nb N0 zero_le_one
        rw [one_mul] at h
        refine h.trans (mul_le_mul_of_nonneg_left ?_ sK)
        exact (pow_le_of_le_one σ0.le σ1.le two_ne_zero).trans σle
      rw [nD, nk k k0] at a3
      have a7 : (eLpNorm g 2 P).toReal ≤ 4 * √K * σ + k + u * N + 4 * |CT| / B ^ 2 * u ^ 2 := by
        refine a1.trans (add_le_add (a2.trans (add_le_add (a3.trans (add_le_add a5 le_rfl)) a4.le)) Vb)
      have a8 : 4 * √K * σ ≤ 4 * √K * (L * Real.exp (-(β * L))) := mul_le_mul_of_nonneg_left σle (by positivity)
      have a9 : 2 * |Cr| * u ^ 3 * R ≤ 2 * |Cr| * A₀ * (L ^ 5)⁻¹ := by
        have := mul_le_mul_of_nonneg_left u3L (show 0 ≤ 2 * |Cr| by positivity)
        linear_combination this
      have a10 : 4 * |CT| / B ^ 2 * u ^ 2 ≤ 4 * |CT| / B ^ 2 * (L ^ 5)⁻¹ :=
        mul_le_mul_of_nonneg_left u2 (by positivity)
      have p1 : 0 ≤ (|C| + 2 * |Cr| * A₀ + 4 * |CT| / B ^ 2 + 1) * (L * Real.exp (-(β * L))) :=
        mul_nonneg (by positivity) expos
      have p2 : 0 ≤ (5 * √K + 2 * A₀ + 1) * (L ^ 5)⁻¹ := mul_nonneg (by positivity) inv5
      refine a7.trans ?_
      rw [hM, hbase, hk]
      linear_combination a6 + a8 + a9 + a10 + p1 + p2
    have se := sqrt_integral_le (h := fun ω => X τu ω - withLast (vh (lastPart (lab ω))) (w τu * lastPart (lab ω)))
      mg dom
    have Eb : Real.exp ((0.91 : ℝ)⁻¹ * (T - τu)) ≤ KE * L ^ 4 := by
      have e1 : Real.exp (-(B ^ 2 * τu)) ≤ max 1 Kw * L ^ 3 := by
        have h := hKw τu τ0
        rw [wu, ue] at h
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        have h' := mul_le_mul_of_nonneg_left h (pow_nonneg L0.le 3)
        rw [mul_inv_cancel₀ (pow_ne_zero _ L0.ne')] at h'
        refine h'.trans ?_
        have := mul_le_mul_of_nonneg_right (le_max_right 1 Kw) (mul_nonneg (pow_nonneg L0.le 3)
          (Real.exp_pos (B ^ 2 * τu)).le)
        linear_combination this
      have e2 : Real.exp ((0.91 : ℝ)⁻¹ * (-τu)) ≤ max 1 Kw ^ 2 * L ^ 4 := by
        have e : (0.91 : ℝ)⁻¹ * (-τu) = -(B ^ 2 * τu) * q := by
          rw [← qB]
          ring
        rw [e, Real.exp_mul]
        refine (Real.rpow_le_rpow (Real.exp_pos _).le e1 q0).trans ?_
        have m1' : 1 ≤ max 1 Kw := le_max_left _ _
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast L 3, ← Real.rpow_mul L0.le,
          ← Real.rpow_natCast (max 1 Kw) 2, ← Real.rpow_natCast L 4]
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le m1' ?_) (Real.rpow_le_rpow_of_exponent_le L1 ?_)
          (Real.rpow_nonneg L0.le _) (Real.rpow_nonneg (by positivity) _)
        · push_cast
          linarith
        · push_cast
          linarith
      have e : (0.91 : ℝ)⁻¹ * (T - τu) = (0.91 : ℝ)⁻¹ * T + (0.91 : ℝ)⁻¹ * (-τu) := by ring
      rw [e, Real.exp_add, hKE, mul_assoc]
      exact mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
    exact (mul_le_mul Eb (se.trans Ng) (Real.sqrt_nonneg _) (mul_nonneg KE0.le (pow_nonneg L0.le _))).trans final
  · intro τ hτ
    set k := |C| * (L ^ 5)⁻¹ + 2 * A₀ * (L * Real.exp (-(β * L))) with hk
    have k0 : 0 ≤ k := add_nonneg (mul_nonneg (abs_nonneg _) inv5) (mul_nonneg (by positivity) expos)
    set g := fun ω => ‖(X τ - Y τ) ω‖ + k with hgd
    have mg : MemLp g 2 P := (mD τ).add (memLp_const k)
    have dom : ∀ᵐ ω ∂P, ‖firstPart (X τ ω)‖ ≤ g ω := by
      filter_upwards [eY τ hτ, Yc, diffX τ] with ω h1 h2 h3
      have lin := h1.2
      rw [h2] at lin
      set z := χ (lab ω) with hz
      set lin1 := withLast (Real.exp (b * (τ - τσ)) • firstPart (σ • z))
        (Real.exp (B ^ 2 * (τ - τσ)) * lastPart (σ • z)) with hlin
      have split : firstPart (X τ ω) = firstPart (X τ ω - Y τ ω) + firstPart (Y τ ω - lin1)
          + Real.exp (b * (τ - τσ)) • firstPart (σ • z) := by
        have s1 : ∀ x y : EuclideanSpace ℝ (ι ⊕ Unit), firstPart (x - y) = firstPart x - firstPart y := fun x y => rfl
        have s2 : firstPart lin1 = Real.exp (b * (τ - τσ)) • firstPart (σ • z) := by
          rw [hlin, firstPart_withLast]
        rw [s1, s1, s2]
        abel
      have t1 : ‖firstPart (Y τ ω - lin1)‖ ≤ |C| * (L ^ 5)⁻¹ := (nfirst _).trans (lin.trans (CLu' τ hτ))
      have t2 : ‖Real.exp (b * (τ - τσ)) • firstPart (σ • z)‖ ≤ 2 * A₀ * (L * Real.exp (-(β * L))) := by
        have f : firstPart (σ • z) = σ • firstPart z := rfl
        rw [f, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg σ0.le, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left ((nfirst z).trans (χR _)) (mul_nonneg (Real.exp_pos _).le σ0.le)).trans
          (firstlin τ hτ)
      rw [split]
      refine (norm_add₃_le).trans ((add_le_add (add_le_add ((nfirst _).trans h3.le) t1) t2).trans_eq ?_)
      rw [hgd, hk]
      ring
    have Ng : (eLpNorm g 2 P).toReal ≤ M * base := by
      have a3 := tri _ _ (mD τ) (memLp_const k)
      rw [nD, nk k k0] at a3
      refine a3.trans ((add_le_add (dist τ hτ) le_rfl).trans ?_)
      have a8 : 4 * √K * σ ≤ 4 * √K * (L * Real.exp (-(β * L))) := mul_le_mul_of_nonneg_left σle (by positivity)
      have p1 : 0 ≤ (√K + |C| + 2 * |Cr| * A₀ + 4 * |CT| / B ^ 2 + 1) * (L * Real.exp (-(β * L))) :=
        mul_nonneg (by positivity) expos
      have p2 : 0 ≤ (5 * √K + 2 * A₀ + 2 * |Cr| * A₀ + 4 * |CT| / B ^ 2 + 1) * (L ^ 5)⁻¹ :=
        mul_nonneg (by positivity) inv5
      rw [hM, hbase, hk]
      linear_combination a8 + p1 + p2
    exact (sqrt_integral_le mg dom).trans (Ng.trans M1)

end SGF.StartText

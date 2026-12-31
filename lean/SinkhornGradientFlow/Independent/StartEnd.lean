module

public import SinkhornGradientFlow.Independent.StartApprox
public import SinkhornGradientFlow.Independent.StartStage
public import SinkhornGradientFlow.Independent.StartLift
public import SinkhornGradientFlow.Independent.StartLimit

/-! # The end of the start-up trajectory (lines 17481 to 17513) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

lemma norm_eq_sqrt_integral {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : Lp F 2 P) : ‖f‖ = √(∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have e : ∫ ω, ‖f ω‖ ^ 2 ∂P = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
    exact integral_congr_ae (.of_forall fun x => (real_inner_self_eq_norm_sq _).symm)
  rw [e, Real.sqrt_sq (norm_nonneg _)]

/-- `γ` has second moment one -/
lemma eLpNorm_id_gauss : eLpNorm (fun x : ℝ => x) 2 (gaussianReal 0 1) = 1 := by
  have m : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal, NNReal.coe_one] at h
  rw [m.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, h, Real.one_rpow, ENNReal.ofReal_one]

/-- the times `τ_u` -/
lemma eventually_time {B t : ℝ} (hB : 0 < B) (t0 : 0 < t) {w : ℝ → ℝ} (hw : IsScalar B t w) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ τu : ℝ, w τu = Real.log (1 / σ) ^ (-3 : ℝ) ∧ τu ≤ 0 := by
  obtain ⟨-, -, w', -, -, uniq, -, -, limbot, -⟩ := scalar_trajectory hB t0
  have ew : w = w' := uniq w hw.start hw.deriv
  have lb : Tendsto w atBot (𝓝 0) := by
    rw [ew]
    exact limbot
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (hw.deriv x).continuousAt
  have tlog : Tendsto (fun σ : ℝ => Real.log (1 / σ)) (𝓝[>] 0) atTop := by
    have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    refine h.congr fun σ => ?_
    rw [Function.comp_apply, one_div, Real.log_inv]
  have tu : Tendsto (fun σ : ℝ => Real.log (1 / σ) ^ (-3 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tlog
  filter_upwards [tu.eventually_lt_const (half_pos hB), tlog.eventually_gt_atTop 0] with σ small pos
  set u := Real.log (1 / σ) ^ (-3 : ℝ) with hu
  have u0 : 0 < u := Real.rpow_pos_of_pos pos _
  obtain ⟨τ1, h1, h2⟩ := ((lb.eventually_lt_const u0).and (eventually_le_atBot (0 : ℝ))).exists
  have mem : u ∈ Icc (w τ1) (w 0) := ⟨h1.le, by rw [hw.start]; exact small.le⟩
  obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc h2 cw.continuousOn mem
  exact ⟨τ, e, hτ.2⟩

/-- **l. 17481–17513**: the end of the trajectory, before the product law is realized -/
theorem startup_end {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05) (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) (K : ℝ) :
    ∃ C t₀ α₀ : ℝ, 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r →
      ∀ w, IsScalar B t w → ∀ α, 0 < α → α < α₀ → ∀ Ws : ℝ → EuclideanSpace ℝ ι, Measurable Ws → (∀ u, Ws (-u) = Ws u) →
      ∫ u, Ws u ∂gaussianReal 0 1 = 0 → eLpNorm Ws 40 (gaussianReal 0 1) ≤ ENNReal.ofReal K →
      ∀ κ > 0, ∃ m, ∃ T : ℝ, IsProfile m κ ∧
        ∀ p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) →
        ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (lab : Ω → EuclideanSpace ℝ (ι ⊕ Unit)) (X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (τσ : ℝ),
          HasLaw lab (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))) P → w τσ = σ → τσ ≤ T ∧ (IsScaledCurve ε p' X τσ T →
            X τσ =ᵐ[P] (fun ω => σ • lab ω) →
            √(∫ ω, ‖X T ω - withLast (α • Ws (lastPart (lab ω))) (B * lastPart (lab ω))‖ ^ 2 ∂P) ≤ C * α ^ (1.4 : ℝ) ∧
            ∀ τ ∈ Icc τσ T, √(∫ ω, ‖firstPart (X τ ω)‖ ^ 2 ∂P) ≤ C * α ^ (0.95 : ℝ)) := by
  obtain ⟨Ca, t₁, α₁, t10, α10, approx⟩ := approx_trajectory_nonneg (ι := ι) (K₀ := K₀) hB hB1 hB2 hθ hc₀ K
  obtain ⟨a, C₁, κ₁, a0, κ10, stage⟩ := stage_of_perturbed (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  refine ⟨2 * |Ca| + 5, min t₁ (min 1 (θ₀ + 1)⁻¹), min α₁ 1,
    lt_min t10 (lt_min one_pos (inv_pos.2 (by positivity))), lt_min α10 one_pos, ?_⟩
  intro t t0 tt ε hε p r hp w hw α α0 αlt Ws mWs evWs cenWs nWs κ κ0
  have t1 : t ≤ 1 := (tt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have α1 : α ≤ 1 := (αlt.trans_le (min_le_right _ _)).le
  have tθ : θ₀ * t ^ 30 ≤ 1 := by
    have h : t < (θ₀ + 1)⁻¹ := tt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : t ^ 30 ≤ t := (pow_le_pow_of_le_one t0.le t1 (show 1 ≤ 30 by norm_num)).trans_eq (pow_one t)
    refine (mul_le_mul_of_nonneg_left (h2.trans h.le) hθ).trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have b0 : 0 ≤ 1 - θ₀ * t ^ 30 := by linarith
  have b1 : 1 - θ₀ * t ^ 30 ≤ 1 := by
    have : 0 ≤ θ₀ * t ^ 30 := mul_nonneg hθ (pow_nonneg t0.le _)
    linarith
  set κ' := min κ κ₁ with hκ'
  have κ'0 : 0 < κ' := lt_min κ0 κ10
  obtain ⟨T, m, prof, wT, q⟩ := (approx t t0 (tt.trans_le (min_le_left _ _)) ε hε p r hp w hw α α0
    (αlt.trans_le (min_le_left _ _)) Ws mWs evWs cenWs nWs κ' κ'0).exists
  have prof' : IsProfile m κ := ⟨prof.analytic, prof.even, prof.centered,
    fun k hk x => (prof.bound k hk x).trans (min_le_left _ _)⟩
  refine ⟨m, T, prof', fun p' dens => ?_⟩
  obtain ⟨vh, vh₁, R, path, R0, vb, endb, iR, intR, CT, tailb⟩ := q p' dens
  have st := stage t p r hp κ' (min_le_right _ _) m prof p' dens
  have δ0 : 0 < α ^ (1.4 : ℝ) := Real.rpow_pos_of_pos α0 _
  have early := early_limit (ι := ι) hB hB1 hB2 b0 b1 a0 t0 t1 hw hε T CT (α ^ (1.4 : ℝ)) δ0 st
  filter_upwards [early, eventually_time hB t0 hw] with σ early htime
  intro Ω _ P _ lab X τσ law wσ
  obtain ⟨τu, wu, τu0⟩ := htime
  have h := early Ω P lab X τσ τu law wσ wu
  have τσu := h.1
  have τuT := h.2.1
  refine ⟨τσu.trans τuT, fun curve init => ?_⟩
  have curveσ : IsScaledCurve ε p' X τσ τu := fun s hs =>
    (curve s ⟨hs.1, hs.2.trans τuT⟩).mono (Icc_subset_Icc le_rfl τuT)
  have curveu : IsScaledCurve ε p' X τu T := fun s hs =>
    (curve s ⟨τσu.trans hs.1, hs.2⟩).mono (Icc_subset_Icc τσu le_rfl)
  have mvh : ∀ s, Measurable (vh s) := fun s => path.meas.comp (measurable_const.prodMk measurable_id)
  have Lvh : ∀ s ≤ T, MemLp (vh s) 2 (gaussianReal 0 1) := fun s sT =>
    (memLp_const (2 * α ^ (0.95 : ℝ))).mono' (mvh s).aestronglyMeasurable (.of_forall (vb s sT))
  have vhb : eLpNorm (vh τu) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (CT * Real.exp (2 * B ^ 2 * τu)) := by
    rw [eLpNorm_two_eq (Lvh τu τuT)]
    exact ENNReal.ofReal_le_ofReal (tailb τu τu0)
  obtain ⟨E1, E2⟩ := h.2.2 curveσ init (vh τu) (mvh τu) vhb
  -- the last coordinate of the labels
  have mlast : Measurable (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := by
    unfold lastPart
    fun_prop
  have mlab : AEMeasurable lab P := law.aemeasurable
  set U := fun ω => lastPart (mlab.mk lab ω) with hUd
  have mU : Measurable U := mlast.comp mlab.measurable_mk
  have eU : U =ᵐ[P] fun ω => lastPart (lab ω) := mlab.ae_eq_mk.mono fun ω h => by
    simp only [hUd, ← h]
  have hU : MeasurePreserving U P (gaussianReal 0 1) := by
    refine ⟨mU, ?_⟩
    have k := AEMeasurable.map_map_of_aemeasurable (g := lastPart (ι := ι)) (f := lab) mlast.aemeasurable mlab
    change _ = P.map (fun ω => lastPart (lab ω)) at k
    rw [Measure.map_congr eU, ← k, law.map_eq, map_lastPart_std]
  have dw : ∀ τ, HasDerivAt w (deriv w τ) τ := fun τ => (hw.deriv τ).differentiableAt.hasDerivAt
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (hw.deriv x).continuousAt
  have cdw : Continuous (deriv w) := by
    have e : deriv w = fun τ => t⁻¹ * (B * corrF (t * w τ * B) - w τ * corrF (t * w τ ^ 2)) :=
      funext fun τ => (hw.deriv τ).deriv
    rw [e]
    exact continuous_const.mul ((continuous_const.mul (continuous_corrF.comp ((continuous_const.mul cw).mul
      continuous_const))).sub (cw.mul (continuous_corrF.comp (continuous_const.mul (cw.pow 2)))))
  have wb : ∀ τ, |w τ| ≤ B := fun τ => by
    rw [abs_of_pos (hw.mem τ).1]
    exact (hw.mem τ).2.le
  obtain ⟨Y, aY, cmp⟩ := exists_lift st.curvature dw cdw wb path R0 vb iR hU τuT curveu
  set L := (0.91 : ℝ)⁻¹ with hL
  have L0 : 0 ≤ L := by
    rw [hL]
    norm_num
  -- the distance of the flow from the approximate trajectory
  have d0 : Real.exp (L * (T - τu)) * ‖X τu - Y τu‖ ≤ α ^ (1.4 : ℝ) := by
    refine le_trans (le_of_eq ?_) E1
    rw [norm_eq_sqrt_integral]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (X τu) (Y τu), aY τu τuT, eU] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have XY : ∀ τ ∈ Icc τu T, ‖X τ - Y τ‖ ≤ (1 + |Ca|) * α ^ (1.4 : ℝ) := by
    intro τ hτ
    refine (cmp τ hτ).trans ?_
    have a1 : Real.exp (L * (τ - τu)) * ‖X τu - Y τu‖ ≤ α ^ (1.4 : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) d0
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 _) L0
    have a2 : ∫ s in τu..τ, Real.exp (L * (τ - s)) * R s ≤ |Ca| * α ^ (1.4 : ℝ) := by
      have sub : Ioc τu τ ⊆ Iic T := fun s hs => hs.2.trans hτ.2
      have i1 : IntegrableOn (fun s => Real.exp (L * (T - s)) * R s) (Ioc τu τ) := iR.mono_set sub
      have i2 : IntegrableOn (fun s => Real.exp (L * (τ - s)) * R s) (Ioc τu τ) := by
        have e : (fun s => Real.exp (L * (τ - s)) * R s)
            = fun s => Real.exp (L * (τ - T)) * (Real.exp (L * (T - s)) * R s) := funext fun s => by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [e]
        exact i1.const_mul _
      have nn : ∀ s, 0 ≤ Real.exp (L * (T - s)) * R s := fun s => mul_nonneg (Real.exp_pos _).le (R0 s)
      rw [intervalIntegral.integral_of_le hτ.1]
      have s1 : ∫ s in Ioc τu τ, Real.exp (L * (τ - s)) * R s ≤ ∫ s in Ioc τu τ, Real.exp (L * (T - s)) * R s :=
        setIntegral_mono_on i2 i1 measurableSet_Ioc fun s _ => mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 _) L0)) (R0 s)
      have s2 : ∫ s in Ioc τu τ, Real.exp (L * (T - s)) * R s ≤ ∫ s in Iic T, Real.exp (L * (T - s)) * R s :=
        setIntegral_mono_set iR (.of_forall nn) (.of_forall fun s (hs : s ∈ Ioc τu τ) => sub hs)
      refine s1.trans (s2.trans (intR.trans ?_))
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge α0 α1 (by norm_num))
        (Real.rpow_nonneg α0.le _) (abs_nonneg _)
    rw [add_mul, one_mul]
    exact add_le_add a1 a2
  have p14 : 0 ≤ α ^ (1.4 : ℝ) := δ0.le
  have p95 : 0 ≤ α ^ (0.95 : ℝ) := Real.rpow_nonneg α0.le _
  have le95 : α ^ (1.4 : ℝ) ≤ α ^ (0.95 : ℝ) := Real.rpow_le_rpow_of_exponent_ge α0 α1 (by norm_num)
  have Ca0 : 0 ≤ |Ca| := abs_nonneg _
  constructor
  · -- the end
    have mW : AEStronglyMeasurable Ws (gaussianReal 0 1) := mWs.aestronglyMeasurable
    have L2W : MemLp Ws 2 (gaussianReal 0 1) :=
      ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (nWs.trans_lt ENNReal.ofReal_lt_top) :
        MemLp Ws 40 (gaussianReal 0 1)).mono_exponent (by norm_num)
    set z := fun ω => withLast (α • Ws (U ω)) (B * U ω) with hz
    set D := fun x => vh T x - α • Ws x with hD
    have LD : MemLp D 2 (gaussianReal 0 1) := (Lvh T le_rfl).sub (L2W.const_smul α)
    have LU : MemLp U 2 P :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving hU
    have mz : AEStronglyMeasurable z P := by
      have m1 : AEStronglyMeasurable (fun ω => α • Ws (U ω)) P :=
        ((mWs.comp mU).const_smul α).aestronglyMeasurable
      exact (continuous_withLast.comp_aestronglyMeasurable
        (m1.prodMk (mU.const_mul B).aestronglyMeasurable) :)
    set e := fun ω => Y T ω - z ω with he
    have me : AEStronglyMeasurable e P := (Lp.aestronglyMeasurable _).sub mz
    set k := |w T - B| with hk
    have dom : ∀ᵐ ω ∂P, ‖e ω‖ ≤ ‖D (U ω)‖ + k * ‖U ω‖ := by
      filter_upwards [aY T le_rfl] with ω h1
      have eq : e ω = withLast (D (U ω)) ((w T - B) * U ω) := by
        simp only [he, hz, hD]
        rw [h1]
        ext (i | i) <;> simp [withLast, joinE]
        ring
      have n : ‖withLast (D (U ω)) ((w T - B) * U ω)‖ ≤ ‖D (U ω)‖ + |(w T - B) * U ω| := by
        refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).1 ?_
        rw [norm_parts_sq, firstPart_withLast, lastPart_withLast, ← sq_abs ((w T - B) * U ω)]
        have := mul_nonneg (norm_nonneg (D (U ω))) (abs_nonneg ((w T - B) * U ω))
        linear_combination 2 * this
      rw [eq]
      refine n.trans_eq ?_
      rw [abs_mul, Real.norm_eq_abs (U ω)]
    have mD : MemLp (fun ω => ‖D (U ω)‖) 2 P := (LD.comp_measurePreserving hU).norm
    have mkU : MemLp (fun ω => k * ‖U ω‖) 2 P := LU.norm.const_mul k
    have mG : MemLp (fun ω => ‖D (U ω)‖ + k * ‖U ω‖) 2 P := mD.add mkU
    have Le : MemLp e 2 P := mG.mono' me dom
    have ne : (eLpNorm e 2 P).toReal ≤ (|Ca| + 1) * α ^ (1.4 : ℝ) := by
      have a1 : eLpNorm (fun ω => ‖D (U ω)‖) 2 P ≤ ENNReal.ofReal (|Ca| * α ^ (1.4 : ℝ)) := by
        have e1 : eLpNorm (fun ω => ‖D (U ω)‖) 2 P = eLpNorm D 2 (gaussianReal 0 1) := by
          rw [eLpNorm_norm (fun ω => D (U ω)) (LD.comp_measurePreserving hU).aestronglyMeasurable]
          exact eLpNorm_comp_measurePreserving LD.aestronglyMeasurable hU
        rw [e1, eLpNorm_two_eq LD]
        exact ENNReal.ofReal_le_ofReal (endb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) p14))
      have a2 : eLpNorm (fun ω => k * ‖U ω‖) 2 P ≤ ENNReal.ofReal (α ^ (1.4 : ℝ)) := by
        have f : (fun ω => k * ‖U ω‖) = k • fun ω => ‖U ω‖ := rfl
        have u1 : eLpNorm (fun ω => ‖U ω‖) 2 P = 1 := by
          rw [eLpNorm_norm U mU.aestronglyMeasurable]
          exact (eLpNorm_comp_measurePreserving (g := fun x : ℝ => x) aestronglyMeasurable_id hU).trans
            eLpNorm_id_gauss
        rw [f, eLpNorm_const_smul, u1, mul_one, Real.eNorm_of_nonneg (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hw.mem T).2)]
        exact wT
      have h : eLpNorm e 2 P ≤ ENNReal.ofReal ((|Ca| + 1) * α ^ (1.4 : ℝ)) := by
        refine (eLpNorm_mono_ae me (dom.mono fun ω h => h.trans (Real.le_norm_self _))).trans ?_
        refine (eLpNorm_add_le one_le_two).trans ((add_le_add a1 a2).trans_eq ?_)
        rw [← ENNReal.ofReal_add (mul_nonneg Ca0 p14) p14, add_mul, one_mul]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) p14) h
    have dom2 : ∀ᵐ ω ∂P, ‖X T ω - withLast (α • Ws (lastPart (lab ω))) (B * lastPart (lab ω))‖
        ≤ ‖(X T - Y T) ω‖ + ‖e ω‖ := by
      filter_upwards [Lp.coeFn_sub (X T) (Y T), eU] with ω h1 h2
      have eq : X T ω - withLast (α • Ws (lastPart (lab ω))) (B * lastPart (lab ω)) = (X T - Y T) ω + e ω := by
        rw [h1, Pi.sub_apply, ← h2]
        simp only [he, hz]
        abel
      rw [eq]
      exact norm_add_le _ _
    have mXY : MemLp (fun ω => ‖(X T - Y T) ω‖) 2 P := (Lp.memLp _).norm
    have mg : MemLp (fun ω => ‖(X T - Y T) ω‖ + ‖e ω‖) 2 P := mXY.add Le.norm
    refine (sqrt_integral_le mg dom2).trans ?_
    have tri : (eLpNorm (fun ω => ‖(X T - Y T) ω‖ + ‖e ω‖) 2 P).toReal
        ≤ ‖X T - Y T‖ + (eLpNorm e 2 P).toReal := by
      have e1 : eLpNorm (fun ω => ‖(X T - Y T) ω‖) 2 P = eLpNorm (⇑(X T - Y T)) 2 P :=
        eLpNorm_norm _ (Lp.aestronglyMeasurable _)
      have e2 : eLpNorm (fun ω => ‖e ω‖) 2 P = eLpNorm e 2 P := eLpNorm_norm e me
      rw [Lp.norm_def, ← ENNReal.toReal_add (Lp.eLpNorm_ne_top _) Le.eLpNorm_lt_top.ne]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _, Le.eLpNorm_lt_top.ne⟩) ?_
      exact (eLpNorm_add_le one_le_two).trans_eq (congrArg₂ (· + ·) e1 e2)
    refine tri.trans ((add_le_add (XY T ⟨τuT, le_rfl⟩) ne).trans ?_)
    have := mul_nonneg Ca0 p14
    linear_combination 3 * p14
  · -- the first part
    intro τ hτ
    rcases le_total τ τu with le | le
    · refine (E2 τ ⟨hτ.1, le⟩).trans (le95.trans (le_mul_of_one_le_left p95 ?_))
      linarith
    have dom : ∀ᵐ ω ∂P, ‖firstPart (X τ ω)‖ ≤ ‖(X τ - Y τ) ω‖ + 2 * α ^ (0.95 : ℝ) := by
      filter_upwards [Lp.coeFn_sub (X τ) (Y τ), aY τ hτ.2] with ω h1 h2
      have s1 : firstPart (X τ ω) = firstPart ((X τ - Y τ) ω) + vh τ (U ω) := by
        have s : ∀ x y : EuclideanSpace ℝ (ι ⊕ Unit), firstPart (x - y) = firstPart x - firstPart y := fun _ _ => rfl
        rw [h1, Pi.sub_apply, s, h2, firstPart_withLast, sub_add_cancel]
      have n : ∀ v : EuclideanSpace ℝ (ι ⊕ Unit), ‖firstPart v‖ ≤ ‖v‖ := fun v => by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [norm_parts_sq v]
        exact le_add_of_nonneg_right (sq_nonneg _)
      rw [s1]
      exact (norm_add_le _ _).trans (add_le_add (n _) (vb τ hτ.2 _))
    have mXY : MemLp (fun ω => ‖(X τ - Y τ) ω‖) 2 P := (Lp.memLp _).norm
    have mg : MemLp (fun ω => ‖(X τ - Y τ) ω‖ + 2 * α ^ (0.95 : ℝ)) 2 P := mXY.add (memLp_const _)
    refine (sqrt_integral_le mg dom).trans ?_
    have tri : (eLpNorm (fun ω => ‖(X τ - Y τ) ω‖ + 2 * α ^ (0.95 : ℝ)) 2 P).toReal
        ≤ ‖X τ - Y τ‖ + 2 * α ^ (0.95 : ℝ) := by
      have p2 : 0 ≤ 2 * α ^ (0.95 : ℝ) := mul_nonneg zero_le_two p95
      have mc : MemLp (fun _ : Ω => 2 * α ^ (0.95 : ℝ)) 2 P := memLp_const _
      have e1 : eLpNorm (fun ω => ‖(X τ - Y τ) ω‖) 2 P = eLpNorm (⇑(X τ - Y τ)) 2 P :=
        eLpNorm_norm _ (Lp.aestronglyMeasurable _)
      have e2 : (eLpNorm (fun _ : Ω => 2 * α ^ (0.95 : ℝ)) 2 P).toReal = 2 * α ^ (0.95 : ℝ) := by
        rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow, mul_one,
          toReal_eNorm, Real.norm_of_nonneg p2]
      rw [Lp.norm_def]
      nth_rw 2 [← e2]
      rw [← ENNReal.toReal_add (Lp.eLpNorm_ne_top _) mc.eLpNorm_lt_top.ne]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _, mc.eLpNorm_lt_top.ne⟩) ?_
      exact (eLpNorm_add_le one_le_two).trans_eq (congrArg (· + _) e1)
    refine tri.trans ((add_le_add (XY τ ⟨le, hτ.2⟩) le_rfl).trans ?_)
    have a1 := mul_le_mul_of_nonneg_left le95 (show 0 ≤ 1 + |Ca| by positivity)
    have := mul_nonneg Ca0 p95
    linear_combination a1 + 2 * p95 + this

end SGF.StartText

module

public import SinkhornGradientFlow.Independent.StartEnd
public import SinkhornGradientFlow.Independent.StartProductLaw
public import SinkhornGradientFlow.Flow.Realize

/-! # Lemma C.10, the start-up trajectory (lines 16930 to 17546) -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF

variable {ι : Type} [Fintype ι]
theorem startup [Nonempty ι] {B θ₀ K c₀ K₀ t₁ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05)
    (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) (ht₁ : 0 < t₁) {p : ℝ → PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
    {r : ℝ → EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (hp : ∀ t ∈ Ioo 0 t₁, IsStartTarget B θ₀ c₀ K₀ t (p t) (r t)) :
    ∃ C t₀ α₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → t < t₁ → ∀ α, 0 < α → α < α₀ →
      ∀ W : PTwo (EuclideanSpace ℝ ι), W.meas.support.Finite → ∫ w, w ∂W.meas = 0 →
        (∀ w ∈ W.meas.support, ‖w‖ ≤ K) → ∀ δ > 0,
        ∃ (p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
          (m : ℝ → EuclideanSpace ℝ ι),
          let r' : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => r t z + ⟪A (firstPart z), m (lastPart z / B)⟫
          HasDensity p'.meas (fun z => r' z * splitDensity B z) ∧ AnalyticOnNhd ℝ r' univ ∧ (∀ z, 0 < r' z) ∧
          (∀ x, m (-x) = m x) ∧ Integrable m (gaussianReal 0 1) ∧ ∫ x, m x ∂gaussianReal 0 1 = 0 ∧
          p'.meas.map firstPart = (p t).meas.map firstPart ∧ p'.meas.map lastPart = (p t).meas.map lastPart ∧
          covarianceBilin p'.meas = covarianceBilin (p t).meas ∧
          (∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (r' z / r t z)) z‖ < δ) ∧
          HessianGE 0.91 (fun z => -Real.log (r' z * splitDensity B z)) ∧
          ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ goal : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)),
            goal.meas = (W.meas.prod (lineGaussian B)).map (fun w => withLast (α • w.1) w.2) →
            ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
              (q 0).meas = (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))).map (fun z => σ • z) →
              ∃ T ≥ 0, dist (q T) goal ≤ C * α ^ (1.4 : ℝ) ∧
                ∀ u ∈ Icc 0 T, √(∫ z, ‖firstPart z‖ ^ 2 ∂(q u).meas) ≤ C * α ^ (0.95 : ℝ) := by
  obtain ⟨Ce, t₀e, α₀e, t0e, α0e, endstep⟩ :=
    StartText.startup_end (ι := ι) (c₀ := c₀) (K₀ := K₀) hB hB1 hB2 hθ hc₀ (max K 0)
  obtain ⟨-, Cp, κp, κp0, pert⟩ := StartText.perturbed_target (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  obtain ⟨Cc, κc, κc0, curv⟩ := StartText.perturbed_curvature (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  obtain ⟨a, C₁, κ₁, -, κ10, stage⟩ := StartText.stage_of_perturbed (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  refine ⟨|Ce| + 1, t₀e, min α₀e 1, by positivity, t0e, lt_min α0e one_pos, ?_⟩
  intro t t0 tt tt1 α α0 αlt W Wf Wc Wb δ δ0
  have α1 : α ≤ 1 := (αlt.trans_le (min_le_right _ _)).le
  have hpt := hp t ⟨t0, tt1⟩
  set ε₀ : Coeff := ⟨t⁻¹, inv_pos.2 t0⟩ with hε₀
  obtain ⟨-, -, w, w0, dw, -, mem, -, limbot, -⟩ := StartText.scalar_trajectory hB t0
  have hw : StartText.IsScalar B t w := ⟨w0, mem, dw⟩
  set κ := min κp (min κc (min (0.01 / (|Cc| + 1)) (min (δ / (2 * (|Cp| + 1))) κ₁))) with hκ
  have κ0 : 0 < κ := lt_min κp0 (lt_min κc0 (lt_min (div_pos (by norm_num) (by positivity))
    (lt_min (div_pos δ0 (by positivity)) κ10)))
  have κcc : κ ≤ κc := (min_le_right _ _).trans (min_le_left _ _)
  have κ01 : κ ≤ 0.01 / (|Cc| + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have κδ : κ ≤ δ / (2 * (|Cp| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have κ1 : κ ≤ κ₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the product law
  have p14 : 0 < α ^ (1.4 : ℝ) := Real.rpow_pos_of_pos α0 _
  obtain ⟨Ws, mWs, evWs, cenWs, bWs, π, π1, π2, πW, πd⟩ :=
    StartText.product_realization W Wf Wc Wb (div_pos p14 hB)
  have nWs : eLpNorm Ws 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (max K 0) := by
    refine (eLpNorm_le_of_ae_bound (C := max K 0) mWs.aestronglyMeasurable
      (.of_forall fun u => (bWs u).trans (le_max_left _ _))).trans ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  obtain ⟨m, T, prof, fin⟩ := endstep t t0 tt ε₀ rfl (p t) (r t) hpt w hw α α0
    (αlt.trans_le (min_le_left _ _)) Ws mWs evWs cenWs nWs κ κ0
  obtain ⟨pos, p', dens, m1, m2, -, -, -, logb, -, -⟩ :=
    pert t (p t) (r t) hpt κ (min_le_left _ _) m prof
  obtain ⟨an, hess⟩ :=
    curv t (p t) (r t) hpt κ κcc m prof
  have cm : Continuous m := continuousOn_univ.1 prof.analytic.continuousOn
  have im : Integrable m (gaussianReal 0 1) := by
    refine (integrable_const κ).mono' cm.aestronglyMeasurable (.of_forall fun x => ?_)
    have h := prof.bound 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero] at h
  -- the covariance
  have zero : StartText.IsProfile (fun _ : ℝ => (0 : EuclideanSpace ℝ ι)) 0 :=
    ⟨analyticOnNhd_const, fun _ => rfl, integral_zero _ _, fun k _ x => by
      have e : iteratedFDeriv ℝ k (fun _ : ℝ => (0 : EuclideanSpace ℝ ι)) = 0 := iteratedFDeriv_zero
      rw [e, Pi.zero_apply, norm_zero]⟩
  have dens0 : HasDensity (p t).meas (fun z => StartText.pertRatio B (r t) (fun _ => 0) z * splitDensity B z) := by
    have e : (fun z => StartText.pertRatio B (r t) (fun _ => 0) z * splitDensity B z)
        = fun z => r t z * splitDensity B z := funext fun z => by
      rw [StartText.pertRatio, inner_zero_right, add_zero]
    rw [e]
    exact hpt.density
  have st := stage t (p t) (r t) hpt κ κ1 m prof p' dens
  have st0 := stage t (p t) (r t) hpt 0 κ10.le (fun _ => 0) zero (p t) dens0
  have hr' : (fun z => r t z + ⟪StartText.pertA (firstPart z), m (lastPart z / B)⟫)
      = StartText.pertRatio B (r t) m := rfl
  refine ⟨p', StartText.pertA, m, dens, an, pos, prof.even, im, prof.centered, m1, m2, ?_, fun k hk z => ?_, ?_, ?_⟩
  · ext u w
    rw [st.cov, st0.cov]
  · refine lt_of_le_of_lt (logb k hk z) ?_
    have h1 : Cp * κ ≤ (|Cp| + 1) * κ :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) κ0.le
    have h2 : (|Cp| + 1) * κ ≤ δ / 2 := by
      refine (mul_le_mul_of_nonneg_left κδ (by positivity)).trans_eq ?_
      have : |Cp| + 1 ≠ 0 := by positivity
      field_simp
    linarith
  · intro z v
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hess z v)
    have k2 : Cc * κ ≤ 0.01 := by
      refine (mul_le_mul_of_nonneg_right (show Cc ≤ |Cc| + 1 from (le_abs_self _).trans (by linarith)) κ0.le).trans ?_
      have h := κ01
      rw [le_div_iff₀ (by positivity)] at h
      rwa [mul_comm]
    norm_num at k2 ⊢ <;> linarith
  intro ε hε goal hgoal
  have eε : ε = ε₀ := Subtype.ext hε
  subst eε
  have small : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ < B / 2 := by
    exact mem_of_superset (Ioo_mem_nhdsGT (half_pos hB)) fun σ h => h.2
  filter_upwards [fin p' dens, small, self_mem_nhdsWithin] with σ main σB σ0
  replace σ0 : (0 : ℝ) < σ := σ0
  intro q flow q0
  obtain ⟨Ω, mΩ, P, hP, X, curve, hq⟩ := flow
  -- the time `τ_σ` and the labels
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (dw x).continuousAt
  obtain ⟨τσ, wσ⟩ : ∃ τσ, w τσ = σ := by
    obtain ⟨τ1, h1, h2⟩ := ((limbot.eventually_lt_const σ0).and (eventually_le_atBot (0 : ℝ))).exists
    obtain ⟨τ, -, e⟩ := intermediate_value_Icc h2 cw.continuousOn (show σ ∈ Icc (w τ1) (w 0) from
      ⟨h1.le, by rw [w0]; exact σB.le⟩)
    exact ⟨τ, e⟩
  set lab := fun om => σ⁻¹ • X 0 om with hlab
  have mX : Measurable (X 0) := (Lp.stronglyMeasurable (X 0)).measurable
  have law : HasLaw lab (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))) P := by
    refine ⟨(mX.const_smul σ⁻¹).aemeasurable, ?_⟩
    have e : P.map (X 0) = (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))).map (fun z => σ • z) := by
      rw [← q0, hq 0 le_rfl, lawOf_meas]
    have k := Measure.map_map (μ := P) (g := fun z : EuclideanSpace ℝ (ι ⊕ Unit) => σ⁻¹ • z) (f := X 0)
      (measurable_const_smul _) mX
    change _ = P.map lab at k
    rw [← k, e, Measure.map_map (measurable_const_smul _) (measurable_const_smul _)]
    have i : ((fun z : EuclideanSpace ℝ (ι ⊕ Unit) => σ⁻¹ • z) ∘ fun z => σ • z) = id :=
      funext fun z => inv_smul_smul₀ σ0.ne' z
    rw [i, Measure.map_id]
  obtain ⟨τT, bound⟩ := main Ω P lab (fun τ => X (t⁻¹ * (τ - τσ))) τσ law wσ
  have ti : 0 < t⁻¹ := inv_pos.2 t0
  have scaled : StartText.IsScaledCurve ε₀ p' (fun τ => X (t⁻¹ * (τ - τσ))) τσ T := by
    intro τ hτ
    have nn : ∀ s, τσ ≤ s → 0 ≤ t⁻¹ * (s - τσ) := fun s hs => mul_nonneg ti.le (sub_nonneg.2 hs)
    have d := IsCharacteristicCurve.hasDerivWithinAt (ε := fun _ => ε₀) continuous_const curve (nn τ hτ.1)
    have dr : HasDerivWithinAt (fun s => t⁻¹ * (s - τσ)) t⁻¹ (Icc τσ T) τ := by
      refine (((hasDerivAt_id τ).sub_const τσ).const_mul t⁻¹).hasDerivWithinAt.congr_deriv ?_
      rw [mul_one]
    exact d.scomp τ dr fun s hs => nn s hs.1
  have start : (fun τ => X (t⁻¹ * (τ - τσ))) τσ =ᵐ[P] fun om => σ • lab om := by
    refine .of_forall fun om => ?_
    simp only [sub_self, mul_zero, hlab]
    rw [smul_inv_smul₀ σ0.ne']
  obtain ⟨end1, first⟩ := bound scaled start
  set Xs := fun τ => X (t⁻¹ * (τ - τσ)) with hXs
  set Tf := t⁻¹ * (T - τσ) with hTf
  have Tf0 : 0 ≤ Tf := mul_nonneg ti.le (sub_nonneg.2 τT)
  refine ⟨Tf, Tf0, ?_, fun u hu => ?_⟩
  · have mfirst : Measurable fun x : ℝ => withLast (α • Ws x) (B * x) :=
      ((StartText.continuous_withLast (ι := ι)).measurable.comp ((mWs.const_smul α).prodMk (measurable_const_mul B)) :)
    have mlast : Measurable (lastPart : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) := by
      unfold lastPart
      fun_prop
    set U := fun om => lastPart (lab om) with hU
    have mU : Measurable U := mlast.comp (mX.const_smul σ⁻¹)
    have lawU : P.map U = gaussianReal 0 1 := by
      have k := Measure.map_map (μ := P) (g := lastPart (ι := ι)) (f := lab) mlast (mX.const_smul σ⁻¹)
      change _ = P.map U at k
      rw [← k, law.map_eq, StartText.map_lastPart_std]
    set F := fun om => withLast (α • Ws (U om)) (B * U om) with hF
    have mF : Measurable F := mfirst.comp mU
    have LF : MemLp F 2 P := by
      have hb : MemLp (fun x : ℝ => α * max K 0 + |B| * ‖x‖) 2 (gaussianReal 0 1) :=
        (memLp_const _).add ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).norm.const_mul _)
      have h : MemLp (fun x => withLast (α • Ws x) (B * x)) 2 (gaussianReal 0 1) := by
        refine hb.mono' mfirst.aestronglyMeasurable (.of_forall fun x => ?_)
        have n : ‖withLast (α • Ws x) (B * x)‖ ≤ ‖α • Ws x‖ + |B * x| := by
          refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).1 ?_
          rw [StartText.norm_parts_sq, StartText.firstPart_withLast, StartText.lastPart_withLast, ← sq_abs (B * x)]
          have := mul_nonneg (norm_nonneg (α • Ws x)) (abs_nonneg (B * x))
          linear_combination 2 * this
        refine n.trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg α0.le]
          exact mul_le_mul_of_nonneg_left ((bWs x).trans (le_max_left _ _)) α0.le
        · rw [abs_mul, Real.norm_eq_abs]
      rw [← lawU] at h
      exact h.comp_of_map mU.aemeasurable
    set Z : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P := LF.toLp F with hZ
    have qT : q Tf = lawOf (Xs T) := by
      rw [hq Tf Tf0]
    have d1 : dist (lawOf (Xs T)) (lawOf Z) ≤ |Ce| * α ^ (1.4 : ℝ) := by
      refine (dist_lawOf_le _ _).trans ?_
      rw [StartText.norm_eq_sqrt_integral]
      refine le_trans (le_of_eq ?_) (end1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) p14.le))
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Xs T) Z, LF.coeFn_toLp] with om h1 h2
      rw [h1, Pi.sub_apply, h2]
    -- the second coupling
    have pπ : IsProbabilityMeasure π := by
      refine ⟨?_⟩
      have h : (π.map Prod.fst) univ = 1 := by
        rw [π1, measure_univ]
      rwa [Measure.map_apply measurable_fst .univ, preimage_univ] at h
    set G := fun z : ℝ × ℝ => withLast (α • Ws z.1) (B * z.2) with hG
    set H := fun z : ℝ × ℝ => withLast (α • Ws z.1) (B * z.1) with hH
    have mG : Measurable G := ((StartText.continuous_withLast (ι := ι)).measurable.comp
      (((mWs.comp measurable_fst).const_smul α).prodMk (measurable_snd.const_mul B)) :)
    have mH : Measurable H := mfirst.comp measurable_fst
    have LH : MemLp H 2 π := by
      have h : MemLp (fun x => withLast (α • Ws x) (B * x)) 2 (π.map Prod.fst) := by
        rw [π1, ← lawU]
        exact (memLp_map_measure_iff mfirst.aestronglyMeasurable mU.aemeasurable).2 LF
      exact h.comp_of_map measurable_fst.aemeasurable
    have i2 : MemLp (fun z : ℝ × ℝ => z.2 - z.1) 2 π := by
      have g2 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)
      have a1 : MemLp (fun z : ℝ × ℝ => z.1) 2 π := by
        have h := g2
        rw [← π1] at h
        exact h.comp_of_map measurable_fst.aemeasurable
      have a2 : MemLp (fun z : ℝ × ℝ => z.2) 2 π := by
        have h := g2
        rw [← π2] at h
        exact h.comp_of_map measurable_snd.aemeasurable
      exact a2.sub a1
    have GH : ∀ z, G z - H z = withLast 0 (B * (z.2 - z.1)) := fun z => by
      ext (i | i) <;> simp [hG, hH, withLast, joinE, mul_sub]
    have nGH : ∀ z, ‖G z - H z‖ = B * ‖z.2 - z.1‖ := fun z => by
      rw [GH]
      have e : ‖withLast (0 : EuclideanSpace ℝ ι) (B * (z.2 - z.1))‖ = |B * (z.2 - z.1)| := by
        refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
        rw [StartText.norm_parts_sq, StartText.firstPart_withLast, StartText.lastPart_withLast, norm_zero,
          zero_pow two_ne_zero, zero_add, sq_abs]
      rw [e, abs_mul, abs_of_pos hB, Real.norm_eq_abs]
    have LG : MemLp G 2 π := by
      have h : MemLp (fun z => G z - H z) 2 π :=
        (i2.norm.const_mul B).mono' (mG.sub mH).aestronglyMeasurable (.of_forall fun z => (nGH z).le)
      refine (h.add LH).ae_eq (.of_forall fun z => ?_)
      exact sub_add_cancel _ _
    have lZ : lawOf (LH.toLp H) = lawOf Z := by
      refine PTwo.ext_meas ?_
      rw [lawOf_meas, lawOf_meas, Measure.map_congr LH.coeFn_toLp, Measure.map_congr LF.coeFn_toLp]
      have a1 : H = (fun x => withLast (α • Ws x) (B * x)) ∘ Prod.fst := rfl
      have a2 : F = (fun x => withLast (α • Ws x) (B * x)) ∘ U := rfl
      rw [a1, a2, ← Measure.map_map mfirst measurable_fst, ← Measure.map_map mfirst mU, π1, lawU]
    have lG : lawOf (LG.toLp G) = goal := by
      refine PTwo.ext_meas ?_
      rw [lawOf_meas, Measure.map_congr LG.coeFn_toLp, hgoal]
      have mk : Measurable fun w : EuclideanSpace ℝ ι × ℝ => withLast (α • w.1) w.2 :=
        ((StartText.continuous_withLast (ι := ι)).measurable.comp ((measurable_fst.const_smul α).prodMk measurable_snd) :)
      have a1 : G = (fun w : EuclideanSpace ℝ ι × ℝ => withLast (α • w.1) w.2) ∘
          (Prod.map id (fun x => B * x)) ∘ fun z => (Ws z.1, z.2) := rfl
      have m3 : Measurable fun z : ℝ × ℝ => (Ws z.1, z.2) := (mWs.comp measurable_fst).prodMk measurable_snd
      have m4 : Measurable (Prod.map (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun x : ℝ => B * x)) :=
        measurable_id.prodMap (measurable_const_mul B)
      rw [a1, ← Measure.map_map mk (m4.comp m3), ← Measure.map_map m4 m3, πW,
        ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul B), Measure.map_id,
        ← StartText.lineGaussian_eq_map]
    have d2 : dist (lawOf Z) goal ≤ α ^ (1.4 : ℝ) := by
      rw [← lZ, ← lG, dist_comm]
      refine (dist_lawOf_le _ _).trans ?_
      rw [StartText.norm_eq_sqrt_integral]
      have e : ∫ z, ‖(LG.toLp G - LH.toLp H) z‖ ^ 2 ∂π = B ^ 2 * ∫ z, (z.2 - z.1) ^ 2 ∂π := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (LG.toLp G) (LH.toLp H), LG.coeFn_toLp, LH.coeFn_toLp] with z h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, nGH, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB.le]
      refine (mul_le_mul_of_nonneg_left πd hB.le).trans_eq ?_
      have := hB.ne'
      field_simp
    rw [qT]
    refine (dist_triangle _ (lawOf Z) _).trans ((add_le_add d1 d2).trans_eq ?_)
    rw [add_mul, one_mul]
  · set τ := τσ + u * t with hτ
    have tt' : t⁻¹ * (τ - τσ) = u := by
      rw [hτ, add_sub_cancel_left, mul_comm, mul_assoc, mul_inv_cancel₀ t0.ne', mul_one]
    have τmem : τ ∈ Icc τσ T := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg hu.1 t0.le), ?_⟩
      have h := mul_le_mul_of_nonneg_right hu.2 t0.le
      have e : Tf * t = T - τσ := by
        rw [hTf, mul_comm, ← mul_assoc, mul_inv_cancel₀ t0.ne', one_mul]
      rw [e] at h
      rw [hτ]
      linarith
    have h := first τ τmem
    rw [tt'] at h
    have e : ∫ z, ‖firstPart z‖ ^ 2 ∂(q u).meas = ∫ om, ‖firstPart (X u om)‖ ^ 2 ∂P := by
      have cf : Continuous fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ‖firstPart z‖ ^ 2 := by
        unfold firstPart
        fun_prop
      rw [hq u hu.1, lawOf_meas, integral_map (Lp.aestronglyMeasurable _).aemeasurable cf.aestronglyMeasurable]
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (Real.rpow_nonneg α0.le _))

end SGF

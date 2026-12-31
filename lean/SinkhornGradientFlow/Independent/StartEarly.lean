module

public import SinkhornGradientFlow.Independent.StartSpeed
public import SinkhornGradientFlow.Independent.StartRatio

/-! # The first stage: the linear flow from `σ` times a bounded centred variable (lines 17435 to 17459) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-- the field near the origin on a centred source in the ball of radius `r ≤ 1` -/
lemma stage_field {B b a C₁ t Cf : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {ε : Coeff} (hε : ε.1 = t⁻¹)
    {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))} (hp : IsStageTarget B b a C₁ p)
    (hCf : ∀ t, 0 < t → t ≤ 1 → ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)))
      (Sg : EuclideanSpace ℝ (ι ⊕ Unit) →L[ℝ] EuclideanSpace ℝ (ι ⊕ Unit)),
      GaussianMomentLE a C₁ p.meas → ∫ y, y ∂p.meas = 0 → (∀ u w, covarianceBilin p.meas u w = ⟪Sg u, w⟫) →
      ∀ r, 0 < r → r ≤ 1 → ∀ q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), q.meas (Metric.closedBall 0 r)ᶜ = 0 →
        ∫ x, x ∂q.meas = 0 → ∀ x, ‖x‖ ≤ r →
        ‖ε.1 • fderiv ℝ (velocity ε q p) x - Sg‖ ≤ Cf * (t * r + r ^ 2) ∧
        ‖ε.1 • velocity ε q p x - Sg x‖ ≤ Cf * (t * r ^ 2 + r ^ 3))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (hZ : ∫ ω, Z ω ∂P = 0) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (bd : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ r) : ∀ᵐ ω ∂P, ‖ε.1 • drift ε p Z ω - sigmaL b B (Z ω)‖ ≤ 2 * |Cf| * r ^ 2 := by
  have m := measurePreserving_lawOf Z
  have ball : (lawOf Z).meas (Metric.closedBall 0 r)ᶜ = 0 := by
    rw [← m.map_eq, Measure.map_apply m.measurable Metric.isClosed_closedBall.measurableSet.compl]
    refine measure_mono_null (fun ω h => ?_) (ae_iff.1 bd)
    exact fun c => h (mem_closedBall_zero_iff.2 c)
  have cen : ∫ x, x ∂(lawOf Z).meas = 0 := by
    have i := integral_map (μ := P) m.measurable.aemeasurable
      (f := fun y : EuclideanSpace ℝ (ι ⊕ Unit) => y) aestronglyMeasurable_id
    rw [m.map_eq] at i
    rw [i, hZ]
  have cv : ∀ u w, covarianceBilin p.meas u w = ⟪sigmaL b B u, w⟫ := fun u w => by
    rw [hp.cov, inner_sigmaL]
  filter_upwards [coeFn_drift ε p Z, bd] with ω h1 h2
  rw [h1]
  have h := (hCf t ht ht1 ε hε p (sigmaL b B) hp.moment hp.centered cv r r0 r1 (lawOf Z) ball cen (Z ω) h2).2
  refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cf) (by positivity)).trans ?_)
  have a1 : t * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left (sq_nonneg r) ht1
  have a2 : r ^ 3 ≤ r ^ 2 := pow_le_pow_of_le_one r0.le r1 (by norm_num)
  have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (abs_nonneg Cf)
  linear_combination this

/-- a scaled curve that starts centred stays centred -/
lemma stage_centered {B b a C₁ : ℝ} {ε : Coeff} {p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))} (hp : IsStageTarget B b a C₁ p)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P} {τσ τu : ℝ} (hX : IsScaledCurve ε p X τσ τu)
    (h0 : ∫ ω, X τσ ω ∂P = 0) : ∀ s ∈ Icc τσ τu, ∫ ω, X s ω ∂P = 0 := by
  intro s hs
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_zero_right]
  set c := (memLp_const v : MemLp (fun _ : Ω => v) 2 P).toLp _ with hc
  set m := fun z => ⟪c, X z⟫ with hm
  have me : ∀ z, m z = ⟪v, ∫ ω, X z ω ∂P⟫ := fun z => inner_const_toLp v (X z)
  have dm : ∀ z ∈ Icc τσ τu, HasDerivWithinAt m (-(ε.1 * m z)) (Icc τσ τu) z := fun z hz => by
    have h := (innerSL ℝ c).hasFDerivAt.comp_hasDerivWithinAt z (hX z hz)
    refine h.congr_deriv ?_
    rw [innerSL_apply_apply, real_inner_smul_right, hc, inner_const_toLp, integral_drift, hp.centered, zero_sub,
      inner_neg_right, me, mul_neg]
  have anti : AntitoneOn (fun z => m z ^ 2) (Icc τσ τu) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun z hz => ((dm z hz).pow 2).continuousWithinAt) (fun z hz => ((dm z (interior_subset hz)).pow 2).mono
        interior_subset) fun z _ => ?_
    have e : ((2 : ℕ) : ℝ) * m z ^ (2 - 1) * -(ε.1 * m z) = -(2 * ε.1 * m z ^ 2) := by
      push_cast
      ring
    rw [e]
    exact neg_nonpos.2 (mul_nonneg (mul_nonneg zero_le_two ε.2.le) (sq_nonneg _))
  have h := anti (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
  dsimp only at h
  have z0 : m τσ = 0 := by rw [me, h0, inner_zero_right]
  rw [z0, zero_pow two_ne_zero] at h
  rw [← me]
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))

/-- **l. 17435–17459**: the curve that starts at `σ` times a centred variable bounded by `R_σ` follows the linear flow until
`w = u_σ = (log(1/σ))⁻³` -/
theorem early_stage {B b a C₁ t : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hb : 0 ≤ b) (hbB : b ≤ 1) (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ 1)
    {w : ℝ → ℝ} (hw : IsScalar B t w) {ε : Coeff} (hε : ε.1 = t⁻¹) (A₀ : ℝ) : ∃ C, ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ∀ p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)), IsStageTarget B b a C₁ p → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (X : ℝ → Lp (EuclideanSpace ℝ (ι ⊕ Unit)) 2 P) (τσ τu : ℝ), w τσ = σ →
      w τu = Real.log (1 / σ) ^ (-3 : ℝ) → IsScaledCurve ε p X τσ τu → ∫ ω, X τσ ω ∂P = 0 →
      (∀ᵐ ω ∂P, ‖X τσ ω‖ ≤ σ * (A₀ * √(Real.log (1 / σ)))) → ∀ τ ∈ Icc τσ τu, ∀ᵐ ω ∂P,
        ‖X τ ω‖ ≤ C * √(Real.log (1 / σ)) * w τ ∧
        ‖X τ ω - withLast (Real.exp (b * (τ - τσ)) • firstPart (X τσ ω)) (Real.exp (B ^ 2 * (τ - τσ)) * lastPart (X τσ ω))‖ ≤
          C * Real.log (1 / σ) * w τ ^ 2 := by
  obtain ⟨Cf, hCf⟩ := field_near_origin (EuclideanSpace ℝ (ι ⊕ Unit)) (a := a) (C₁ := C₁) ha
  set C := |Cf| with hC
  have C0 : 0 ≤ C := abs_nonneg _
  set A := |A₀| + 1 with hA
  have A1 : 1 ≤ A := le_add_of_nonneg_left (abs_nonneg _)
  have A0 : 0 < A := one_pos.trans_le A1
  set c₀ := B ^ 4 * t ^ 2 + 1 with hc₀
  have c00 : 0 < c₀ := by positivity
  set μ := (16 * C + 2 * c₀) / B ^ 2 with hμ
  set κ := 64 * C * A ^ 2 / B ^ 2 + 1 with hκ
  have μ0 : 0 ≤ μ := by positivity
  have κ0 : 0 < κ := by positivity
  set L₀ := max (max 24 (μ * A / Real.log 2)) (max (4 * A) (4 * c₀ / B ^ 2)) with hL₀
  refine ⟨max (2 * A) κ, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-L₀))] with σ hσ
  intro p hp Ω _ P _ X τσ τu wσ wu curve cen start τ hτ
  set L := Real.log (1 / σ) with hL
  have σ0 : 0 < σ := hσ.1
  have LL : L₀ < L := by
    rw [hL, one_div, Real.log_inv, lt_neg]
    exact (Real.log_lt_iff_lt_exp σ0).2 hσ.2
  have L24 : 24 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans LL.le
  have Lμ : μ * A / Real.log 2 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans LL.le
  have LA : 4 * A ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans LL.le
  have Lc : 4 * c₀ / B ^ 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans LL.le
  have L1 : 1 ≤ L := le_trans (by norm_num) L24
  have L0 : 0 < L := one_pos.trans_le L1
  have sL : 1 ≤ √L := Real.one_le_sqrt.2 L1
  set u := L ^ (-3 : ℝ) with hu
  have ue : u = (L ^ 3)⁻¹ := by
    rw [hu, Real.rpow_neg L0.le]
    norm_num
  have u0 : 0 < u := by positivity
  have uL : u ≤ 1 / L := by
    rw [ue, one_div]
    exact inv_anti₀ L0 (le_self_pow₀ L1 three_ne_zero)
  have u1 : u ≤ 1 := uL.trans (by rwa [div_le_one L0])
  have σu : σ ≤ u := by
    have e : σ = Real.exp (-L) := by
      rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log σ0]
    rw [e, ue, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have h := Real.pow_div_factorial_le_exp L L0.le 4
    refine le_trans ?_ h
    rw [le_div_iff₀ (by positivity), show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial], pow_succ L 3]
    exact mul_le_mul_of_nonneg_left L24 (pow_nonneg L0.le 3)
  obtain ⟨-, -, w', w0, dw, uniq, mem, sm, -⟩ := scalar_trajectory hB ht
  have ew : w = w' := uniq w hw.start hw.deriv
  have mono : StrictMono w := by rw [ew]; exact sm
  have τle : τσ ≤ τu := mono.le_iff_le.1 (by rw [wσ, wu]; exact σu)
  have wpos : ∀ s, 0 < w s := fun s => (hw.mem s).1
  have wle : ∀ s ∈ Icc τσ τu, w s ≤ u := fun s hs => by
    rw [← wu]
    exact mono.monotone hs.2
  have cenS := stage_centered hp curve cen
  -- the barrier for `X`
  set z := fun s => A * √L * w s with hz
  set R := fun s => z s * Real.exp (μ * z s) with hR
  have z0 : ∀ s, 0 < z s := fun s => mul_pos (mul_pos A0 (one_pos.trans_le sL)) (wpos s)
  have R0 : ∀ s, 0 < R s := fun s => mul_pos (z0 s) (Real.exp_pos _)
  have zL : ∀ s ∈ Icc τσ τu, z s ≤ A / L := by
    intro s hs
    have sq : √L * u ≤ 1 / L := by
      have le : √L ≤ L := Real.sqrt_le_iff.2 ⟨L0.le, le_self_pow₀ L1 two_ne_zero⟩
      refine (mul_le_mul_of_nonneg_right le u0.le).trans ?_
      rw [ue, pow_succ' L 2, mul_inv, ← mul_assoc, mul_inv_cancel₀ L0.ne', one_mul, one_div]
      exact inv_anti₀ L0 (le_self_pow₀ L1 two_ne_zero)
    have h := mul_le_mul_of_nonneg_left (wle s hs) (mul_nonneg A0.le (Real.sqrt_nonneg L))
    refine h.trans ?_
    rw [mul_assoc, div_eq_mul_one_div A]
    exact mul_le_mul_of_nonneg_left sq A0.le
  have z4 : ∀ s ∈ Icc τσ τu, z s ≤ 1 / 4 := fun s hs => (zL s hs).trans (by
    rw [div_le_iff₀ L0]
    linarith)
  have eμ : ∀ s ∈ Icc τσ τu, Real.exp (μ * z s) ≤ 2 := by
    intro s hs
    have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h : μ * z s ≤ Real.log 2 := by
      refine (mul_le_mul_of_nonneg_left (zL s hs) μ0).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ L0]
      rw [div_le_iff₀ l2] at Lμ
      linarith
    refine (Real.exp_le_exp.2 h).trans_eq (Real.exp_log two_pos)
  have Rz : ∀ s ∈ Icc τσ τu, R s ≤ 2 * z s := fun s hs => by
    have h := mul_le_mul_of_nonneg_left (eμ s hs) (z0 s).le
    rw [mul_comm (z s) 2] at h
    exact h
  have R2 : ∀ s ∈ Icc τσ τu, 2 * R s ≤ 1 := fun s hs => by
    linarith [Rz s hs, z4 s hs]
  choose e de e0 eb using scalar_logderiv hB ht hw
  have dw' : ∀ s, HasDerivAt w ((B ^ 2 - e s) * w s) s := fun s => by
    have d0 := hw.deriv s
    have d1 := (d0.log (wpos s).ne').sub ((hasDerivAt_id s).const_mul (B ^ 2))
    have u' := (de s).unique d1
    have v : t⁻¹ * (B * corrF (t * w s * B) - w s * corrF (t * w s ^ 2)) = (B ^ 2 - e s) * w s := by
      rw [mul_one] at u'
      have := (wpos s).ne'
      rw [eq_sub_iff_add_eq] at u'
      have q : (t⁻¹ * (B * corrF (t * w s * B) - w s * corrF (t * w s ^ 2))) / w s = B ^ 2 - e s := by
        rw [← u']
        ring
      rwa [div_eq_iff this] at q
    exact v ▸ d0
  set R' := fun s => R s * ((B ^ 2 - e s) * (1 + μ * z s)) with hR'
  have dR : ∀ s, HasDerivAt R (R' s) s := fun s => by
    have dz : HasDerivAt z ((B ^ 2 - e s) * z s) s := by
      refine ((dw' s).const_mul (A * √L)).congr_deriv ?_
      rw [hz]
      ring
    refine (dz.mul ((dz.const_mul μ).exp)).congr_deriv ?_
    rw [hR', hR]
    ring
  have wz : ∀ s, w s ≤ z s := fun s =>
    le_mul_of_one_le_left (wpos s).le (one_le_mul_of_one_le_of_one_le A1 sL)
  have eL : ∀ s ∈ Icc τσ τu, e s ≤ c₀ * w s ∧ e s ≤ c₀ * z s ∧ e s ≤ B ^ 2 / 4 := by
    intro s hs
    have w1 : w s ≤ 1 := (wle s hs).trans u1
    have a1 : e s ≤ c₀ * w s := (eb s).trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_left (wpos s).le w1) c00.le)
    refine ⟨a1, a1.trans (mul_le_mul_of_nonneg_left (wz s) c00.le), ?_⟩
    refine a1.trans ((mul_le_mul_of_nonneg_left ((wle s hs).trans uL) c00.le).trans ?_)
    rw [mul_one_div, div_le_iff₀ L0]
    rw [div_le_iff₀ (by positivity)] at Lc
    linarith
  have speedR : ∀ s ∈ Icc τσ τu, B ^ 2 * R s + 8 * C * R s ^ 2 ≤ R' s := by
    intro s hs
    have z0' := (z0 s).le
    have μz : μ * z s ≤ 1 := by
      have h := eμ s hs
      have := Real.add_one_le_exp (μ * z s)
      linarith
    have p1 : e s * (1 + μ * z s) ≤ 2 * (c₀ * z s) := by
      have h := mul_le_mul (eL s hs).2.1 (show 1 + μ * z s ≤ 2 by linarith) (by positivity) (mul_nonneg c00.le z0')
      linarith
    have p2 : B ^ 2 * (μ * z s) = (16 * C + 2 * c₀) * z s := by
      rw [hμ]
      have := hB.ne'
      field_simp
    have p3 : 8 * C * R s ≤ 16 * C * z s := by
      have := mul_le_mul_of_nonneg_left (Rz s hs) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) C0)
      linear_combination this
    have key : B ^ 2 + 8 * C * R s ≤ (B ^ 2 - e s) * (1 + μ * z s) := by
      have x : (B ^ 2 - e s) * (1 + μ * z s) = B ^ 2 + B ^ 2 * (μ * z s) - e s * (1 + μ * z s) := by ring
      rw [x, p2]
      linarith
    have h := mul_le_mul_of_nonneg_left key (R0 s).le
    refine le_trans (le_of_eq ?_) h
    ring
  have XR : ∀ s ∈ Icc τσ τu, ∀ᵐ ω ∂P, ‖X s ω‖ ≤ R s := by
    refine ae_norm_le_of_barrier (U' := fun s => ε.1 • drift ε p (X s)) (ρ' := R') (K := 2 * (4 * (0.91 : ℝ)⁻¹ + B ^ 2))
      curve (fun s _ => dR s) (fun s _ => R0 s) ?_ ?_
    · refine start.mono fun ω h => h.trans ?_
      have a1 : σ * (A₀ * √L) ≤ z τσ := by
        have h1 := mul_le_mul_of_nonneg_right (show A₀ ≤ A by linarith [le_abs_self A₀]) (Real.sqrt_nonneg L)
        refine (mul_le_mul_of_nonneg_left h1 σ0.le).trans_eq ?_
        rw [hz]
        dsimp only
        rw [wσ]
        ring
      exact a1.trans (le_mul_of_one_le_right (z0 _).le (Real.one_le_exp (mul_nonneg μ0 (z0 _).le)))
    · intro s hs Q hQ
      have hs' := Ico_subset_Icc_self hs
      refine radial_speed (m := 0.91) (b := b) (δ := 8 * C * R s ^ 2) (by norm_num) hb hbB hB1 (R0 s) hp.curvature
        hp.centered (fun Z hZ r hr bd r0 => ?_) (speedR s hs') (X s) Q (cenS s hs') hQ
      have r1 : r ≤ 1 := hr.trans (R2 s hs')
      refine (stage_field ht ht1 hε hp hCf Z hZ r0 r1 bd).mono fun ω h => h.trans ?_
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le hr 2) (mul_nonneg zero_le_two C0)
      linear_combination this
  -- the barrier for the difference with the linear flow
  set Y₁ := (firstL (ι := ι)).compLp (X τσ) with hY₁
  set Y₂ := (lastL (ι := ι)).compLp (X τσ) with hY₂
  set D := fun s => X s - (Real.exp (b * (s - τσ)) • Y₁ + Real.exp (B ^ 2 * (s - τσ)) • Y₂) with hD
  set D' := fun s => ε.1 • drift ε p (X s) - ((b * Real.exp (b * (s - τσ))) • Y₁
      + (B ^ 2 * Real.exp (B ^ 2 * (s - τσ))) • Y₂) with hD'
  set ρ := fun s => κ * L * w s ^ 2 with hρ
  set ρ' := fun s => 2 * (B ^ 2 - e s) * ρ s with hρ'
  have ρ0 : ∀ s, 0 < ρ s := fun s => mul_pos (mul_pos κ0 L0) (pow_pos (wpos s) 2)
  have Dv : ∀ s, ∀ᵐ ω ∂P, D s ω = X s ω - (Real.exp (b * (s - τσ)) • firstL (X τσ ω)
      + Real.exp (B ^ 2 * (s - τσ)) • lastL (X τσ ω)) := by
    intro s
    set c1 := Real.exp (b * (s - τσ))
    set c2 := Real.exp (B ^ 2 * (s - τσ))
    filter_upwards [Lp.coeFn_sub (X s) (c1 • Y₁ + c2 • Y₂), Lp.coeFn_add (c1 • Y₁) (c2 • Y₂), Lp.coeFn_smul c1 Y₁,
      Lp.coeFn_smul c2 Y₂, firstL.coeFn_compLp (X τσ), lastL.coeFn_compLp (X τσ)] with ω h1 h2 h3 h4 h5 h6
    change (X s - (c1 • Y₁ + c2 • Y₂) : Lp _ 2 P) ω = _
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, hY₁, hY₂, h5, h6]
  have dD : ∀ s ∈ Icc τσ τu, HasDerivWithinAt D (D' s) (Icc τσ τu) s := by
    intro s hs
    have de1 : ∀ k : ℝ, HasDerivAt (fun r => Real.exp (k * (r - τσ))) (k * Real.exp (k * (s - τσ))) s := fun k => by
      refine (((hasDerivAt_id s).sub_const τσ).const_mul k).exp.congr_deriv ?_
      simp [mul_comm]
    exact (curve s hs).sub (((de1 b).smul_const Y₁).add ((de1 (B ^ 2)).smul_const Y₂)).hasDerivWithinAt
  have DR : ∀ s ∈ Icc τσ τu, ∀ᵐ ω ∂P, ‖D s ω‖ ≤ ρ s := by
    refine ae_norm_le_of_barrier (U' := D') (ρ' := ρ') (K := 2 * B ^ 2) dD (fun s _ => ?_) (fun s _ => ρ0 s) ?_ ?_
    · refine (((dw' s).pow 2).const_mul (κ * L)).congr_deriv ?_
      rw [hρ', hρ]
      push_cast
      ring
    · refine (Dv τσ).mono fun ω h => ?_
      have z1 : D τσ ω = 0 := by
        rw [h, sub_self, mul_zero, mul_zero, Real.exp_zero, one_smul, one_smul, sub_eq_zero]
        ext (i | i) <;> simp [firstL_apply, lastL_apply, withLast, joinE, firstPart, lastPart]
      rw [z1, norm_zero]
      exact (ρ0 _).le
    · intro s hs Q hQ
      have hs' := Ico_subset_Icc_self hs
      have R1 : R s ≤ 1 := by linarith [R2 s hs', R0 s]
      have fX := stage_field ht ht1 hε hp hCf (X s) (cenS s hs') (R0 s) R1 (XR s hs')
      have sp : B ^ 2 * ρ s + 8 * C * R s ^ 2 ≤ ρ' s := by
        have a1 : 8 * C * R s ^ 2 ≤ 32 * C * A ^ 2 * (L * w s ^ 2) := by
          have h := pow_le_pow_left₀ (R0 s).le (Rz s hs') 2
          have e1 : (2 * z s) ^ 2 = 4 * A ^ 2 * (L * w s ^ 2) := by
            rw [hz]
            dsimp only
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt L0.le]
            ring
          rw [e1] at h
          have := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) C0)
          linear_combination this
        have a2 : 32 * C * A ^ 2 * (L * w s ^ 2) ≤ B ^ 2 / 2 * ρ s := by
          have k : B ^ 2 / 2 * ρ s = (32 * C * A ^ 2 + B ^ 2 / 2) * (L * w s ^ 2) := by
            rw [hρ, hκ]
            have := hB.ne'
            field_simp
            ring
          rw [k]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
            (mul_nonneg L0.le (sq_nonneg _))
        have a3 : B ^ 2 / 2 * ρ s ≤ (B ^ 2 - 2 * e s) * ρ s :=
          mul_le_mul_of_nonneg_right (by linarith [(eL s hs').2.2]) (ρ0 s).le
        rw [hρ']
        dsimp only
        linear_combination a1 + a2 + a3
      have key : ⟪D s - Q, D' s - (ρ' s / ρ s) • Q⟫ ≤ B ^ 2 * ‖D s - Q‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
        refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul _) ?_
        set c1 := Real.exp (b * (s - τσ)) with hc1
        set c2 := Real.exp (B ^ 2 * (s - τσ)) with hc2
        filter_upwards [Dv s, hQ, fX, Lp.coeFn_sub (D s) Q, Lp.coeFn_sub (D' s) ((ρ' s / ρ s) • Q),
          Lp.coeFn_smul (ρ' s / ρ s) Q, Lp.coeFn_sub (ε.1 • drift ε p (X s)) ((b * c1) • Y₁ + (B ^ 2 * c2) • Y₂),
          Lp.coeFn_add ((b * c1) • Y₁) ((B ^ 2 * c2) • Y₂), Lp.coeFn_smul (b * c1) Y₁, Lp.coeFn_smul (B ^ 2 * c2) Y₂,
          Lp.coeFn_smul ε.1 (drift ε p (X s)), firstL.coeFn_compLp (X τσ), lastL.coeFn_compLp (X τσ)]
          with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        have d' : D' s ω = ε.1 • drift ε p (X s) ω - ((b * c1) • firstL (X τσ ω) + (B ^ 2 * c2) • lastL (X τσ ω)) := by
          change (ε.1 • drift ε p (X s) - ((b * c1) • Y₁ + (B ^ 2 * c2) • Y₂) : Lp _ 2 P) ω = _
          rw [h7, Pi.sub_apply, h8, Pi.add_apply, h9, h10, h11, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hY₁,
            hY₂, h12, h13]
        have sD : sigmaL b B (D s ω) = sigmaL b B (X s ω)
            - ((b * c1) • firstL (X τσ ω) + (B ^ 2 * c2) • lastL (X τσ ω)) := by
          rw [h1, map_sub]
          congr 1
          ext (i | i) <;> simp [sigmaL, firstL_apply, lastL_apply, withLast, joinE, firstPart, lastPart] <;> ring
        have d'' : D' s ω = sigmaL b B (D s ω) + (ε.1 • drift ε p (X s) ω - sigmaL b B (X s ω)) := by
          rw [d', sD]
          abel
        change ⟪(D s - Q) ω, (D' s - (ρ' s / ρ s) • Q) ω⟫ ≤ B ^ 2 * ⟪(D s - Q) ω, (D s - Q) ω⟫
        have q1 : (D s - Q) ω = D s ω - radProj (ρ s) (D s ω) := by rw [h4, Pi.sub_apply, h2]
        have q2 : (D' s - (ρ' s / ρ s) • Q) ω = D' s ω - (ρ' s / ρ s) • radProj (ρ s) (D s ω) := by
          rw [h5, Pi.sub_apply, h6, Pi.smul_apply, h2]
        rw [q1, q2, d'', real_inner_self_eq_norm_sq]
        have a := inner_excess_sigmaL_le (b := b) (B := B) hbB hB1 (ρ0 s) (D s ω)
        have c := inner_sub_radProj (ρ0 s).le (D s ω)
        have self := inner_sigmaL_self_le (b := b) (B := B) hbB hB1 (D s ω - radProj (ρ s) (D s ω))
        set d := D s ω
        set q := radProj (ρ s) d
        have split : sigmaL b B d = sigmaL b B (d - q) + sigmaL b B q := by
          rw [← map_add, sub_add_cancel]
        set E := ε.1 • drift ε p (X s) ω - sigmaL b B (X s ω) with hE
        have eE : ⟪d - q, E⟫ ≤ ‖d - q‖ * (8 * C * R s ^ 2) := by
          refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (norm_nonneg _))
          have : 0 ≤ C * R s ^ 2 := mul_nonneg C0 (sq_nonneg _)
          linarith
        have r : (ρ' s / ρ s) * (ρ s * ‖d - q‖) = ρ' s * ‖d - q‖ := by
          have := (ρ0 s).ne'
          field_simp
        rw [inner_sub_right, inner_add_right, real_inner_smul_right, c, r, split, inner_add_right]
        have s4 := mul_le_mul_of_nonneg_right sp (norm_nonneg (d - q))
        linear_combination self + a + eE + s4
      linear_combination 2 * key
  filter_upwards [XR τ hτ, DR τ hτ, Dv τ] with ω h1 h2 h3
  have cm : 2 * A ≤ max (2 * A) κ := le_max_left _ _
  constructor
  · refine h1.trans ((Rz τ hτ).trans ?_)
    have h := mul_le_mul_of_nonneg_right cm (mul_nonneg (Real.sqrt_nonneg L) (wpos τ).le)
    refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
    rw [hz]
    ring
  · have id : withLast (Real.exp (b * (τ - τσ)) • firstPart (X τσ ω)) (Real.exp (B ^ 2 * (τ - τσ)) * lastPart (X τσ ω))
        = Real.exp (b * (τ - τσ)) • firstL (X τσ ω) + Real.exp (B ^ 2 * (τ - τσ)) • lastL (X τσ ω) := by
      ext (i | i) <;> simp [firstL_apply, lastL_apply, withLast, joinE, firstPart, lastPart]
    rw [id, ← h3]
    refine h2.trans ?_
    have h := mul_le_mul_of_nonneg_right (le_max_right (2 * A) κ) (mul_nonneg L0.le (sq_nonneg (w τ)))
    refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
    rw [hρ]
    ring

end SGF.StartText

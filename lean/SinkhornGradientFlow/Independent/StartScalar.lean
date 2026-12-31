module

public import SinkhornGradientFlow.Independent.StartCorr
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Proof of Lemma C.10: the scalar trajectory (lines 16969 to 17003) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- **the existence of the trajectory**: the inverse of the time map -/
lemma exists_scalar {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    ∃ w : ℝ → ℝ, w 0 = B / 2 ∧ (∀ τ, HasDerivAt w (scF B t (w τ)) τ) ∧ (∀ τ, w τ ∈ Ioo 0 B) ∧
      StrictMono w ∧ Tendsto w atBot (𝓝 0) ∧ Tendsto w atTop (𝓝 B) := by
  have half : B / 2 ∈ Ioo 0 B := ⟨half_pos hB, half_lt_self hB⟩
  obtain ⟨L, hL⟩ := (contDiff_scF B t).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 B) isCompact_Icc
  have sub : Ioo 0 B ⊆ Icc 0 B := Ioo_subset_Icc_self
  have lip : ∀ x ∈ Icc 0 B, ∀ y ∈ Icc 0 B, |scF B t x - scF B t y| ≤ L * |x - y| := fun x hx y hy => by
    have := hL.dist_le_mul x hx y hy
    rwa [Real.dist_eq, Real.dist_eq] at this
  have L0 : (0 : ℝ) < L := by
    have p := scF_pos hB ht half
    have q := lip _ (sub half) 0 (left_mem_Icc.2 hB.le)
    rw [scF_zero, sub_zero, sub_zero, abs_of_pos p, abs_of_pos half.1] at q
    exact pos_of_mul_pos_left (p.trans_le q) half.1.le
  set G : ℝ → ℝ := fun x => (scF B t x)⁻¹ with hG
  have cG : ContinuousOn G (Ioo 0 B) := (contDiff_scF B t).continuous.continuousOn.inv₀ fun x hx =>
    (scF_pos hB ht hx).ne'
  have iG : ∀ a ∈ Ioo 0 B, ∀ b ∈ Ioo 0 B, IntervalIntegrable G volume a b := fun a ha b hb =>
    (cG.mono (ordConnected_Ioo.uIcc_subset ha hb)).intervalIntegrable
  set Φ : ℝ → ℝ := fun x => ∫ s in (B / 2)..x, G s with hΦ
  have dΦ : ∀ x ∈ Ioo 0 B, HasDerivAt Φ (G x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (iG _ half _ hx)
      (cG.stronglyMeasurableAtFilter isOpen_Ioo x hx) (cG.continuousAt (Ioo_mem_nhds hx.1 hx.2))
  have mono : StrictMonoOn Φ (Ioo 0 B) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 B) (fun x hx => (dΦ x hx).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(dΦ x hx).deriv]
    exact inv_pos.2 (scF_pos hB ht hx)
  have Φ0 : Φ (B / 2) = 0 := intervalIntegral.integral_same
  -- the two ends
  have up : ∀ M : ℝ, ∃ x ∈ Ioo 0 B, M ≤ Φ x := by
    intro M
    set x : ℝ := B - B / 2 * Real.exp (-(L * |M|)) with hx
    have e1 : Real.exp (-(L * |M|)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg L0.le (abs_nonneg _)))
    have e0 := Real.exp_pos (-(L * |M|))
    have h2 := mul_le_mul_of_nonneg_left e1 (half_pos hB).le
    have h3 := mul_pos (half_pos hB) e0
    have xm : x ∈ Ioo 0 B := ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
    have hx2 : B / 2 ≤ x := by rw [hx]; linarith
    refine ⟨x, xm, (le_abs_self M).trans ?_⟩
    have le : ∫ s in (B / 2)..x, (L : ℝ)⁻¹ * (B - s)⁻¹ ≤ Φ x := by
      refine intervalIntegral.integral_mono_on hx2 ?_ (iG _ half _ xm) fun s hs => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun s hs => ?_)
        rw [uIcc_of_le hx2] at hs
        exact (sub_pos.2 (hs.2.trans_lt xm.2)).ne'
      · have sm : s ∈ Ioo 0 B := ⟨half.1.trans_le hs.1, hs.2.trans_lt xm.2⟩
        have q := lip _ (sub sm) B (right_mem_Icc.2 hB.le)
        rw [scF_top, sub_zero, abs_of_pos (scF_pos hB ht sm), abs_sub_comm, abs_of_pos (sub_pos.2 sm.2)] at q
        rw [← mul_inv]
        exact inv_anti₀ (scF_pos hB ht sm) q
    have v : ∫ s in (B / 2)..x, (L : ℝ)⁻¹ * (B - s)⁻¹ = |M| := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun s => s⁻¹) B,
        integral_inv_of_pos (sub_pos.2 xm.2) (by linarith)]
      have q : (B - B / 2) / (B - x) = Real.exp (L * |M|) := by
        rw [hx, Real.exp_neg]
        field_simp
        ring
      rw [q, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ L0.ne', one_mul]
    exact v ▸ le
  have down : ∀ M : ℝ, ∃ x ∈ Ioo 0 B, Φ x ≤ M := by
    intro M
    set x : ℝ := B / 2 * Real.exp (-(L * |M|)) with hx
    have e1 : Real.exp (-(L * |M|)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg L0.le (abs_nonneg _)))
    have x0 : 0 < x := mul_pos (half_pos hB) (Real.exp_pos _)
    have hx2 : x ≤ B / 2 := mul_le_of_le_one_right (half_pos hB).le e1
    have xm : x ∈ Ioo 0 B := ⟨x0, hx2.trans_lt half.2⟩
    refine ⟨x, xm, le_trans ?_ (neg_abs_le M)⟩
    have le : ∫ s in x..(B / 2), (L : ℝ)⁻¹ * s⁻¹ ≤ ∫ s in x..(B / 2), G s := by
      refine intervalIntegral.integral_mono_on hx2 ?_ (iG _ xm _ half) fun s hs => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (continuousOn_id.inv₀ fun s hs => ?_)
        rw [uIcc_of_le hx2] at hs
        exact (x0.trans_le hs.1).ne'
      · have sm : s ∈ Ioo 0 B := ⟨x0.trans_le hs.1, hs.2.trans_lt half.2⟩
        have q := lip _ (sub sm) 0 (left_mem_Icc.2 hB.le)
        rw [scF_zero, sub_zero, sub_zero, abs_of_pos (scF_pos hB ht sm), abs_of_pos sm.1] at q
        rw [← mul_inv]
        exact inv_anti₀ (scF_pos hB ht sm) q
    have v : ∫ s in x..(B / 2), (L : ℝ)⁻¹ * s⁻¹ = |M| := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos x0 (half_pos hB)]
      have q : B / 2 / x = Real.exp (L * |M|) := by
        rw [hx, Real.exp_neg]
        field_simp
      rw [q, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ L0.ne', one_mul]
    change (∫ s in (B / 2)..x, G s) ≤ -|M|
    rw [intervalIntegral.integral_symm]
    exact neg_le_neg (v ▸ le)
  have surj : ∀ τ, ∃ x ∈ Ioo 0 B, Φ x = τ := by
    intro τ
    obtain ⟨a, ha, h1⟩ := down τ
    obtain ⟨b, hb, h2⟩ := up τ
    have c : ContinuousOn Φ (uIcc a b) := fun x hx =>
      (dΦ x (ordConnected_Ioo.uIcc_subset ha hb hx)).continuousAt.continuousWithinAt
    obtain ⟨x, hx, e⟩ := intermediate_value_uIcc c (show τ ∈ uIcc (Φ a) (Φ b) from
      Icc_subset_uIcc ⟨h1, h2⟩)
    exact ⟨x, ordConnected_Ioo.uIcc_subset ha hb hx, e⟩
  set Ψ : Ioo (0 : ℝ) B → ℝ := fun x => Φ x.1 with hΨ
  have sΨ : StrictMono Ψ := fun a b h => mono a.2 b.2 h
  have oΨ : Function.Surjective Ψ := fun τ => by
    obtain ⟨x, hx, e⟩ := surj τ
    exact ⟨⟨x, hx⟩, e⟩
  set e := sΨ.orderIsoOfSurjective Ψ oΨ with he
  set w : ℝ → ℝ := fun τ => (e.symm τ).1 with hw
  have inv : ∀ τ, Φ (w τ) = τ := fun τ => e.apply_symm_apply τ
  have mem : ∀ τ, w τ ∈ Ioo 0 B := fun τ => (e.symm τ).2
  have sm : StrictMono w := fun a b h => e.symm.strictMono h
  have cw : Continuous w := continuous_subtypeVal.comp e.symm.continuous
  have at_ : ∀ x ∈ Ioo 0 B, w (Φ x) = x := fun x hx => by
    change (e.symm (e ⟨x, hx⟩)).1 = x
    rw [e.symm_apply_apply]
  refine ⟨w, ?_, fun τ => ?_, mem, sm, ?_, ?_⟩
  · rw [← Φ0]
    exact at_ _ half
  · have d := (dΦ (w τ) (mem τ)).of_local_left_inverse cw.continuousAt
      (inv_ne_zero (scF_pos hB ht (mem τ)).ne') (.of_forall inv)
    rwa [hG, inv_inv] at d
  · refine tendsto_order.2 ⟨fun a ha => .of_forall fun τ => ha.trans (mem τ).1, fun a ha => ?_⟩
    have m : min a (B / 2) / 2 ∈ Ioo 0 B := by
      have p : 0 < min a (B / 2) := lt_min ha (half_pos hB)
      have q := min_le_right a (B / 2)
      exact ⟨half_pos p, by linarith⟩
    filter_upwards [eventually_le_atBot (Φ (min a (B / 2) / 2))] with τ hτ
    have p : 0 < min a (B / 2) := lt_min ha (half_pos hB)
    refine (sm.monotone hτ).trans_lt ?_
    rw [at_ _ m]
    exact (half_lt_self p).trans_le (min_le_left _ _)
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => .of_forall fun τ => (mem τ).2.trans ha⟩
    have p : max a (B / 2) < B := max_lt ha half.2
    have q := le_max_right a (B / 2)
    have m : (max a (B / 2) + B) / 2 ∈ Ioo 0 B := ⟨by linarith [half.1], by linarith⟩
    filter_upwards [eventually_ge_atTop (Φ ((max a (B / 2) + B) / 2))] with τ hτ
    refine lt_of_lt_of_le ?_ (sm.monotone hτ)
    rw [at_ _ m]
    exact (le_max_left a (B / 2)).trans_lt (by linarith)

/-- two solutions of the scalar equation with the same value at zero agree -/
lemma scalar_unique {B t : ℝ} {w w' : ℝ → ℝ} (h : ∀ τ, HasDerivAt w (scF B t (w τ)) τ)
    (h' : ∀ τ, HasDerivAt w' (scF B t (w' τ)) τ) (e : w' 0 = w 0) : w' = w := by
  funext τ
  set T : ℝ := |τ| + 1 with hT
  have T0 : 0 < T := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  have cw' : Continuous w' := continuous_iff_continuousAt.2 fun x => (h' x).continuousAt
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn (f := fun x => (w x, w' x))
    (cw.prodMk cw').continuousOn
  obtain ⟨L, hL⟩ := (contDiff_scF B t).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (-R) R) isCompact_Icc
  have mem : ∀ x ∈ Ioo (-T) T, w x ∈ Icc (-R) R ∧ w' x ∈ Icc (-R) R := fun x hx => by
    have q := hR x (Ioo_subset_Icc_self hx)
    exact ⟨abs_le.1 ((le_max_left _ _).trans q), abs_le.1 ((le_max_right _ _).trans q)⟩
  have m0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.2 T0, T0⟩
  have u := ODE_solution_unique_of_mem_Icc (v := fun _ => scF B t) (s := fun _ => Icc (-R) R) (K := L)
    (fun _ _ => hL) m0 cw'.continuousOn (fun x _ => h' x) (fun x hx => (mem x hx).2) cw.continuousOn
    (fun x _ => h x) (fun x hx => (mem x hx).1) e
  refine u ⟨?_, ?_⟩
  · have := neg_abs_le τ
    linarith
  · have := le_abs_self τ
    linarith

/-- the asymptotics at `-∞` -/
lemma scalar_asymptotic {B t : ℝ} (hB : 0 < B) (ht : 0 < t) {w : ℝ → ℝ} (start : w 0 = B / 2)
    (d : ∀ τ, HasDerivAt w (scF B t (w τ)) τ) (mem : ∀ τ, w τ ∈ Ioo 0 B) (mono : StrictMono w) :
    ∃ c > 0, ∃ C, ∀ τ ≤ 0, |w τ - c * Real.exp (B ^ 2 * τ)| ≤ C * Real.exp (3 * B ^ 2 * τ) := by
  have B2 : 0 < B ^ 2 := pow_pos hB 2
  have le0 : ∀ τ ≤ 0, w τ ≤ B / 2 := fun τ hτ => start ▸ mono.monotone hτ
  have dlog : ∀ τ, HasDerivAt (fun s => Real.log (w s)) (scF B t (w τ) / w τ) τ := fun τ => (d τ).log (mem τ).1.ne'
  -- a first decay rate
  set κ : ℝ := B ^ 2 / (2 * (1 + t * B ^ 2)) with hκ
  have κ0 : 0 < κ := div_pos B2 (mul_pos two_pos (by positivity))
  have low : ∀ τ ≤ 0, κ ≤ scF B t (w τ) / w τ := by
    intro τ hτ
    have m := mem τ
    have h2 := le0 τ hτ
    set x := w τ with hx
    rw [le_div_iff₀ m.1]
    have c := corr_lt hB ht m
    have c1 : corrF (t * x * B) / (1 : ℝ) = corrF (t * x * B) := div_one _
    have g := corrF_ge (x := t * x * B) (mul_nonneg (mul_nonneg ht.le m.1.le) hB.le)
    have s1 : B / 2 * corrF (t * x * B) ≤ B * corrF (t * x * B) - x * corrF (t * x ^ 2) := by
      have a := mul_le_mul_of_nonneg_left c.2.le m.1.le
      have b := mul_le_mul_of_nonneg_right h2 (c.1.trans c.2).le
      linarith only [a, b]
    have s2 : t * κ * x ≤ B / 2 * (t * x * B / (1 + t * x * B)) := by
      have p : 0 < 1 + t * x * B := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg ht.le m.1.le) hB.le)
      have q : 1 + t * x * B ≤ 1 + t * B ^ 2 := by
        have := mul_le_mul_of_nonneg_left m.2.le (mul_nonneg ht.le hB.le)
        nlinarith only [this]
      have e1 : B / 2 * (t * x * B / (1 + t * x * B)) = (t * x * B ^ 2 / 2) / (1 + t * x * B) := by ring
      have e2 : t * κ * x = (t * x * B ^ 2 / 2) / (1 + t * B ^ 2) := by
        rw [hκ]
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_left (by have := m.1; positivity) p q
    have s3 := mul_le_mul_of_nonneg_left g (half_pos hB).le
    have tot := mul_le_mul_of_nonneg_left (s2.trans (s3.trans s1)) (inv_nonneg.2 ht.le)
    unfold scF
    rwa [show t⁻¹ * (t * κ * x) = κ * x by rw [mul_assoc, inv_mul_cancel_left₀ ht.ne']] at tot
  have first : ∀ τ ≤ 0, w τ ≤ B / 2 * Real.exp (κ * τ) := by
    intro τ hτ
    have m : MonotoneOn (fun s => Real.log (w s) - κ * s) (Iic 0) := by
      have dd : ∀ s, HasDerivAt (fun s => Real.log (w s) - κ * s) (scF B t (w s) / w s - κ) s := fun s => by
        have := (dlog s).sub ((hasDerivAt_id s).const_mul κ)
        rwa [mul_one] at this
      refine monotoneOn_of_deriv_nonneg (convex_Iic 0) (fun s _ => (dd s).continuousAt.continuousWithinAt)
        (fun s _ => (dd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [interior_Iic] at hs
      rw [(dd s).deriv]
      exact sub_nonneg.2 (low s (mem_Iio.1 hs).le)
    have q := m hτ self_mem_Iic hτ
    simp only [mul_zero, sub_zero, start] at q
    have e : Real.log (w τ) ≤ Real.log (B / 2 * Real.exp (κ * τ)) := by
      rw [Real.log_mul (half_pos hB).ne' (Real.exp_ne_zero _), Real.log_exp]
      linarith
    exact (Real.log_le_log_iff (mem τ).1 (mul_pos (half_pos hB) (Real.exp_pos _))).1 e
  -- the correction
  set K : ℝ := B ^ 4 * t ^ 2 + 1 with hK
  have K0 : 0 < K := by positivity
  set g : ℝ → ℝ := fun τ => scF B t (w τ) / w τ - B ^ 2 with hg
  have gb : ∀ τ, |g τ| ≤ K * w τ ^ 2 := by
    intro τ
    have m := mem τ
    set x := w τ with hx
    set y : ℝ := t * x * B with hy
    have y0 : 0 < y := mul_pos (mul_pos ht m.1) hB
    have e : g τ = B ^ 2 * ((corrF y - y) / y) - corrF (t * x ^ 2) / t := by
      change scF B t x / x - B ^ 2 = _
      unfold scF
      rw [← hy, hy]
      have := m.1.ne'
      have := ht.ne'
      have := hB.ne'
      field_simp
      ring
    have a : |(corrF y - y) / y| ≤ y ^ 2 := by
      rw [abs_div, abs_of_pos y0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (corrF_le y0.le)), div_le_iff₀ y0,
        ← pow_succ]
      exact sub_corrF_le y0.le
    have b : |corrF (t * x ^ 2) / t| ≤ x ^ 2 := by
      have z : 0 ≤ t * x ^ 2 := mul_nonneg ht.le (pow_two_nonneg _)
      rw [abs_of_nonneg (div_nonneg (corrF_nonneg z) ht.le), div_le_iff₀ ht, mul_comm (x ^ 2)]
      exact corrF_le z
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos B2]
    refine (add_le_add (mul_le_mul_of_nonneg_left a B2.le) b).trans_eq ?_
    rw [hy, hK]
    ring
  set h : ℝ → ℝ := fun τ => Real.log (w τ) - B ^ 2 * τ with hh
  have dh : ∀ τ, HasDerivAt h (g τ) τ := fun τ => by
    have := (dlog τ).sub ((hasDerivAt_id τ).const_mul (B ^ 2))
    rwa [mul_one] at this
  have cg : Continuous g := by
    have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (d x).continuousAt
    exact (((contDiff_scF B t).continuous.comp cw).div cw fun x => (mem x).1.ne').sub continuous_const
  -- integration of an exponential bound
  have step : ∀ (ρ A : ℝ), 0 < ρ → (∀ s ≤ 0, |g s| ≤ A * Real.exp (ρ * s)) →
      ∀ Lh, Tendsto h atBot (𝓝 Lh) → IntegrableOn g (Iic 0) → ∀ τ ≤ 0, |h τ - Lh| ≤ A * (Real.exp (ρ * τ) / ρ) := by
    intro ρ A ρ0 hA Lh hL ig τ hτ
    have it : IntegrableOn g (Iic τ) := ig.mono_set (Iic_subset_Iic.2 hτ)
    have e := integral_Iic_of_hasDerivAt_of_tendsto' (a := τ) (fun s _ => dh s) it hL
    rw [← e, ← integral_exp_mul_Iic ρ0, ← integral_const_mul]
    refine (norm_integral_le_integral_norm g).trans (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((integrableOn_exp_mul_Iic ρ0 τ).const_mul A) ?_)
    refine (ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun s hs => ?_)
    exact hA s (le_trans hs hτ)
  have g1 : ∀ s ≤ 0, |g s| ≤ K * (B / 2) ^ 2 * Real.exp (2 * κ * s) := by
    intro s hs
    refine (gb s).trans ?_
    have a := pow_le_pow_left₀ (mem s).1.le (first s hs) 2
    refine (mul_le_mul_of_nonneg_left a K0.le).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc]
    push_cast
    ring_nf
  have ig : IntegrableOn g (Iic 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Iic (mul_pos two_pos κ0) 0).const_mul (K * (B / 2) ^ 2))
      cg.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun s hs => g1 s hs)
  obtain ⟨Lh, hL⟩ : ∃ Lh, Tendsto h atBot (𝓝 Lh) :=
    ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (fun s _ => dh s) ig⟩
  -- the sharp rate
  set M1 : ℝ := K * (B / 2) ^ 2 * (1 / (2 * κ)) with hM1
  set C1 : ℝ := Real.exp (Lh + M1) with hC1
  have second : ∀ τ ≤ 0, w τ ≤ C1 * Real.exp (B ^ 2 * τ) := by
    intro τ hτ
    have a := step (2 * κ) _ (mul_pos two_pos κ0) g1 Lh hL ig τ hτ
    have b : K * (B / 2) ^ 2 * (Real.exp (2 * κ * τ) / (2 * κ)) ≤ M1 := by
      rw [hM1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ (mul_pos two_pos κ0).le
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos κ0).le hτ)
    have c := (le_abs_self _).trans (a.trans b)
    have e : w τ = Real.exp (h τ + B ^ 2 * τ) := by
      rw [hh]
      simp only [sub_add_cancel]
      rw [Real.exp_log (mem τ).1]
    rw [e, hC1, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have g2 : ∀ s ≤ 0, |g s| ≤ K * C1 ^ 2 * Real.exp (2 * B ^ 2 * s) := by
    intro s hs
    refine (gb s).trans ?_
    have a := pow_le_pow_left₀ (mem s).1.le (second s hs) 2
    refine (mul_le_mul_of_nonneg_left a K0.le).trans_eq ?_
    have q : Real.exp (B ^ 2 * s) ^ 2 = Real.exp (2 * B ^ 2 * s) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, q]
    exact (mul_assoc _ _ _).symm
  set M2 : ℝ := K * C1 ^ 2 * (1 / (2 * B ^ 2)) with hM2
  refine ⟨Real.exp Lh, Real.exp_pos _, Real.exp Lh * Real.exp M2 * M2, fun τ hτ => ?_⟩
  have a := step (2 * B ^ 2) _ (mul_pos two_pos B2) g2 Lh hL ig τ hτ
  have b : |h τ - Lh| ≤ M2 * Real.exp (2 * B ^ 2 * τ) := a.trans_eq (by rw [hM2]; ring)
  have M20 : 0 ≤ M2 := by positivity
  have c : |h τ - Lh| ≤ M2 := b.trans (mul_le_of_le_one_right M20
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos B2).le hτ)))
  have e : w τ = Real.exp Lh * Real.exp (B ^ 2 * τ) * Real.exp (h τ - Lh) := by
    rw [← Real.exp_add, ← Real.exp_add]
    have q : Lh + B ^ 2 * τ + (h τ - Lh) = Real.log (w τ) := by
      rw [hh]
      ring
    rw [q, Real.exp_log (mem τ).1]
  have ex : ∀ z : ℝ, |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
    intro z
    have e1 : 1 ≤ Real.exp |z| := Real.one_le_exp (abs_nonneg _)
    rw [abs_le]
    constructor
    · have q := Real.add_one_le_exp z
      have r := neg_abs_le z
      have s := mul_le_mul_of_nonneg_left e1 (abs_nonneg z)
      linarith
    · have q := Real.add_one_le_exp (-z)
      have r := mul_le_mul_of_nonneg_left q (Real.exp_pos z).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at r
      have s : z * Real.exp z ≤ |z| * Real.exp |z| := by
        rcases le_total 0 z with z0 | z0
        · rw [abs_of_nonneg z0]
        · exact (mul_nonpos_of_nonpos_of_nonneg z0 (Real.exp_pos _).le).trans
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      nlinarith only [r, s]
  have f : |Real.exp (h τ - Lh) - 1| ≤ Real.exp M2 * M2 * Real.exp (2 * B ^ 2 * τ) := by
    refine (ex _).trans ?_
    refine (mul_le_mul b (Real.exp_le_exp.2 c) (Real.exp_pos _).le (mul_nonneg M20 (Real.exp_pos _).le)).trans_eq ?_
    ring
  have g0 : w τ - Real.exp Lh * Real.exp (B ^ 2 * τ)
      = Real.exp Lh * Real.exp (B ^ 2 * τ) * (Real.exp (h τ - Lh) - 1) := by
    rw [mul_sub_one, ← e]
  rw [g0, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
  refine (mul_le_mul_of_nonneg_left f (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans_eq ?_
  have three : Real.exp (3 * B ^ 2 * τ) = Real.exp (B ^ 2 * τ) * Real.exp (2 * B ^ 2 * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [three]
  ring

/-- **l. 16969–17003**: `f`, the scalar trajectory `w` with `w(0) = B/2`, its limits, and `w(τ) = c_* e^{B²τ}(1 + O(e^{2B²τ}))`
at `-∞` -/
theorem scalar_trajectory {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    (∀ x, corrF x ∈ Ioo (-1 : ℝ) 1 ∧ corrF x / (1 - corrF x ^ 2) = x ∧
      ∀ y ∈ Ioo (-1 : ℝ) 1, y / (1 - y ^ 2) = x → y = corrF x) ∧
    (∀ w ∈ Ioo 0 B, 0 < corrF (t * w ^ 2) ∧ corrF (t * w ^ 2) < corrF (t * w * B) ∧
      0 < B * corrF (t * w * B) - w * corrF (t * w ^ 2)) ∧
    ∃ w : ℝ → ℝ, w 0 = B / 2 ∧
      (∀ τ, HasDerivAt w (t⁻¹ * (B * corrF (t * w τ * B) - w τ * corrF (t * w τ ^ 2))) τ) ∧
      (∀ w' : ℝ → ℝ, w' 0 = B / 2 →
        (∀ τ, HasDerivAt w' (t⁻¹ * (B * corrF (t * w' τ * B) - w' τ * corrF (t * w' τ ^ 2))) τ) →
        w' = w) ∧
      (∀ τ, w τ ∈ Ioo 0 B) ∧ StrictMono w ∧ Tendsto w atBot (𝓝 0) ∧ Tendsto w atTop (𝓝 B) ∧
      ∃ c > 0, ∃ C, ∀ τ ≤ 0, |w τ - c * Real.exp (B ^ 2 * τ)| ≤ C * Real.exp (3 * B ^ 2 * τ) := by
  refine ⟨fun x => ⟨corrF_mem x, corrF_eq x, fun y hy e => ?_⟩, fun w hw => ?_, ?_⟩
  · have a := corrF_eq x
    rcases lt_trichotomy y (corrF x) with h | h | h
    · have b : corrF y / (1 - corrF y ^ 2) = y := corrF_eq y
      have q : y / (1 - y ^ 2) < corrF x / (1 - corrF x ^ 2) := by
        refine lt_of_le_of_ne (ratio_mono hy (corrF_mem x) h.le) fun c => h.ne ?_
        have pa : 0 < 1 - y ^ 2 := by nlinarith only [hy.1, hy.2]
        have pb : 0 < 1 - corrF x ^ 2 := by nlinarith only [(corrF_mem x).1, (corrF_mem x).2]
        rw [div_eq_div_iff pa.ne' pb.ne'] at c
        have ab : 0 < 1 + y * corrF x := by
          nlinarith only [mul_pos (sub_pos.2 hy.2) (sub_pos.2 (corrF_mem x).2),
            mul_pos (neg_lt_iff_pos_add'.1 hy.1) (neg_lt_iff_pos_add'.1 (corrF_mem x).1)]
        have z : (corrF x - y) * (1 + y * corrF x) = 0 := by linear_combination -c
        exact (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ab.ne')).symm
      rw [e, a] at q
      exact absurd q (lt_irrefl _)
    · exact h
    · have q : corrF x / (1 - corrF x ^ 2) < y / (1 - y ^ 2) := by
        refine lt_of_le_of_ne (ratio_mono (corrF_mem x) hy h.le) fun c => h.ne ?_
        have pa : 0 < 1 - y ^ 2 := by nlinarith only [hy.1, hy.2]
        have pb : 0 < 1 - corrF x ^ 2 := by nlinarith only [(corrF_mem x).1, (corrF_mem x).2]
        rw [div_eq_div_iff pb.ne' pa.ne'] at c
        have ab : 0 < 1 + y * corrF x := by
          nlinarith only [mul_pos (sub_pos.2 hy.2) (sub_pos.2 (corrF_mem x).2),
            mul_pos (neg_lt_iff_pos_add'.1 hy.1) (neg_lt_iff_pos_add'.1 (corrF_mem x).1)]
        have z : (y - corrF x) * (1 + y * corrF x) = 0 := by linear_combination -c
        exact (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ab.ne')).symm
      rw [e, a] at q
      exact absurd q (lt_irrefl _)
  · obtain ⟨a, b⟩ := corr_lt hB ht hw
    exact ⟨a, b, sub_pos.2 ((mul_lt_mul_of_pos_left b hw.1).trans (mul_lt_mul_of_pos_right hw.2 (a.trans b)))⟩
  · obtain ⟨w, w0, d, mem, mono, bot, top⟩ := exists_scalar hB ht
    exact ⟨w, w0, d, fun w' h0 h' => scalar_unique d h' (h0.trans w0.symm), mem, mono, bot, top,
      scalar_asymptotic hB ht w0 d mem mono⟩

end SGF.StartText

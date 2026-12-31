module
public import SinkhornGradientFlow.Flow.CutoffFlow

/-! # The characteristic map of a field of linear growth

Support for (jac), manuscript lines 3079–3110: the differential equation of a field which is continuously
differentiable in space and has linear growth, locally uniformly in time, has a unique solution through every point,
forward and backward in time. The characteristic map is continuously differentiable, solves the variational equation,
and its Jacobian is the exponential of the integrated divergence. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {v : ℝ → V → V} {T : ℝ}

/-- cut-off in space and clamp in time on `[-n, n]`, keeping the growth of the field -/
theorem exists_cutoff_field_le (hv : Continuous (Function.uncurry v)) (hd : ∀ t, Differentiable ℝ (v t))
    (hdc : Continuous fun z : ℝ × V => fderiv ℝ (v z.1) z.2) (n : ℕ) :
    ∃ (w : ℝ → V → V) (K : ℝ≥0), (∀ x, Continuous fun t => w t x) ∧ (∀ t, LipschitzWith K (w t)) ∧
      (∀ t, Differentiable ℝ (w t)) ∧ (Continuous fun z : ℝ × V => fderiv ℝ (w z.1) z.2) ∧
      ∀ t ∈ Icc (-n : ℝ) n, ∀ x, ‖w t x‖ ≤ ‖v t x‖ ∧ (‖x‖ ≤ n → w t =ᶠ[𝓝 x] v t) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let χ : ContDiffBump (0 : V) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  let c : ℝ → ℝ := fun t => max (-n) (min t n)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (t : ℝ) : c t ∈ Icc (-n : ℝ) n := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hct {t : ℝ} (ht : t ∈ Icc (-n : ℝ) n) : c t = t := by simp only [c]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hχd : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  let w : ℝ → V → V := fun t x => χ x • v (c t) x
  have hw : Continuous (Function.uncurry w) :=
    (χ.continuous.comp continuous_snd).smul (hv.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  have hwd (t : ℝ) : Differentiable ℝ (w t) := hχd.smul (hd (c t))
  have hfd (t : ℝ) (x : V) : fderiv ℝ (w t) x =
      χ x • fderiv ℝ (v (c t)) x + (fderiv ℝ χ x).smulRight (v (c t) x) := fderiv_fun_smul (hχd x) (hd (c t) x)
  have hwdc : Continuous fun z : ℝ × V => fderiv ℝ (w z.1) z.2 := by
    simp only [hfd]
    refine ((χ.continuous.comp continuous_snd).smul (hdc.comp ((hc.comp continuous_fst).prodMk continuous_snd))).add ?_
    have h1 : Continuous fun z : ℝ × V => fderiv ℝ χ z.2 := (hχ.continuous_fderiv one_ne_zero).comp continuous_snd
    have h2 : Continuous fun z : ℝ × V => v (c z.1) z.2 := hv.comp ((hc.comp continuous_fst).prodMk continuous_snd)
    exact ((StrongDual.smulRightL ℝ V V).continuous.comp h1).clm_apply h2
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-n : ℝ)) (b := n)).prod
    (isCompact_closedBall (0 : V) (n + 2))).exists_bound_of_continuousOn hwdc.continuousOn
  have hw_clamp (t : ℝ) : w (c t) = w t := by
    funext x; simp only [w]; rw [hct (hcm t)]
  refine ⟨w, C.toNNReal, fun x => hw.comp (continuous_id.prodMk continuous_const), fun t => ?_, hwd, hwdc,
    fun t ht x => ⟨?_, fun hx => ?_⟩⟩
  · refine lipschitzWith_of_nnNorm_fderiv_le (hwd t) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    by_cases hx : x ∈ Metric.closedBall (0 : V) (n + 2)
    · rw [← hw_clamp t]
      exact (hC (c t, x) ⟨hcm t, hx⟩).trans (Real.le_coe_toNNReal C)
    · have h0 : χ =ᶠ[𝓝 x] fun _ => 0 := by
        have h1 : x ∉ tsupport χ := by rw [χ.tsupport_eq]; exact hx
        exact notMem_tsupport_iff_eventuallyEq.1 h1
      have h2 : w t =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h0] with y hy; simp only [w]; rw [hy, zero_smul]
      rw [h2.fderiv_eq]
      simp
  · simp only [w]
    rw [hct ht, norm_smul, Real.norm_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  · have hx' : x ∈ Metric.ball (0 : V) (n + 1) := by
      rw [mem_ball_zero_iff]; linarith
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    simp only [w]
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul, hct ht]

/-- a solution of a differential equation with linear growth grows at most exponentially, in both time directions -/
theorem one_add_norm_sq_le_of_hasDerivAt {y y' : ℝ → V} {C : ℝ} (hC : 0 ≤ C)
    (hy : ∀ t ∈ Icc (-T) T, HasDerivAt y (y' t) t) (hb : ∀ t ∈ Icc (-T) T, ‖y' t‖ ≤ C * (1 + ‖y t‖)) {s t : ℝ}
    (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) : 1 + ‖y t‖ ^ 2 ≤ (1 + ‖y s‖ ^ 2) * Real.exp (8 * C * T) := by
  have hpos (r : ℝ) : 0 < 1 + ‖y r‖ ^ 2 := by positivity
  have hder : ∀ r ∈ Icc (-T) T, HasDerivWithinAt (fun r => Real.log (1 + ‖y r‖ ^ 2))
      (2 * ⟪y r, y' r⟫ / (1 + ‖y r‖ ^ 2)) (Icc (-T) T) r := fun r hr =>
    ((((hy r hr).norm_sq).const_add 1).log (hpos r).ne').hasDerivWithinAt
  have hbd : ∀ r ∈ Icc (-T) T, ‖2 * ⟪y r, y' r⟫ / (1 + ‖y r‖ ^ 2)‖ ≤ 4 * C := fun r hr => by
    rw [norm_div, Real.norm_of_nonneg (hpos r).le, div_le_iff₀ (hpos r), Real.norm_eq_abs, abs_mul, abs_two]
    have h1 := (abs_real_inner_le_norm (y r) (y' r)).trans (mul_le_mul_of_nonneg_left (hb r hr) (norm_nonneg _))
    have h2 : ‖y r‖ * (C * (1 + ‖y r‖)) ≤ 2 * C * (1 + ‖y r‖ ^ 2) := by
      have : ‖y r‖ * (1 + ‖y r‖) ≤ 2 * (1 + ‖y r‖ ^ 2) := by nlinarith [sq_nonneg (‖y r‖ - 1)]
      nlinarith
    linarith
  have h := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd hs ht
  have h3 : |t - s| ≤ 2 * T := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  have h4 : Real.log (1 + ‖y t‖ ^ 2) - Real.log (1 + ‖y s‖ ^ 2) ≤ 8 * C * T :=
    (le_abs_self _).trans (h.trans (by rw [Real.norm_eq_abs]; nlinarith))
  rw [← Real.log_le_log_iff (hpos t) (by positivity), Real.log_mul (hpos s).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-- **the characteristic map**: `Φ s t x` is the position at time `t` of the characteristic with position `x` at time
`s` -/
theorem exists_characteristicMap (hv : Continuous (Function.uncurry v)) (hd : ∀ t, Differentiable ℝ (v t))
    (hdc : Continuous fun z : ℝ × V => fderiv ℝ (v z.1) z.2)
    (hg : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ x, ‖v t x‖ ≤ C * (1 + ‖x‖)) :
    ∃ Φ : ℝ → ℝ → V → V, (∀ s x, Φ s s x = x) ∧
      (∀ s t x, HasDerivAt (fun τ => Φ s τ x) (v t (Φ s t x)) t) ∧
      (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
      (∀ (I : Set ℝ), I.OrdConnected → ∀ y : ℝ → V, (∀ t ∈ I, HasDerivWithinAt y (v t (y t)) I t) →
        ∀ s ∈ I, ∀ t ∈ I, y t = Φ s t (y s)) ∧
      (ContDiff ℝ 1 fun z : ℝ × V × ℝ => Φ z.1 z.2.2 z.2.1) ∧
      (∀ s t x, HasDerivAt (fun τ => fderiv ℝ (Φ s τ) x) (fderiv ℝ (v t) (Φ s t x) ∘L fderiv ℝ (Φ s t) x) t) ∧
      ∀ s t x, (fderiv ℝ (Φ s t) x).det = Real.exp (∫ τ in s..t, divergence (v τ) (Φ s τ x)) := by
  choose w K hwc hwK hwd hwdc hwv using fun n : ℕ => exists_cutoff_field_le hv hd hdc n
  set S : ℕ → ℝ → V → ℝ → V := fun n => ODE.nonautonomousSolution (w n) (hwc n) (hwK n) with hS
  have hder (n s x t) : HasDerivAt (S n s x) (w n t (S n s x t)) t :=
    ODE.hasDerivAt_nonautonomousSolution (w n) (hwc n) (hwK n) s x t
  have hself (n s x) : S n s x s = x := ODE.nonautonomousSolution_self (w n) (hwc n) (hwK n) s x
  -- stability of the solutions of the cut-off equations
  have key (T R : ℝ) : ∃ N : ℕ, T ≤ N ∧ ∀ n ≥ N, ∀ s ∈ Icc (-T) T, ∀ x, ‖x‖ ≤ R → ∀ t ∈ Icc (-T) T,
      ‖S n s x t‖ ≤ N ∧ S n s x t = S N s x t := by
    obtain ⟨C, hC⟩ := hg T
    obtain ⟨N, hN⟩ := exists_nat_ge (max T ((1 + R ^ 2) * Real.exp (8 * |C| * T) + 1))
    have hNT : T ≤ N := (le_max_left _ _).trans hN
    have hNR : (1 + R ^ 2) * Real.exp (8 * |C| * T) + 1 ≤ N := (le_max_right _ _).trans hN
    have hN0 : 0 ≤ (1 + R ^ 2) * Real.exp (8 * |C| * T) := by positivity
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have hsub {n : ℕ} (hn : N ≤ n) {t : ℝ} (ht : t ∈ Icc (-T) T) : t ∈ Icc (-n : ℝ) n := by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hbd : ∀ n ≥ N, ∀ s ∈ Icc (-T) T, ∀ x, ‖x‖ ≤ R → ∀ t ∈ Icc (-T) T, ‖S n s x t‖ ≤ N := by
      intro n hn s hs x hx t ht
      have h1 := one_add_norm_sq_le_of_hasDerivAt (abs_nonneg C) (fun r _ => hder n s x r) (fun r hr =>
        ((hwv n r (hsub hn hr) _).1.trans (hC r hr _)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) hs ht
      rw [hself] at h1
      have h2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      have h3 := mul_le_mul_of_nonneg_right (add_le_add_right h2 1) (Real.exp_pos (8 * |C| * T)).le
      by_contra h4
      push Not at h4
      nlinarith
    refine ⟨N, hNT, fun n hn s hs x hx t ht => ⟨hbd n hn s hs x hx t ht, ?_⟩⟩
    have h := ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt (w N) (hwc N) (hwK N) ordConnected_Icc hs
      (γ := S n s x) (fun r hr => ?_) ht
    · rwa [hself] at h
    · have h5 := hbd n hn s hs x hx r hr
      rw [((hwv N r (hsub le_rfl hr) _).2 h5).eq_of_nhds,
        ← ((hwv n r (hsub hn hr) _).2 (h5.trans (Nat.cast_le.2 hn))).eq_of_nhds]
      exact (hder n s x r).hasDerivWithinAt
  choose N hNT hN using key
  set Φ : ℝ → ℝ → V → V := fun s t x => S (N (max |s| |t|) ‖x‖) s x t with hΦ
  have hloc (T R : ℝ) {s : ℝ} (hs : s ∈ Icc (-T) T) {t : ℝ} (ht : t ∈ Icc (-T) T) {x : V} (hx : ‖x‖ ≤ R) :
      Φ s t x = S (N T R) s x t := by
    have h1 := hN (max |s| |t|) ‖x‖ (max (N (max |s| |t|) ‖x‖) (N T R)) (le_max_left _ _) s
      (abs_le.1 (le_max_left _ _)) x le_rfl t (abs_le.1 (le_max_right _ _))
    have h2 := hN T R (max (N (max |s| |t|) ‖x‖) (N T R)) (le_max_right _ _) s hs x hx t ht
    exact h1.2.symm.trans h2.2
  -- the cut-off field agrees with the field along the solutions
  have hfield (T R : ℝ) {s : ℝ} (hs : s ∈ Icc (-T) T) {t : ℝ} (ht : t ∈ Icc (-T) T) {x : V} (hx : ‖x‖ ≤ R) :
      w (N T R) t =ᶠ[𝓝 (Φ s t x)] v t := by
    rw [hloc T R hs ht hx]
    exact (hwv _ t ⟨by linarith [ht.1, hNT T R], by linarith [ht.2, hNT T R]⟩ _).2
      (hN T R _ le_rfl s hs x hx t ht).1
  have hmem (s t : ℝ) : s ∈ Ioo (-(max |s| |t| + 1)) (max |s| |t| + 1) ∧ t ∈ Ioo (-(max |s| |t| + 1)) (max |s| |t| + 1) :=
    ⟨abs_lt.1 ((le_max_left _ _).trans_lt (lt_add_one _)), abs_lt.1 ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  have hΦself (s x) : Φ s s x = x := hself _ s x
  have hΦder (s t x) : HasDerivAt (fun τ => Φ s τ x) (v t (Φ s t x)) t := by
    obtain ⟨hs, ht⟩ := hmem s t
    have h1 : (fun τ => Φ s τ x) =ᶠ[𝓝 t] S (N (max |s| |t| + 1) ‖x‖) s x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
      exact hloc _ _ (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hτ) le_rfl
    rw [← (hfield _ _ (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (le_refl ‖x‖)).eq_of_nhds]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    rw [h1.eq_of_nhds]
    exact hder _ s x t
  -- uniqueness
  have huniq (I : Set ℝ) (hI : I.OrdConnected) (y : ℝ → V) (hy : ∀ t ∈ I, HasDerivWithinAt y (v t (y t)) I t)
      (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) : y t = Φ s t (y s) := by
    have hJ : uIcc s t ⊆ I := hI.uIcc_subset hs ht
    obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (fun r hr => ((hy r (hJ hr)).mono hJ).continuousWithinAt)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    set T := max |s| |t| with hT
    set m := max n (N T ‖y s‖) with hm
    have hmN : (N T ‖y s‖ : ℝ) ≤ m := Nat.cast_le.2 (le_max_right _ _)
    have hmn : (n : ℝ) ≤ m := Nat.cast_le.2 (le_max_left _ _)
    have hsT : s ∈ Icc (-T) T := abs_le.1 (le_max_left _ _)
    have htT : t ∈ Icc (-T) T := abs_le.1 (le_max_right _ _)
    have hsub : uIcc s t ⊆ Icc (-(m : ℝ)) m := fun r hr => by
      have := ordConnected_Icc.uIcc_subset hsT htT hr
      exact ⟨by linarith [this.1, hNT T ‖y s‖], by linarith [this.2, hNT T ‖y s‖]⟩
    have h1 := ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt (w m) (hwc m) (hwK m) ordConnected_uIcc
      (left_mem_uIcc (a := s) (b := t)) (γ := y) (fun r hr => by
        rw [((hwv m r (hsub hr) _).2 ((hR r hr).trans (hn.trans hmn))).eq_of_nhds]
        exact (hy r (hJ hr)).mono hJ) right_mem_uIcc
    exact h1.trans (hN T ‖y s‖ m (le_max_right _ _) s hsT (y s) le_rfl t htT).2
  -- the maps near a point
  have hnear (T s t : ℝ) (hs : s ∈ Icc (-T) T) (ht : t ∈ Icc (-T) T) (x : V) :
      Φ s t =ᶠ[𝓝 x] fun y => S (N T (‖x‖ + 1)) s y t := by
    filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds (lt_add_one ‖x‖))] with y hy
    exact hloc T _ hs ht (le_of_lt hy)
  have hxlt (x : V) : ‖x‖ ≤ ‖x‖ + 1 := (lt_add_one _).le
  refine ⟨Φ, hΦself, hΦder, fun r s t x => ?_, huniq, contDiff_iff_contDiffAt.2 fun z => ?_, fun s t x => ?_,
    fun s t x => ?_⟩
  · exact (huniq univ ordConnected_univ (fun t => Φ r t x) (fun t _ => (hΦder r t x).hasDerivWithinAt) s (mem_univ _) t
      (mem_univ _)).symm
  · obtain ⟨s, x, t⟩ := z
    obtain ⟨hs, ht⟩ := hmem s t
    have h1 := (ODE.contDiff_one_nonautonomousSolution (hwc (N (max |s| |t| + 1) (‖x‖ + 1))) (hwK _) (hwd _)
      (hwdc _)).contDiffAt (x := (s, x, t))
    refine h1.congr_of_eventuallyEq ?_
    have h2 : Ioo (-(max |s| |t| + 1)) (max |s| |t| + 1) ×ˢ Metric.ball (0 : V) (‖x‖ + 1) ×ˢ
        Ioo (-(max |s| |t| + 1)) (max |s| |t| + 1) ∈ 𝓝 (s, x, t) :=
      prod_mem_nhds (isOpen_Ioo.mem_nhds hs) (prod_mem_nhds (Metric.isOpen_ball.mem_nhds (by simp)) (isOpen_Ioo.mem_nhds ht))
    filter_upwards [h2] with z hz
    exact hloc _ _ (Ioo_subset_Icc_self hz.1) (Ioo_subset_Icc_self hz.2.2) (mem_ball_zero_iff.1 hz.2.1).le
  · obtain ⟨hs, ht⟩ := hmem s t
    have h1 := ODE.hasDerivAt_fderiv_nonautonomousSolution (hwc (N (max |s| |t| + 1) (‖x‖ + 1))) (hwK _) (hwd _)
      (hwdc _) s x t
    have h2 := (hfield _ _ (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (hxlt x)).fderiv_eq (𝕜 := ℝ)
    rw [hloc _ _ (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (hxlt x)] at h2 ⊢
    rw [h2, ← (hnear _ s t (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) x).fderiv_eq] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact (hnear _ s τ (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hτ) x).fderiv_eq
  · obtain ⟨hs, ht⟩ := hmem s t
    have h1 := ODE.det_fderiv_nonautonomousSolution (hwc (N (max |s| |t| + 1) (‖x‖ + 1))) (hwK _) (hwd _) (hwdc _) s x t
    rw [(hnear _ s t (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) x).fderiv_eq]
    refine h1.trans (congrArg Real.exp (intervalIntegral.integral_congr fun τ hτ => ?_))
    have hτ' := ordConnected_Icc.uIcc_subset (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hτ
    simp only [divergence]
    rw [← (hfield _ _ (Ioo_subset_Icc_self hs) hτ' (hxlt x)).fderiv_eq (𝕜 := ℝ),
      hloc _ _ (Ioo_subset_Icc_self hs) hτ' (hxlt x)]

end SGF

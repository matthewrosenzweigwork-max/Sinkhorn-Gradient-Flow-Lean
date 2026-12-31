module
public import SinkhornGradientFlow.DefsB.Rest2
import SinkhornGradientFlow.Stationary.LineWeight
import SinkhornGradientFlow.Interval.SiteFactors

/-! # Rows N409 and N410 (manuscript, Appendix A, l. 10822–10828 and 10898–10903)

The lower bounds of the three transforms with the Gaussian moments of the factors, and the start of the heat evolution of `B` -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.BridgeText

/-- **l. 10898-10903**: the growth of `B` and its derivatives, and `u_τ → B` in `C²` on compact sets -/
theorem heat_start {U : ℝ → ℝ} {s p : PTwo ℝ} {f g : ℝ → ℝ} (h : IsLineStationary U s p)
    (hd : IsDualPair unitCoeff s p f g) :
    ContDiff ℝ 2 (crossB U s f) ∧
    (∀ m, 0 < m → HessianGE m U → ∃ C : ℝ, ∀ j ≤ 2, ∀ y,
      |iteratedDeriv j (crossB U s f) y| ≤ C * (1 + |y|) ^ j * Real.exp ((1 - m) * y ^ 2 / 2 + C * |y|)) ∧
    ∀ j ≤ 2, TendstoLocallyUniformly (fun τ => iteratedDeriv j (heatU U s f τ)) (iteratedDeriv j (crossB U s f))
      (𝓝[>] 0) := by
  have hvol := h.potential.volume_absolutelyContinuous_line
  obtain ⟨m0, C0, -, -, Hw⟩ := h.exists_isHeatWeight
  have w := Hw f g hd
  set W := lineW U s f with hW
  have eB : crossB U s f = heatWeight W := crossB_eq_heatWeight hd h.potential
  -- the two derivatives of `B`
  have d1 (y : ℝ) : HasDerivAt (heatWeight W) ((y - deriv W y) * heatWeight W y) y := by
    have := ((((hasDerivAt_id y).fun_pow 2).div_const 2).fun_sub (w.convex.hasDerivAt y)).exp
    refine this.congr_deriv ?_
    simp only [id, heatWeight]; push_cast; ring
  have d2 (y : ℝ) : HasDerivAt (fun y => (y - deriv W y) * heatWeight W y)
      (((1 - deriv (deriv W) y) + (y - deriv W y) ^ 2) * heatWeight W y) y := by
    have := ((hasDerivAt_id y).fun_sub (w.convex.differentiable_deriv y).hasDerivAt).fun_mul (d1 y)
    refine this.congr_deriv ?_
    simp only [id]; ring
  have e1 : deriv (heatWeight W) = fun y => (y - deriv W y) * heatWeight W y := funext fun y => (d1 y).deriv
  have e2 : deriv (deriv (heatWeight W)) = fun y => ((1 - deriv (deriv W) y) + (y - deriv W y) ^ 2) * heatWeight W y := by
    rw [e1]; exact funext fun y => (d2 y).deriv
  have c2 : ContDiff ℝ 2 (heatWeight W) := by
    have := w.convex.contDiff
    unfold heatWeight
    fun_prop
  refine ⟨eB ▸ c2, fun m hm hge => ?_, fun j hj => ?_⟩
  · -- the lower curvature `m` of `U` passes to `W`
    have low (y : ℝ) : m ≤ deriv (deriv W) y := by
      have u2 : m ≤ deriv (deriv U) y := by
        have := hge y 1
        rw [iteratedFDeriv_two_line] at this
        simpa using this
      have hU1 : ContDiff ℝ 1 (deriv U) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) U from h.contDiff)).2.2
      have hB1 := hd.contDiff_condMean_right hvol
      have v : 0 ≤ deriv (condMean unitCoeff p s) y := by
        rw [deriv_condMean_line hd h.potential y]; exact variance_nonneg _ _
      have : deriv (deriv W) y = deriv (deriv U) y + deriv (condMean unitCoeff p s) y := by
        rw [hW, deriv_lineW hd h.contDiff h.potential]
        exact ((hU1.differentiable (by norm_num) y).hasDerivAt.fun_add (hB1.differentiable (by norm_num) y).hasDerivAt).deriv
      linarith
    have wm : IsConvexLine W m C0 := ⟨w.convex.contDiff, hm, low, w.convex.growth⟩
    obtain ⟨c, hc⟩ := wm.exists_critical
    have Bb (y : ℝ) : |heatWeight W y| ≤ Real.exp (-W c) * Real.exp ((1 - m) * y ^ 2 / 2 + m * |c| * |y|) := by
      rw [heatWeight, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have q := wm.quadratic_le hc y
      have k : c * y ≤ |c| * |y| := by rw [← abs_mul]; exact le_abs_self _
      have k' := mul_le_mul_of_nonneg_left k hm.le
      have : 0 ≤ m / 2 * c ^ 2 := by positivity
      nlinarith
    have C00 := w.C_nonneg
    set K := 2 + C0 + (1 + C0) ^ 2 with hK
    refine ⟨max (K * Real.exp (-W c)) (m * |c|), fun j hj y => ?_⟩
    set E := Real.exp ((1 - m) * y ^ 2 / 2 + max (K * Real.exp (-W c)) (m * |c|) * |y|) with hE
    have E0 : 0 < E := Real.exp_pos _
    have y1 : (1 : ℝ) ≤ 1 + |y| := by linarith [abs_nonneg y]
    have Bb' : |heatWeight W y| ≤ Real.exp (-W c) * E := by
      refine (Bb y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
      have := mul_le_mul_of_nonneg_right (le_max_right (K * Real.exp (-W c)) (m * |c|)) (abs_nonneg y)
      linarith
    have b0 : |y - deriv W y| ≤ (1 + C0) * (1 + |y|) := by
      have := w.convex.growth y
      have k := abs_sub y (deriv W y)
      nlinarith [abs_nonneg y]
    have finish (j : ℕ) (P : ℝ) (hP : |P| ≤ K * (1 + |y|) ^ j) :
        |P * heatWeight W y| ≤ max (K * Real.exp (-W c)) (m * |c|) * (1 + |y|) ^ j * E := by
      rw [abs_mul]
      refine (mul_le_mul hP Bb' (abs_nonneg _) (by positivity)).trans ?_
      have : K * (1 + |y|) ^ j * (Real.exp (-W c) * E) = K * Real.exp (-W c) * (1 + |y|) ^ j * E := by ring
      rw [this]
      gcongr
      exact le_max_left _ _
    have K1 : 1 ≤ K := by nlinarith [sq_nonneg (1 + C0)]
    rw [eB]
    interval_cases j
    · rw [iteratedDeriv_zero]
      simpa using finish 0 1 (by simpa using K1)
    · rw [iteratedDeriv_one, e1]
      refine finish 1 _ (b0.trans ?_)
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1 + C0)]) (by positivity)
    · rw [iteratedDeriv_succ, iteratedDeriv_one, e2]
      refine finish 2 _ ?_
      have w2 := w.upper y
      have w0 : 0 ≤ deriv (deriv W) y := hm.le.trans (low y)
      have s1 : (y - deriv W y) ^ 2 ≤ ((1 + C0) * (1 + |y|)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) b0 2
      have s2 : C0 * (1 + y ^ 2) ≤ C0 * (1 + |y|) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg y, sq_abs y]) C00
      have s3 : (1 : ℝ) ≤ (1 + |y|) ^ 2 := one_le_pow₀ y1
      have s4 := sq_nonneg (y - deriv W y)
      rw [abs_le]
      constructor <;> nlinarith
  · -- the heat transform is the average over `x + √τ Z`
    set φ : ℕ → ℝ → ℝ := fun j => iteratedDeriv j (heatWeight W) with hφ
    have f0 : φ 0 = heatWeight W := iteratedDeriv_zero
    have f1 : φ 1 = fun y => (y - deriv W y) * heatWeight W y := by rw [hφ]; simp only; rw [iteratedDeriv_one, e1]
    have f2 : φ 2 = fun y => ((1 - deriv (deriv W) y) + (y - deriv W y) ^ 2) * heatWeight W y := by
      rw [hφ]; simp only; rw [iteratedDeriv_succ, iteratedDeriv_one, e2]
    have grow : HeatGrowth (1 - m0 / 2) (φ j) := by
      interval_cases j
      · rw [f0]; exact w.heatGrowth_weight
      · rw [f1]; exact w.heatGrowth w.polyGrowth_b0
      · rw [f2]; exact w.heatGrowth (w.polyGrowth_c0.add (w.polyGrowth_b0.pow 2))
    have avg (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : iteratedDeriv j (heatU U s f τ) = gaussAvg (φ j) τ := by
      rw [(heatU_eq hd h.potential w hτ.1).1]
      have g1 : deriv (gaussAvg (heatWeight W) τ) = gaussAvg (φ 1) τ := by
        rw [f1]; exact funext fun x => (w.hasDerivAt_u hτ.2 x).deriv
      interval_cases j
      · rw [iteratedDeriv_zero, f0]
      · rw [iteratedDeriv_one, g1]
      · rw [iteratedDeriv_succ, iteratedDeriv_one, g1, f1, f2]
        exact funext fun x => (w.hasDerivAt_u' hτ.2 x).deriv
    have at0 : iteratedDeriv j (crossB U s f) = φ j := by rw [eB]
    rw [at0, tendstoLocallyUniformly_iff_filter]
    intro x
    rw [TendstoUniformlyOnFilter]
    intro u hu
    have κ0 := w.kappa_pos
    have κ1 := w.kappa_lt
    have cont := grow.continuousOn_avg κ0 κ1 (0, x) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
    have le : 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x ≤ 𝓝[Icc 0 1 ×ˢ univ] ((0 : ℝ), x) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mono (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self)) le_rfl
    have t1 : Tendsto (fun q : ℝ × ℝ => gaussAvg (φ j) q.1 q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (φ j x)) := by
      have := cont.mono_left le
      rwa [show Function.uncurry (gaussAvg (φ j)) (0, x) = φ j x from gaussAvg_zero _ _] at this
    have t2 : Tendsto (fun q : ℝ × ℝ => φ j q.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (φ j x)) :=
      (grow.1.tendsto x).comp tendsto_snd
    have t3 := (t2.prodMk_nhds t1).mono_right (nhds_le_uniformity (φ j x))
    have small : ∀ᶠ q : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x, q.1 ∈ Ioo (0 : ℝ) 1 :=
      tendsto_fst.eventually (Ioo_mem_nhdsGT one_pos)
    filter_upwards [t3 hu, small] with q hq hs
    rw [avg q.1 (Ioo_subset_Icc_self hs)]
    exact hq

/-- a transform of a probability law is at least `c e^{-C|x|}` -/
theorem transform_lower {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ : ℝ → ℝ}
    (hi : ∀ x : ℝ, Integrable (fun y => Real.exp (x * y) * Real.exp (-φ y)) μ) :
    ∃ c R : ℝ, 0 < c ∧ 0 ≤ R ∧ ∀ x, c * Real.exp (-(R * |x|)) ≤ ∫ y, Real.exp (x * y - φ y) ∂μ := by
  have U : ⋃ n : ℕ, Icc (-(n : ℝ)) n = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    exact ⟨n, abs_le.1 hn⟩
  have mono : Monotone fun n : ℕ => Icc (-(n : ℝ)) n := fun a b h =>
    Icc_subset_Icc (neg_le_neg (by exact_mod_cast h)) (by exact_mod_cast h)
  have : ∃ n : ℕ, μ (Icc (-(n : ℝ)) n) ≠ 0 := by
    by_contra! H
    have := measure_iUnion_null H (μ := μ)
    rw [U, measure_univ] at this
    exact one_ne_zero this
  obtain ⟨n, hn⟩ := this
  have i0 : Integrable (fun y => Real.exp (-φ y)) μ := by simpa using hi 0
  set c := ∫ y in Icc (-(n : ℝ)) n, Real.exp (-φ y) ∂μ with hc
  have c0 : 0 < c := by
    have : NeZero (μ.restrict (Icc (-(n : ℝ)) n)) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
    exact integral_exp_pos i0.integrableOn
  refine ⟨c, n, c0, Nat.cast_nonneg _, fun x => ?_⟩
  have i1 : Integrable (fun y => Real.exp (x * y - φ y)) μ :=
    (hi x).congr (.of_forall fun y => by simp only; rw [← Real.exp_add, ← sub_eq_add_neg])
  refine le_trans ?_ (setIntegral_le_integral i1 (.of_forall fun y => (Real.exp_pos _).le) (s := Icc (-(n : ℝ)) n))
  rw [mul_comm, hc, ← integral_const_mul]
  refine setIntegral_mono_on (i0.integrableOn.const_mul _) i1.integrableOn measurableSet_Icc fun y hy => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : |x * y| ≤ n * |x| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hy) (abs_nonneg x)
  linarith [neg_abs_le (x * y)]

/-- a factor `e^{-φ}` that is at most `e^{C|x|}` has a Gaussian moment under a law that has one -/
theorem factor_gaussian {μ : Measure ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) {a R c δ : ℝ} (hc : 0 < c) (δ0 : 0 < δ) (hδ : 2 * δ ≤ a)
    (hi : Integrable (fun x => Real.exp (a * ‖x‖ ^ 2)) μ)
    (hb : ∀ᵐ x ∂μ, c * Real.exp (-(R * |x|)) ≤ Real.exp (φ x)) : Integrable (fun x => Real.exp (δ * x ^ 2 - φ x)) μ := by
  refine (hi.const_mul (c⁻¹ * Real.exp (R ^ 2 / (4 * δ)))).mono' (by fun_prop) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, sq_abs]
  have e1 : Real.exp (-φ x) ≤ c⁻¹ * Real.exp (R * |x|) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), mul_inv, inv_inv, ← Real.exp_neg]
    exact hx
  have e2 : δ * x ^ 2 + R * |x| ≤ R ^ 2 / (4 * δ) + a * x ^ 2 := by
    have k : R * |x| ≤ δ * x ^ 2 + R ^ 2 / (4 * δ) := by
      have : δ * x ^ 2 + R ^ 2 / (4 * δ) - R * |x| = (2 * δ * |x| - R) ^ 2 / (4 * δ) := by
        rw [← sq_abs x]; field_simp; ring
      have : 0 ≤ (2 * δ * |x| - R) ^ 2 / (4 * δ) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right hδ (sq_nonneg x)
    linarith
  calc Real.exp (δ * x ^ 2 - φ x) = Real.exp (δ * x ^ 2) * Real.exp (-φ x) := by rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ Real.exp (δ * x ^ 2) * (c⁻¹ * Real.exp (R * |x|)) := mul_le_mul_of_nonneg_left e1 (Real.exp_pos _).le
    _ = c⁻¹ * Real.exp (δ * x ^ 2 + R * |x|) := by rw [Real.exp_add]; ring
    _ ≤ c⁻¹ * Real.exp (R ^ 2 / (4 * δ) + a * x ^ 2) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- **l. 10822-10828**: the lower bound of the three transforms and the Gaussian moments of the factors
`σ = e^{-f_s} s`, `α = e^{-f} s`, `β = e^{-g} p` -/
theorem factor_moments {U : ℝ → ℝ} {s p : PTwo ℝ} {f g fs : ℝ → ℝ} (h : IsLineStationary U s p)
    (hd : IsDualPair unitCoeff s p f g) (hs : IsDualPair unitCoeff s s fs fs) :
    (∃ c C : ℝ, 0 < c ∧ ∀ x, c * Real.exp (-(C * |x|)) ≤ ∫ y, Real.exp (x * y - g y) ∂p.meas ∧
      c * Real.exp (-(C * |x|)) ≤ ∫ y, Real.exp (x * y - fs y) ∂s.meas ∧
      c * Real.exp (-(C * |x|)) ≤ ∫ y, Real.exp (x * y - f y) ∂s.meas) ∧
    ∃ δ > 0, Integrable (fun x => Real.exp (δ * x ^ 2 - fs x)) s.meas ∧
      Integrable (fun x => Real.exp (δ * x ^ 2 - f x)) s.meas ∧ Integrable (fun x => Real.exp (δ * x ^ 2 - g x)) p.meas := by
  have hsG := h.hasGaussianMoment_source
  have hpG := h.hasGaussianMoment_target
  have iF (x : ℝ) := hd.integrable_exp_line (.inl hpG) x
  have iG (x : ℝ) := hs.integrable_exp_line (.inr rfl) x
  have iA (x : ℝ) := hd.swap.integrable_exp_line (.inl hsG) x
  obtain ⟨c1, R1, c10, R10, l1⟩ := transform_lower iF
  obtain ⟨c2, R2, c20, R20, l2⟩ := transform_lower iG
  obtain ⟨c3, R3, c30, R30, l3⟩ := transform_lower iA
  set c := min c1 (min c2 c3) with hc
  set R := max R1 (max R2 R3) with hR
  have c0 : 0 < c := lt_min c10 (lt_min c20 c30)
  have mono (c' R' x : ℝ) (h1 : c ≤ c') (h2 : R' ≤ R) : c * Real.exp (-(R * |x|)) ≤ c' * Real.exp (-(R' * |x|)) :=
    mul_le_mul h1 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))) (Real.exp_pos _).le
      (c0.le.trans h1)
  have L1 (x : ℝ) : c * Real.exp (-(R * |x|)) ≤ ∫ y, Real.exp (x * y - g y) ∂p.meas :=
    (mono c1 R1 x (min_le_left _ _) (le_max_left _ _)).trans (l1 x)
  have L2 (x : ℝ) : c * Real.exp (-(R * |x|)) ≤ ∫ y, Real.exp (x * y - fs y) ∂s.meas :=
    (mono c2 R2 x ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))).trans (l2 x)
  have L3 (x : ℝ) : c * Real.exp (-(R * |x|)) ≤ ∫ y, Real.exp (x * y - f y) ∂s.meas :=
    (mono c3 R3 x ((min_le_right _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).trans (l3 x)
  refine ⟨⟨c, R, c0, fun x => ⟨L1 x, L2 x, L3 x⟩⟩, ?_⟩
  -- the marginal identities express the factors through the transforms
  have row {q ν : PTwo ℝ} {u v : ℝ → ℝ} (k : IsDualPair unitCoeff q ν u v) :
      ∀ᵐ x ∂q.meas, ∫ y, Real.exp (x * y - v y) ∂ν.meas = Real.exp (u x) := by
    filter_upwards [k.ae_exp_eq] with x hx
    have e := hx.2
    simp only [unitCoeff, RCLike.inner_apply, conj_trivial, div_one] at e
    rw [← e]
    exact integral_congr_ae (.of_forall fun y => by simp only; rw [mul_comm])
  have hf : ∀ᵐ x ∂s.meas, c * Real.exp (-(R * |x|)) ≤ Real.exp (f x) := by
    filter_upwards [row hd] with x hx using hx ▸ L1 x
  have hfs : ∀ᵐ x ∂s.meas, c * Real.exp (-(R * |x|)) ≤ Real.exp (fs x) := by
    filter_upwards [row hs] with x hx using hx ▸ L2 x
  have hg : ∀ᵐ x ∂p.meas, c * Real.exp (-(R * |x|)) ≤ Real.exp (g x) := by
    filter_upwards [row hd.swap] with x hx using hx ▸ L3 x
  obtain ⟨a1, a10, i1⟩ := hsG
  obtain ⟨a2, a20, i2⟩ := hpG
  set δ := min a1 a2 / 2 with hδ
  have δ0 : 0 < δ := by have := lt_min a10 a20; positivity
  have d1 : 2 * δ ≤ a1 := by have := min_le_left a1 a2; linarith
  have d2 : 2 * δ ≤ a2 := by have := min_le_right a1 a2; linarith
  exact ⟨δ, δ0, factor_gaussian hs.measurable_left c0 δ0 d1 i1 hfs, factor_gaussian hd.measurable_left c0 δ0 d1 i1 hf,
    factor_gaussian hd.measurable_right c0 δ0 d2 i2 hg⟩

end SGF.BridgeText

module
public import SinkhornGradientFlow.Interval.StepIdentity
import Mathlib.Tactic

/-! # The error of one short heat step is `o(s)`, uniformly

For (sc:kernel), manuscript lines 11031-11094. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

theorem integral_sq_gaussianReal : ∫ ξ : ℝ, ξ ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h1 := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h1
  simpa using h1

theorem tendsto_exp_quotient {α : Type*} {l : Filter α} {s v : α → ℝ} {v₀ : ℝ} (hs : Tendsto s l (𝓝 0)) (hs0 : ∀ᶠ p in l, s p ≠ 0)
    (hv : Tendsto v l (𝓝 v₀)) : Tendsto (fun p => (Real.exp (s p * v p) - 1) / s p) l (𝓝 v₀) := by
  have h1 : ContinuousAt (dslope Real.exp 0) 0 := continuousAt_dslope_same.2 Real.differentiableAt_exp
  have h2 : Tendsto (fun p => s p * v p) l (𝓝 0) := by simpa using hs.mul hv
  have h3 := hv.mul (h1.tendsto.comp h2)
  rw [dslope_same, Real.deriv_exp, Real.exp_zero, mul_one] at h3
  refine h3.congr' (hs0.mono fun p hp => ?_)
  have h4 := sub_smul_dslope Real.exp 0 (s p * v p)
  simp only [sub_zero, smul_eq_mul, Real.exp_zero] at h4
  simp only [Function.comp]
  rw [← h4]; field_simp

/-- `s ↓ 0`, `t → t₀` in the unit interval, `z → z₀` -/
def stepFilter (t₀ z₀ : ℝ) : Filter (ℝ × ℝ × ℝ) := 𝓝[>] 0 ×ˢ 𝓝[Icc 0 1 ×ˢ univ] (t₀, z₀)

namespace stepFilter
variable (t₀ z₀ : ℝ)

instance : (stepFilter t₀ z₀).IsCountablyGenerated := by unfold stepFilter; infer_instance

theorem small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ p in stepFilter t₀ z₀, p.1 ∈ Ioc (0 : ℝ) δ :=
  tendsto_fst.eventually (Ioc_mem_nhdsGT hδ)

theorem time : ∀ᶠ p in stepFilter t₀ z₀, p.2.1 ∈ Icc (0 : ℝ) 1 :=
  (tendsto_snd.eventually self_mem_nhdsWithin : ∀ᶠ p in stepFilter t₀ z₀, p.2 ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).mono
    fun _ hp => hp.1

theorem tendsto_s : Tendsto (fun p : ℝ × ℝ × ℝ => p.1) (stepFilter t₀ z₀) (𝓝 0) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem tendsto_z : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2) (stepFilter t₀ z₀) (𝓝 z₀) :=
  (continuous_snd.tendsto (t₀, z₀)).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)

theorem tendsto_t : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.1) (stepFilter t₀ z₀) (𝓝 t₀) :=
  (continuous_fst.tendsto (t₀, z₀)).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)

variable {t₀}
theorem tendsto_of {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ univ)) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ξ : ℝ) :
    Tendsto (fun p : ℝ × ℝ × ℝ => F p.2.1 (p.2.2 + √p.1 * ξ)) (stepFilter t₀ z₀) (𝓝 (F t₀ z₀)) := by
  have := (tendsto_z t₀ z₀).add (((Real.continuous_sqrt.tendsto 0).comp (tendsto_s t₀ z₀)).mul_const ξ)
  simp only [Real.sqrt_zero, zero_mul, add_zero] at this
  have h1 : Tendsto (fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2 + √p.1 * ξ)) (stepFilter t₀ z₀) (𝓝[Icc 0 1 ×ˢ univ] (t₀, z₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_t t₀ z₀).prodMk_nhds this, (time t₀ z₀).mono fun p hp => ⟨hp, mem_univ _⟩⟩
  exact (hF (t₀, z₀) ⟨ht₀, mem_univ _⟩).tendsto.comp h1

end stepFilter

/-- convergence at every point gives uniform convergence on compact sets -/
theorem exists_small_of_tendsto {E : ℝ → ℝ → ℝ → ℝ} (hE : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ z₀,
    Tendsto (fun p : ℝ × ℝ × ℝ => E p.1 p.2.1 p.2.2) (stepFilter t₀ z₀) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioc 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-R) R,
    |E s t z| ≤ ε := by
  have near : {p : ℝ × ℝ × ℝ | p.2.1 ∈ Icc (0 : ℝ) 1 → |E p.1 p.2.1 p.2.2| ≤ ε} ∈
      𝓝[>] (0 : ℝ) ×ˢ 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := by
    refine (isCompact_Icc.prod isCompact_Icc).mem_prod_nhdsSet_of_forall fun q hq => ?_
    have h0 := hE q.1 hq.1 q.2
    have h1 := h0 (Metric.closedBall_mem_nhds 0 hε)
    rw [mem_map, stepFilter] at h1
    obtain ⟨T, hT, T', hT', hsub⟩ := mem_prod_iff.1 h1
    obtain ⟨T₂, hT₂, hsub'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hT'
    refine mem_prod_iff.2 ⟨T, hT, T₂, hT₂, fun p hp hpS => ?_⟩
    have h2 : p ∈ T ×ˢ T' := ⟨hp.1, hsub' ⟨hp.2, ⟨hpS, mem_univ _⟩⟩⟩
    have h3 := hsub h2
    rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero] at h3
    exact h3
  obtain ⟨T, hT, T', hT', hsub⟩ := mem_prod_iff.1 near
  obtain ⟨δ₂, hδ₂, hT₂⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hT
  refine ⟨δ₂, hδ₂, fun s hs t ht z hz => ?_⟩
  have h2 : (t, z) ∈ T' := subset_of_mem_nhdsSet hT' (mk_mem_prod ht hz)
  have h1 : (s, t, z) ∈ T ×ˢ T' := mk_mem_prod (hT₂ hs) h2
  exact hsub h1 ht

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M)
include h

/-- limits of the averages -/
theorem tendsto_stepAvg {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (z₀ : ℝ) {P : ℝ × ℝ × ℝ → ℝ → ℝ} {Q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hc : ∀ᶠ p in stepFilter t₀ z₀, Continuous (P p))
    (hb : ∀ᶠ p in stepFilter t₀ z₀, ∀ ξ, |P p ξ| ≤ a * (1 + |ξ|) ^ 6)
    (hP : ∀ ξ, Tendsto (fun p => P p ξ) (stepFilter t₀ z₀) (𝓝 (Q ξ))) :
    Tendsto (fun p : ℝ × ℝ × ℝ => stepAvg W p.1 p.2.1 p.2.2 (P p)) (stepFilter t₀ z₀)
      (𝓝 ((∫ ξ, Q ξ ∂gaussianReal 0 1) * gaussAvg (heatWeight W) t₀ z₀)) := by
  obtain ⟨A, c, δ, hA, hc0, hδ, hδ1, H⟩ := h.exists_dom
  have m1 := stepFilter.small t₀ z₀ hδ
  have m2 := stepFilter.time t₀ z₀
  have tu := stepFilter.tendsto_of z₀ (h.heatGrowth_weight.continuousOn_avg h.kappa_pos h.kappa_lt) ht₀
  have m3 : ∀ᶠ p in stepFilter t₀ z₀, gaussAvg (heatWeight W) p.2.1 p.2.2 ≤ gaussAvg (heatWeight W) t₀ z₀ + 1 := by
    have := (tu 0).eventually (Iic_mem_nhds (lt_add_one _))
    simpa using this
  have m4 : ∀ᶠ p in stepFilter t₀ z₀, |p.2.2| ≤ |z₀| + 1 := (stepFilter.tendsto_z t₀ z₀).abs.eventually (Iic_mem_nhds (lt_add_one _))
  rw [← integral_mul_const]
  unfold stepAvg
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ => a * (A * Real.exp (c * 1 * (1 + (|z₀| + 1)) ^ 2) * (gaussAvg (heatWeight W) t₀ z₀ + 1)) * stepG ξ) ?_ ?_
    (integrable_stepG.const_mul _) (.of_forall fun ξ => (hP ξ).mul (tu ξ))
  · filter_upwards [hc, m2] with p h1 h2
    have := h.continuous_u h2
    fun_prop
  · filter_upwards [hb, m1, m2, m3, m4] with p h1 h2 h3 h4 h5
    refine .of_forall fun ξ => ((H p.1 h2 p.2.1 h3 p.2.2).1 a (P p) ha h1 ξ).trans ?_
    have hu := (h.u_pos h3.2 p.2.2).le
    have h6 : p.1 ≤ 1 := h2.2.trans hδ1
    have h7 : 0 ≤ stepG ξ := (Real.exp_pos _).le
    gcongr

include hψ

theorem tendsto_stepErr {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (z₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ × ℝ => stepErr W ψ η p.1 p.2.1 p.2.2) (stepFilter t₀ z₀) (𝓝 0) := by
  obtain ⟨a, ha, Ha⟩ := h.exists_step_le hψ
  have m1 := stepFilter.small t₀ z₀ one_pos
  have m2 := stepFilter.time t₀ z₀
  have m4 : ∀ᶠ p in stepFilter t₀ z₀, |p.2.2| ≤ |z₀| + 1 := (stepFilter.tendsto_z t₀ z₀).abs.eventually (Iic_mem_nhds (lt_add_one _))
  set V0 := weightV W t₀ z₀
  set D0 := testD W ψ η t₀ z₀
  set u0 := gaussAvg (heatWeight W) t₀ z₀ with hu0
  have hu0' : u0 ≠ 0 := (h.u_pos ht₀.2 z₀).ne'
  -- pointwise limits
  have lB (ξ : ℝ) : Tendsto (fun p : ℝ × ℝ × ℝ => stepB W p.1 p.2.1 p.2.2 ξ) (stepFilter t₀ z₀) (𝓝 (V0 * ξ)) :=
    tendsto_quotient (fun t ht x => h.hasDerivAt_weightB' ht.2 x) h.continuousOn_weightV ht₀ z₀ ξ
  have lP (ξ : ℝ) : Tendsto (fun p : ℝ × ℝ × ℝ => stepP W ψ p.1 p.2.1 p.2.2 ξ) (stepFilter t₀ z₀) (𝓝 (D0 * ξ)) :=
    tendsto_quotient (F := fun t x => heatMean W t x ψ) (fun t ht x => h.hasDerivAt_heatMean hψ ht.2 x)
      (h.continuousOn_testD hψ) ht₀ z₀ ξ
  have lV (ξ : ℝ) : Tendsto (fun p : ℝ × ℝ × ℝ => stepV W ψ η p.1 p.2.1 p.2.2 ξ) (stepFilter t₀ z₀) (𝓝 (V0 * D0)) :=
    (tendsto_exp_quotient (stepFilter.tendsto_s t₀ z₀) (m1.mono fun p hp => hp.1.ne')
      (stepFilter.tendsto_of z₀ h.continuousOn_weightV ht₀ ξ)).mul
      (stepFilter.tendsto_of z₀ (h.continuousOn_testD hψ) ht₀ ξ)
  -- continuity
  have cB : ∀ᶠ p : ℝ × ℝ × ℝ in stepFilter t₀ z₀, Continuous (stepB W p.1 p.2.1 p.2.2) := m2.mono fun p hp => by
    have := h.continuous_weightB' hp
    unfold stepB; fun_prop
  have cP : ∀ᶠ p : ℝ × ℝ × ℝ in stepFilter t₀ z₀, Continuous (stepP W ψ p.1 p.2.1 p.2.2) := m2.mono fun p hp => by
    have := h.continuous_heatMean_test hψ hp
    have h2 : Continuous fun ξ => heatMean W p.2.1 (p.2.2 + √p.1 * ξ) ψ := this.comp (by fun_prop)
    unfold stepP; fun_prop
  have cV : ∀ᶠ p : ℝ × ℝ × ℝ in stepFilter t₀ z₀, Continuous (stepV W ψ η p.1 p.2.1 p.2.2) := m2.mono fun p hp => by
    have := h.continuous_weightV' hp
    have h2 := h.continuous_testD hψ hp
    unfold stepV; fun_prop
  -- bounds
  set a' := a ^ 2 * (1 + (|z₀| + 1)) ^ 6 with ha'
  have ha0 : 0 ≤ a' := by positivity
  have lift {z ξ q : ℝ} (hz : |z| ≤ |z₀| + 1) (hq : |q| ≤ a * (1 + |z|) ^ 3 * (1 + |ξ|) ^ 3) : |q| ≤ a' * (1 + |ξ|) ^ 6 := by
    have hx1 : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
    have hx2 : (1 : ℝ) ≤ 1 + (|z₀| + 1) := by linarith [abs_nonneg z₀]
    have haa : a ≤ a ^ 2 := le_self_pow₀ ha (by norm_num)
    refine hq.trans ?_
    calc _ ≤ a ^ 2 * (1 + (|z₀| + 1)) ^ 3 * (1 + |ξ|) ^ 3 := by gcongr
      _ ≤ _ := by rw [ha']; gcongr <;> norm_num
  have bd : ∀ᶠ p : ℝ × ℝ × ℝ in stepFilter t₀ z₀, ∀ ξ, |stepB W p.1 p.2.1 p.2.2 ξ| ≤ a' * (1 + |ξ|) ^ 6 ∧
      |stepP W ψ p.1 p.2.1 p.2.2 ξ| ≤ a' * (1 + |ξ|) ^ 6 ∧ |stepV W ψ η p.1 p.2.1 p.2.2 ξ| ≤ a' * (1 + |ξ|) ^ 6 ∧
      |stepB W p.1 p.2.1 p.2.2 ξ * stepP W ψ p.1 p.2.1 p.2.2 ξ| ≤ a' * (1 + |ξ|) ^ 6 := by
    filter_upwards [m1, m2, m4] with p h1 h2 h3 ξ
    obtain ⟨b1, b2, b3⟩ := Ha p.1 h1 p.2.1 h2 p.2.2 ξ
    refine ⟨lift h3 b1, lift h3 b2, lift h3 b3, ?_⟩
    rw [abs_mul]
    calc _ ≤ (a * (1 + |p.2.2|) ^ 3 * (1 + |ξ|) ^ 3) * (a * (1 + |p.2.2|) ^ 3 * (1 + |ξ|) ^ 3) :=
          mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
      _ = a ^ 2 * (1 + |p.2.2|) ^ 6 * (1 + |ξ|) ^ 6 := by ring
      _ ≤ _ := by rw [ha']; gcongr
  have L1 := h.tendsto_stepAvg ht₀ z₀ (P := fun p ξ => stepB W p.1 p.2.1 p.2.2 ξ * stepP W ψ p.1 p.2.1 p.2.2 ξ) ha0
    (cB.and cP |>.mono fun p hp => hp.1.mul hp.2) (bd.mono fun p hp ξ => (hp ξ).2.2.2) fun ξ => (lB ξ).mul (lP ξ)
  have L2 := h.tendsto_stepAvg ht₀ z₀ (P := fun p => stepB W p.1 p.2.1 p.2.2) ha0 cB (bd.mono fun p hp ξ => (hp ξ).1) lB
  have L3 := h.tendsto_stepAvg ht₀ z₀ (P := fun p => stepP W ψ p.1 p.2.1 p.2.2) ha0 cP (bd.mono fun p hp ξ => (hp ξ).2.1) lP
  have L4 := h.tendsto_stepAvg ht₀ z₀ (P := fun p => stepV W ψ η p.1 p.2.1 p.2.2) ha0 cV (bd.mono fun p hp ξ => (hp ξ).2.2.1) lV
  have L0 := h.tendsto_stepAvg ht₀ z₀ (P := fun _ _ => 1) (Q := fun _ => 1) zero_le_one (.of_forall fun _ => continuous_const)
    (.of_forall fun _ ξ => by rw [abs_one, one_mul]; exact one_le_pow₀ (by linarith [abs_nonneg ξ])) fun _ => tendsto_const_nhds
  have e1 : ∫ ξ, V0 * ξ * (D0 * ξ) ∂gaussianReal 0 1 = V0 * D0 := by
    rw [show (fun ξ : ℝ => V0 * ξ * (D0 * ξ)) = fun ξ => V0 * D0 * ξ ^ 2 from funext fun ξ => by ring, integral_const_mul,
      integral_sq_gaussianReal, mul_one]
  have e2 (q : ℝ) : ∫ ξ, q * ξ ∂gaussianReal 0 1 = 0 := by rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have e4 (q : ℝ) : ∫ _ξ : ℝ, q ∂gaussianReal 0 1 = q := by simp
  rw [e1] at L1
  rw [e2] at L2 L3
  rw [e4] at L4 L0
  have L : Tendsto (fun p : ℝ × ℝ × ℝ => stepErr W ψ η p.1 p.2.1 p.2.2) (stepFilter t₀ z₀) _ :=
    (L1.sub ((L2.mul L3).div L0 (by simpa using hu0'))).sub L4
  simpa using L

/-- smallness on compact sets -/
theorem exists_stepErr_near {ε : ℝ} (hε : 0 < ε) (R : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioc 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-R) R,
    |stepErr W ψ η s t z| ≤ ε :=
  exists_small_of_tendsto (E := stepErr W ψ η) (fun _ ht₀ z₀ => h.tendsto_stepErr hψ ht₀ z₀) hε R

/-- **one step has the error `o(s)`**, uniformly in the time and with a Gaussian weight in space -/
theorem exists_stepErr_small {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Ioc 0 δ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
    |stepErr W ψ η s t z| ≤ ε * quadAvg (1 - m / 4) t z := by
  obtain ⟨A, c, δ₁, hA, hc, hδ, hδ1, H⟩ := h.exists_stepErr_le hψ
  obtain ⟨K, hK0, hK⟩ := h.exists_u_le
  have hm := h.convex.pos
  have hm1 := h.le_one
  obtain ⟨M₁, hM1, hM1'⟩ := exists_pow_le_exp_sq 12 (δ := m / 32) (by positivity)
  set B := (√(1 - (1 - m / 2)))⁻¹ with hB
  have hB0 : 0 ≤ B := by positivity
  set Q := A * M₁ * Real.exp (m / 32) * K * B with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set R := max 1 (16 * Q / (m * ε)) with hR
  -- far away
  have far : ∀ s ∈ Ioc 0 (min δ₁ (m / (64 * (c + 1)))), ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, R ≤ |z| →
      |stepErr W ψ η s t z| ≤ ε * quadAvg (1 - m / 4) t z := by
    intro s hs t ht z hz
    have hs1 : s ∈ Ioc 0 δ₁ := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have hs2 : c * s ≤ m / 64 := by
      have h1 : s ≤ m / (64 * (c + 1)) := hs.2.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [hs.1]
    have q0 : 0 < quadAvg (1 - m / 4) t z := quadAvg_pos (by nlinarith [ht.1, ht.2]) z
    have h1 := quadAvg_gain (κ := 1 - m / 2) (κ' := 1 - m / 4) (by linarith) (by linarith) ht (by linarith) z
    have h2 : Real.exp (c * s * (1 + |z|) ^ 2) ≤ Real.exp (m / 32) * Real.exp (m / 32 * z ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : (1 + |z|) ^ 2 ≤ 2 + 2 * z ^ 2 := by rw [← sq_abs z]; nlinarith [sq_nonneg (|z| - 1)]
      calc c * s * (1 + |z|) ^ 2 ≤ m / 64 * (2 + 2 * z ^ 2) := by gcongr
        _ = _ := by ring
    have h4 : |stepErr W ψ η s t z| ≤ Q * Real.exp (-(m / 16 * z ^ 2)) * quadAvg (1 - m / 4) t z := by
      calc _ ≤ A * (M₁ * Real.exp (m / 32 * z ^ 2)) * (Real.exp (m / 32) * Real.exp (m / 32 * z ^ 2)) *
            (K * (B * Real.exp (-((1 - m / 4 - (1 - m / 2)) * z ^ 2 / 2)) * quadAvg (1 - m / 4) t z)) := by
            refine (H s hs1 t ht z).trans ?_
            have hu := (h.u_pos ht.2 z).le
            have h5 := (hK t ht z).trans (mul_le_mul_of_nonneg_left h1 hK0)
            have h6 := hM1' z
            gcongr
        _ = Q * (Real.exp (m / 32 * z ^ 2) * Real.exp (m / 32 * z ^ 2) *
              Real.exp (-((1 - m / 4 - (1 - m / 2)) * z ^ 2 / 2))) * quadAvg (1 - m / 4) t z := by rw [hQ]; ring
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 3; ring
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ q0.le)
    have hz1 : 1 ≤ |z| := (le_max_left _ _).trans hz
    have hz2 : 16 * Q / (m * ε) ≤ |z| := (le_max_right _ _).trans hz
    have hz3 : 16 * Q / (m * ε) ≤ z ^ 2 := by rw [← sq_abs]; nlinarith
    rw [div_le_iff₀ (by positivity)] at hz3
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h7 := Real.add_one_le_exp (m / 16 * z ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left h7 hε.le]
  obtain ⟨δ₂, hδ₂, near⟩ := h.exists_stepErr_near hψ hε R
  refine ⟨min (min δ₁ (m / (64 * (c + 1)))) δ₂, by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hδ1), fun s hs t ht z => ?_⟩
  rcases le_total R |z| with hz | hz
  · exact far s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht z hz
  · refine (near s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ t ht z (abs_le.1 hz)).trans (le_mul_of_one_le_right hε.le ?_)
    have k0 : 0 ≤ 1 - m / 4 := by linarith
    have k1 : (1 - m / 4) * t < 1 := (mul_le_of_le_one_right k0 ht.2).trans_lt (by linarith)
    have k2 : 0 ≤ (1 - m / 4) * z ^ 2 / 2 := by positivity
    exact (Real.one_le_exp k2).trans (one_le_quadAvg k0 ht.1 k1 z)

end IsHeatWeight
end SGF

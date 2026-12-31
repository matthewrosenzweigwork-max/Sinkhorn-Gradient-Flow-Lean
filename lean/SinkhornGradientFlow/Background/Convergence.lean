module
public import SinkhornGradientFlow.Background.SiteSums
import SinkhornGradientFlow.Plans.DensityCoupling
import SinkhornGradientFlow.Flow.ConditionalMeanL2

/-! # The first laws tend to the background

Support for Proposition 5.5 (manuscript, Section 5.4, "Convergence", line 6660): `s_a → b` in `W₂`, from weak convergence and
a common Gaussian moment. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛]
namespace ArraySpec
variable {D : ArraySpec V 𝓛 κ N} (hD : D.OK) {T : V →L[ℝ] V}

section one
variable {a : ℝ} {X : Fin N × 𝓛 → V} (hg : D.Good a) (hX : D.IsMotion a X) {s : PTwo V}
  (hs : s.meas = ∑ j ∈ D.sites a, ENNReal.ofReal (D.mass a j.1 * D.wt a X (D.pos a X j) / D.Zn a X) •
    Measure.dirac (T (D.pos a X j)))

include hD hg hX hs in
/-- integrals of the first law -/
theorem integral_first (f : V → ℝ) : Integrable f s.meas ∧ ∫ x, f x ∂s.meas =
    (∑ j ∈ D.sites a, D.mass a j.1 * (D.wt a X (D.pos a X j) * f (T (D.pos a X j)))) / D.Zn a X := by
  have hi : ∀ j ∈ D.sites a, Integrable f (ENNReal.ofReal (D.mass a j.1 * D.wt a X (D.pos a X j) / D.Zn a X) •
      Measure.dirac (T (D.pos a X j))) := fun j _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [hs]
  refine ⟨integrable_finsetSum_measure.2 hi, ?_⟩
  rw [integral_finsetSum_measure hi, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : 0 ≤ D.mass a j.1 * D.wt a X (D.pos a X j) / D.Zn a X :=
    (div_pos (mul_pos (mass_pos hD hg.pos _) (wt_pos hD hg hX _)) (Zn_pos hD hg hX)).le
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h1, smul_eq_mul]; ring
end one

variable {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0))
  {X : ι → Fin N × 𝓛 → V} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i)) {s : ι → PTwo V}
  (hs : ∀ᶠ i in L, (s i).meas = ∑ j ∈ D.sites (a i), ENNReal.ofReal (D.mass (a i) j.1 *
    D.wt (a i) (X i) (D.pos (a i) (X i) j) / D.Zn (a i) (X i)) • Measure.dirac (T (D.pos (a i) (X i) j)))
  {K : ℝ} (hK : 0 < K) {b : PTwo V}
  (hb : b.meas = (volume.withDensity fun w => ENNReal.ofReal (K * backDens D.A D.u w)).map T)

include hD ha hX hs hK hb in
/-- integrals of functions with a small Gaussian growth converge -/
theorem tendsto_integral_first {f : V → ℝ} (hf : Continuous f) {C q : ℝ} (hq : q < (1 - D.α ^ 2) / 2)
    (hfC : ∀ z, |f (T z)| ≤ C * Real.exp (q * ‖z‖ ^ 2)) :
    Tendsto (fun i => ∫ x, f x ∂(s i).meas) L (𝓝 (∫ x, f x ∂b.meas)) := by
  have hα : 0 < (1 - D.α ^ 2) / 2 := by nlinarith [hD.α_nonneg, hD.α_lt_one]
  have hBc := continuous_backDens hD
  have hB0 : ∀ z, 0 ≤ K * backDens D.A D.u z := fun z => (mul_pos hK (backDens_pos hD z)).le
  have hbi : ∀ {g : V → ℝ}, Continuous g → ∫ x, g x ∂b.meas = K * ∫ z, backDens D.A D.u z * g (T z) := fun {g} hg => by
    rw [hb, integral_map (by fun_prop) (by fun_prop), integral_withDensity_ofReal (by fun_prop) hB0,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have h1 := tendsto_sum_wt hD ha hX (hf.comp T.continuous) hq hfC
  have h2 := tendsto_sum_wt hD ha hX (f := fun _ => 1) continuous_const (C := 1) (q := 0) hα (by simp)
  have h3 : K * ∫ z, backDens D.A D.u z * 1 = 1 := by
    rw [← hbi (g := fun _ => 1) continuous_const]; simp
  have h4 : ∫ z, backDens D.A D.u z * 1 = K⁻¹ := (eq_inv_of_mul_eq_one_right h3)
  have hgc := gaussConst_pos (V := V)
  have h5 := h1.div h2 (by rw [h4]; positivity)
  have h6 : gaussConst V * ∫ z, backDens D.A D.u z * f (T z) = (∫ x, f x ∂b.meas) * (gaussConst V * K⁻¹) := by
    rw [hbi hf]; field_simp
  rw [h4] at h5
  change Tendsto _ L (𝓝 ((gaussConst V * ∫ z, backDens D.A D.u z * f (T z)) / (gaussConst V * K⁻¹))) at h5
  rw [h6, mul_div_cancel_right₀ _ (by positivity)] at h5
  refine h5.congr' ?_
  filter_upwards [ha.eventually (eventually_good hD), hX, hs] with i g1 g2 g3
  rw [(integral_first hD g1 g2 g3 f).2, Zn]
  simp

include hD ha hX hs hK hb in
/-- the first laws tend to the background in `W₂` -/
theorem tendsto_first : Tendsto s L (𝓝 b) := by
  refine tendsto_of_seq_tendsto fun x hx => ?_
  have ha' := ha.comp hx
  have hX' := hx.eventually hX
  have hs' := hx.eventually hs
  have hgood := (ha'.eventually (eventually_good hD)).and (hX'.and hs')
  have hα : 0 < (1 - D.α ^ 2) / 2 := by nlinarith [hD.α_nonneg, hD.α_lt_one]
  set m := (1 - D.α ^ 2) / (4 * (‖T‖ ^ 2 + 1)) with hm
  have hm0 : 0 < m := by have : 0 < 1 - D.α ^ 2 := by linarith
                         positivity
  -- the common Gaussian moment
  have hmom : Tendsto (fun n => ∫ y, Real.exp (m * ‖y‖ ^ 2) ∂(s (x n)).meas) atTop
      (𝓝 (∫ y, Real.exp (m * ‖y‖ ^ 2) ∂b.meas)) := by
    refine tendsto_integral_first hD ha' hX' hs' hK hb (by fun_prop) (C := 1) (q := (1 - D.α ^ 2) / 4)
      (by linarith) fun z => ?_
    rw [abs_of_pos (Real.exp_pos _), one_mul, Real.exp_le_exp]
    have h1 : ‖T z‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖z‖ ^ 2 := by rw [← mul_pow]; gcongr; exact T.le_opNorm z
    have h2 : m * ‖T‖ ^ 2 ≤ (1 - D.α ^ 2) / 4 := by
      rw [hm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc _ ≤ m * (‖T‖ ^ 2 * ‖z‖ ^ 2) := by gcongr
      _ = m * ‖T‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hgood.and (hmom.eventually (gt_mem_nhds (lt_add_one _))))
  rw [← tendsto_add_atTop_iff_nat n₀]
  refine tendsto_of_weak_of_gaussian ?_ ⟨m, hm0, Real.toNNReal ((∫ y, Real.exp (m * ‖y‖ ^ 2) ∂b.meas) + 1), fun n => ?_⟩
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    have h1 := tendsto_integral_first hD ha' hX' hs' hK hb f.continuous (C := ‖f‖) (q := 0) hα fun z => by
      simpa using f.norm_coe_le_norm (T z)
    exact (tendsto_add_atTop_iff_nat n₀).2 h1
  · obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hn₀ (n + n₀) (Nat.le_add_left _ _)
    change ∫⁻ y, ENNReal.ofReal (Real.exp (m * ‖y‖ ^ 2)) ∂(s (x (n + n₀))).meas ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (integral_first hD g1 g2 g3 _).1 (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal g4.le
end ArraySpec
end SGF

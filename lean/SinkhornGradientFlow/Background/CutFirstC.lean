module
public import SinkhornGradientFlow.Background.CutLawC
public import SinkhornGradientFlow.Background.CutRowFactor
import SinkhornGradientFlow.Background.BackgroundFactors
import SinkhornGradientFlow.Background.CutMotion
import SinkhornGradientFlow.Background.ArrayLaws
import SinkhornGradientFlow.Strip.Nonzero
import SinkhornGradientFlow.Flow.ConditionalMeanL2

/-! # Existence of the pair of the array, and the limit of its first law

Manuscript, l. 6664-6680 (N143). The first law converges to the background law in `W₂`, uniformly in the motions: the integrals converge for all
continuous functions below a small Gaussian exponent. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-- the facts of `bet_facts`, with the hypotheses on `c_X` taken from `cutoff_factor` -/
theorem pair_ready (hF : Full D ϑ χ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ (D.ret a).Nonempty ∧ ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    D.bet ϑ ε a X e ≠ 0 ∧ HasAnalyticDensity (D.bet ϑ ε a X e) ∧ (∃ b > 0, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (D.bet ϑ ε a X e)) ∧
      (∀ z, ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.bet ϑ ε a X e) = D.FD ϑ a X e z) ∧ (∀ z, 0 < D.FD ϑ a X e z) ∧
      ∀ _ : Fintype (D.ret a), D.fX ϑ a X e = Cut.logFG ε (hF.ok.DzE ε) (fun j : D.ret a => D.pos a X j) (D.weight a X) (D.bet ϑ ε a X e) := by
  have hD := hF.ok
  obtain ⟨-, h1, h2⟩ := cutoff_factor hD hF.dim hF.symϑ hF.symχ
  obtain ⟨cu, U, hcu, hu, hU⟩ := hD.exists_u_bound
  filter_upwards [hD.bet_facts ϑ ε, h1, h2 0 1 one_pos] with a ⟨ha, hne, h⟩ h1 h2
  refine ⟨ha, hne, fun X hX e he => ?_⟩
  obtain ⟨k1, m, hm, k2⟩ := h1 X hX e he
  refine h X hX e k1 (fun w => hm.trans_le (k2 w)) (U + 1) fun w => ?_
  have k3 := h2 X hX e he w
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at k3
  calc _ = |D.u w + (D.cX ϑ a X e w - D.u w)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hU w) k3)

/-- the pair `s_a, p_a` of (eq:density-inverse) exists for every motion, and `p_a` has a positive analytic density, l. 6664–6667 -/
theorem exists_pair (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    (∃ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p) ∧
      ∀ s p : PTwo (E d), IsPair ε (D.sig ε a X) (D.bet ϑ ε a X e) s p → HasAnalyticDensity p.meas := by
  have _ := hR
  have hD := hF.ok
  filter_upwards [pair_ready hF ε] with a ⟨ha, hne, h⟩ X hX e he
  obtain ⟨k1, k2, ⟨b, hb, k3⟩, -⟩ := h X hX e he
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have := hne.to_subtype
  have hw := hD.weight_pos ha X
  rw [hD.sig_eq]
  constructor
  · let i := (Fintype.equivFin (D.ret a)).symm
    have : Nonempty (Fin (Fintype.card (D.ret a))) := i.nonempty
    rw [← Equiv.sum_comp i]
    exact Cut.exists_pair (fun j => hw (i j)) hb k3 k1
  · exact fun s p hp => Cut.IsPair.hasAnalyticDensity hw hb k3 hp k2

/-- a limit that is uniform in further data, from sequences -/
theorem eventually_dist_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {P : ℝ → PTwo V → Prop} {b : PTwo V} (h : ∀ (a : ℕ → ℝ) (s : ℕ → PTwo V), Tendsto a atTop (𝓝[>] 0) → (∀ n, P (a n) (s n)) → Tendsto s atTop (𝓝 b))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ s, P a s → dist s b ≤ η := by
  by_contra hc
  have h1 : ∃ᶠ a in 𝓝[>] (0 : ℝ), ∃ s, P a s ∧ η < dist s b := by
    refine (not_eventually.1 hc).mono fun a ha => ?_
    push Not at ha; exact ha
  obtain ⟨a, ha, h2⟩ := exists_seq_forall_of_frequently h1
  choose s h3 h4 using h2
  obtain ⟨n, hn⟩ := ((h a s ha h3).eventually (Metric.ball_mem_nhds b hη)).exists
  exact absurd (Metric.mem_ball.1 hn) (not_lt.2 (h4 n).le)

/-- continuous functions are integrable for the first law -/
theorem integrable_first_law (hD : D.OK) (ε : Coeff) {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) {β : Measure (E d)} {s p : PTwo (E d)}
    (h : IsPair ε (D.sig ε a X) β s p) (f : E d → ℝ) : Integrable f s.meas := by
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have h1 := h.1
  have e1 : ∀ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂(D.sig ε a X) = ∑ j : D.ret a, D.weight a X j * Real.exp (⟪x, hD.DzE ε (D.pos a X j)⟫ / ε.1) := fun x => by
    rw [hD.sig_eq, Cut.integral_sites (hD.weight_pos ha X)]
  simp only [e1] at h1
  rw [h1, integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hD.sig_eq]
  exact integrable_finsetSum_measure.2 fun j _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

section test
variable {F : E d → ℝ} (hFc : Continuous F) {C q : ℝ} (hq : q < (1 - (⨆ i, D.α i) ^ 2) / 2) (ε : Coeff) (hFC : ∀ z, |F (D.Dz ε z)| ≤ C * Real.exp (q * ‖z‖ ^ 2))

theorem env_mul_le {K c : ℝ} {ρ : E d → ℝ} {z : E d} (h : |D.env ρ z| ≤ K * Real.exp (-(c * ‖z‖ ^ 2))) (hC : |F (D.Dz ε z)| ≤ C * Real.exp (q * ‖z‖ ^ 2)) :
    |D.env ρ z * F (D.Dz ε z)| ≤ K * C * Real.exp (-((c - q) * ‖z‖ ^ 2)) := by
  rw [abs_mul]
  calc _ ≤ K * Real.exp (-(c * ‖z‖ ^ 2)) * (C * Real.exp (q * ‖z‖ ^ 2)) := mul_le_mul h hC (abs_nonneg _) ((abs_nonneg _).trans h)
    _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

include hFc hq hFC

theorem tendsto_test (hF : Full D ϑ χ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    |(D.SR a X fun z => D.env (D.ρR a X) z * F (D.Dz ε z)) - ∫ z, D.env (heat 1 D.u) z * F (D.Dz ε z)| ≤ η := by
  have hD := hF.ok
  obtain ⟨K, hK, hE⟩ := exists_env_bound hF
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hFC 0); simpa using this
  have hDc : Continuous (D.Dz ε) := (hD.DzE ε).continuous
  exact hD.riemann (G := fun q z => D.env (D.ρR q.1 q.2) z * F (D.Dz ε z)) (fun z => (tendsto_env hF z).mul (((hFc.comp hDc).tendsto z).comp tendsto_snd))
    (mul_nonneg hK hC) (sub_pos.2 hq) (hE.mono fun a h X hX z => env_mul_le ε (h X hX z) (hFC z)) hη
end test

/-! ### the background -/

theorem stdGaussian_eq_g : stdGaussian (E d) = volume.withDensity fun x : E d => ENNReal.ofReal (g x) := by
  rw [Probability.stdGaussian_eq_withDensity_norm (E d)]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Cut.g_eq_gaussConst, gaussConst, gauss, neg_div]

theorem continuous_heat_factor (hD : D.OK) : Continuous (heat 1 D.u) := by
  obtain ⟨cu, -, ⟨U, hU⟩, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  have h : heat 1 D.u = fun x => (Strip.heatC D.u (toC x)).re := funext fun x => by rw [Strip.heatC_toC, Complex.ofReal_re]
  rw [h]; exact Complex.continuous_re.comp ((Strip.differentiable_heatC cu hU).continuous.comp continuous_toC)

/-- the background law in the coordinate `z = D⁻¹ x`: its density is the limit integrand over a constant -/
theorem background_map (hF : Full D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i) {b : PTwo (E d)}
    (hb : IsBackground ε lam D.α D.u b) : Continuous (D.env (heat 1 D.u)) ∧ (∀ z, 0 ≤ D.env (heat 1 D.u) z) ∧ ∃ Z : ℝ, 0 < Z ∧
      b.meas = (volume.withDensity fun z => ENNReal.ofReal (D.env (heat 1 D.u) z / Z)).map (D.Dz ε) := by
  have hD := hF.ok
  obtain ⟨cu, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  have hu := hD.factor_pos
  have cH : Continuous (heat 1 D.u) := continuous_heat_factor hD
  have hA : Continuous D.Az := (dgL D.α).continuous
  have hg := Cut.continuous_g (d := d)
  have hT : Measurable (D.Dz ε) := (hD.DzE ε).continuous.measurable
  obtain ⟨h1, Z, -, hZ, h2⟩ := TwoFactor.background_from_factors hD.α_mem hlam hD.factor hb rfl
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ((stdGaussian (E d)).withDensity fun w => ENNReal.ofReal (D.u w)).map (D.Dz ε) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E d → ℝ, G = fun x => ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂μ := ⟨_, rfl⟩
  have h3 : b.meas = μ.withDensity fun x => ENNReal.ofReal (G x / Z) := by rw [hG, hμ]; exact h2
  have GD (z : E d) : G (D.Dz ε z) = Real.exp (‖D.Az z‖ ^ 2 / 2) * heat 1 D.u (D.Az z) := by rw [hG, hμ]; exact h1 z
  have mG : Measurable G := by
    have e : G = fun x => Real.exp (‖D.Az ((hD.DzE ε).symm x)‖ ^ 2 / 2) * heat 1 D.u (D.Az ((hD.DzE ε).symm x)) := funext fun x => by
      rw [← GD, ← hD.DzE_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [e]
    exact Continuous.measurable (by fun_prop)
  refine ⟨by unfold Data.env; fun_prop, fun z => mul_nonneg (mul_nonneg (mul_nonneg (g_pos z).le (Real.exp_pos _).le) (hu z).le)
    (integral_nonneg fun x => (hu _).le), Z, hZ, ?_⟩
  rw [h3, hμ, withDensity_map_eq hT (by fun_prop), stdGaussian_eq_g, ← withDensity_mul _ (by fun_prop) (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 2
  funext z
  rw [Pi.mul_apply, Pi.mul_apply, ← ENNReal.ofReal_mul (hu z).le, ← ENNReal.ofReal_mul (g_pos z).le, GD, Data.env]
  congr 1; ring

/-- the integrals of the background law -/
theorem background_test (hF : Full D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i) {b : PTwo (E d)}
    (hb : IsBackground ε lam D.α D.u b) {F : E d → ℝ} (hFc : Continuous F) {C q : ℝ} (hq : q < (1 - (⨆ i, D.α i) ^ 2) / 2)
    (hFC : ∀ z, |F (D.Dz ε z)| ≤ C * Real.exp (q * ‖z‖ ^ 2)) :
    Integrable F b.meas ∧ 0 < ∫ z, D.env (heat 1 D.u) z ∧ ∫ x, F x ∂b.meas = (∫ z, D.env (heat 1 D.u) z * F (D.Dz ε z)) / ∫ z, D.env (heat 1 D.u) z := by
  have hD := hF.ok
  obtain ⟨c1, h0, Z, hZ, h⟩ := background_map hF hlam hb
  obtain ⟨cu, U, hcu, hu, hU⟩ := hD.exists_u_bound
  have hT : Continuous (D.Dz ε) := (hD.DzE ε).continuous
  have hH (y : E d) : |heat 1 D.u y| ≤ U := by
    rw [← Real.norm_eq_abs, heat]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hU _)).trans_eq (by rw [probReal_univ, mul_one])
  have hi {F : E d → ℝ} (hFc : Continuous F) : ∫ x, F x ∂b.meas = (∫ z, D.env (heat 1 D.u) z * F (D.Dz ε z)) / Z := by
    rw [h, integral_map hT.measurable.aemeasurable hFc.aestronglyMeasurable, TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (ae_of_all _ fun z => div_nonneg (h0 z) hZ.le), ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [smul_eq_mul]; ring)
  have h1 : ∫ z, D.env (heat 1 D.u) z = Z := by
    have h2 := hi (F := fun _ => 1) continuous_const
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h2
    rwa [eq_div_iff hZ.ne', one_mul, eq_comm] at h2
  refine ⟨?_, h1 ▸ hZ, h1.symm ▸ hi hFc⟩
  rw [h, integrable_map_measure hFc.aestronglyMeasurable hT.measurable.aemeasurable,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h2 := (Cut.integrable_gauss_exp (V := E d) (sub_pos.2 hq) 0).const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2) * U * U * C / Z)
  have m1 := hFc.measurable.comp hT.measurable
  have m2 := c1.measurable
  refine h2.mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun z => ?_)
  · exact (by fun_prop : Measurable fun z => (ENNReal.ofReal (D.env (heat 1 D.u) z / Z)).toReal).mul m1
  have h3 : |D.env (heat 1 D.u) z| ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * U * U * Real.exp (-((1 - (⨆ i, D.α i) ^ 2) / 2 * ‖z‖ ^ 2)) :=
    (env_le hF hU hH z).trans_eq (by congr 3; ring)
  have h4 := env_mul_le ε h3 (hFC z)
  rw [ENNReal.toReal_ofReal (div_nonneg (h0 z) hZ.le), Function.comp_apply, smul_eq_mul, Real.norm_eq_abs, div_mul_eq_mul_div, abs_div, abs_of_pos hZ, zero_mul, add_zero]
  rw [div_mul_eq_mul_div]
  gcongr

/-! ### convergence in `W₂` -/

/-- the pairs of the array for the parameter `a` -/
def IsFirst (D : Data d N) (ε : Coeff) (a : ℝ) (s : PTwo (E d)) : Prop :=
  0 < a ∧ ∃ X, D.IsMotion a X ∧ ∃ (β : Measure (E d)) (p : PTwo (E d)), IsPair ε (D.sig ε a X) β s p

section
variable (hF : Full D ϑ χ) {ε : Coeff} {lam : Fin d → ℝ} (hlam : ∀ i, ε.1 * lam i = (1 - D.α i ^ 2) / D.α i) {b : PTwo (E d)}
    (hb : IsBackground ε lam D.α D.u b)
include hF hlam hb

theorem tendsto_integral_test {a : ℕ → ℝ} {s : ℕ → PTwo (E d)} (ha : Tendsto a atTop (𝓝[>] 0)) (hs : ∀ n, IsFirst D ε (a n) (s n)) {F : E d → ℝ}
    (hFc : Continuous F) {C q : ℝ} (hq : q < (1 - (⨆ i, D.α i) ^ 2) / 2) (hFC : ∀ z, |F (D.Dz ε z)| ≤ C * Real.exp (q * ‖z‖ ^ 2)) :
    Tendsto (fun n => ∫ x, F x ∂(s n).meas) atTop (𝓝 (∫ x, F x ∂b.meas)) := by
  have hD := hF.ok
  choose hp X hX β p h using hs
  have h1 {F : E d → ℝ} (hFc : Continuous F) {C q : ℝ} (hq : q < (1 - (⨆ i, D.α i) ^ 2) / 2) (hFC : ∀ z, |F (D.Dz ε z)| ≤ C * Real.exp (q * ‖z‖ ^ 2)) :
      Tendsto (fun n => D.SR (a n) (X n) fun z => D.env (D.ρR (a n) (X n)) z * F (D.Dz ε z)) atTop (𝓝 (∫ z, D.env (heat 1 D.u) z * F (D.Dz ε z))) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [ha.eventually (tendsto_test hFc hq ε hFC hF (half_pos hη))] with n hn
    exact (hn _ (hX n)).trans_lt (half_lt_self hη)
  obtain ⟨-, hZ, e⟩ := background_test hF hlam hb hFc hq hFC
  have h2 := h1 (F := fun _ => 1) continuous_const (C := 1) (q := 0) hF.exp_pos (by simp)
  simp only [mul_one] at h2
  rw [e]
  refine ((h1 hFc hq hFC).div h2 hZ.ne').congr fun n => ?_
  exact (integral_first_law hD ε (hp n) (X n) (h n) F).symm

/-- a Gaussian exponent for which the functions `e^{m |x|²}` are tests -/
theorem exists_test_exponent (ε : Coeff) : ∃ m > 0, (1 - (⨆ i, D.α i) ^ 2) / 4 < (1 - (⨆ i, D.α i) ^ 2) / 2 ∧
    ∀ z, |Real.exp (m * ‖D.Dz ε z‖ ^ 2)| ≤ 1 * Real.exp ((1 - (⨆ i, D.α i) ^ 2) / 4 * ‖z‖ ^ 2) := by
  have hc := hF.exp_pos
  have hc' : 0 < (1 - (⨆ i, D.α i) ^ 2) / 4 := by linarith
  set T : E d →L[ℝ] E d := (hF.ok.DzE ε : E d →L[ℝ] E d)
  refine ⟨(1 - (⨆ i, D.α i) ^ 2) / 4 / (‖T‖ ^ 2 + 1), div_pos hc' (by positivity), by linarith, fun z => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), one_mul, Real.exp_le_exp]
  have h1 : ‖D.Dz ε z‖ ^ 2 ≤ (‖T‖ ^ 2 + 1) * ‖z‖ ^ 2 := by
    calc _ ≤ (‖T‖ * ‖z‖) ^ 2 := by gcongr; exact T.le_opNorm z
      _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  calc _ ≤ (1 - (⨆ i, D.α i) ^ 2) / 4 / (‖T‖ ^ 2 + 1) * ((‖T‖ ^ 2 + 1) * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (div_pos hc' (by positivity)).le
    _ = _ := by field_simp

theorem background_hasGaussianMoment : HasGaussianMoment b.meas := by
  obtain ⟨m, hm, hq, h⟩ := exists_test_exponent hF hlam hb ε
  exact ⟨m, hm, (background_test hF hlam hb (by fun_prop) hq h).1⟩

/-- **l. 6671–6680**: the first law converges to the background law in `W₂` -/
theorem tendsto_first_law {a : ℕ → ℝ} {s : ℕ → PTwo (E d)} (ha : Tendsto a atTop (𝓝[>] 0)) (hs : ∀ n, IsFirst D ε (a n) (s n)) :
    Tendsto s atTop (𝓝 b) := by
  obtain ⟨m, hm, hq, h⟩ := exists_test_exponent hF hlam hb ε
  obtain ⟨B, hB⟩ := (tendsto_integral_test hF hlam hb ha hs (F := fun x => Real.exp (m * ‖x‖ ^ 2)) (by fun_prop) hq h).bddAbove_range
  refine tendsto_of_weak_of_gaussian ?_ ⟨m, hm, Real.toNNReal B, fun n => ?_⟩
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    exact tendsto_integral_test hF hlam hb ha hs f.continuous (C := ‖f‖) (q := 0) hF.exp_pos fun z => by simpa using f.norm_coe_le_norm (D.Dz ε z)
  · obtain ⟨h1, X, hX, β, p, h2⟩ := hs n
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_first_law hF.ok ε h1 X h2 _) (ae_of_all _ fun y => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (hB ⟨n, rfl⟩)

/-- the half of `marginals_tendsto` for `s_a` -/
theorem first_law_dist_le {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ (β : Measure (E d)) (s p : PTwo (E d)),
    IsPair ε (D.sig ε a X) β s p → dist s b ≤ η := by
  filter_upwards [eventually_dist_le (P := IsFirst D ε) (fun a s ha hs => tendsto_first_law hF hlam hb ha hs) hη, self_mem_nhdsWithin] with a h (ha : 0 < a)
    X hX β s p hp
  exact h s ⟨ha, X, hX, β, p, hp⟩
end

end SGF.Arr

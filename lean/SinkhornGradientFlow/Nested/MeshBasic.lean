module
public import SinkhornGradientFlow.Nested.MeshAlong
import SinkhornGradientFlow.Background.SiteInjective

/-! # N216: the choice of the frequencies, the band of `u`, and the separation of the sites

Manuscript, l. 10025-10042 (the constants), l. 10058-10060 (the Fourier measure of `u`), l. 10256-10259 (the separation, the end of
the proof of Lemma 8.3). -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- the constants for a prescribed `α₀` -/
theorem exists_constants_of {n₀ Mg α₀ : ℝ} (J : ℕ) (hn : 0 ≤ n₀) (hM : n₀ < Mg) (h1 : √(n₀ / Mg) < α₀) : ∃ δ θ₀ θ₁ θ₂ B L₁ b : ℝ, 0 < δ ∧
    √n₀ / α₀ + δ < θ₀ ∧ θ₀ < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < √Mg ∧ J + 2 < B ∧ J + 2 < L₁ ∧ 0 < b ∧ (B + 2 * L₁) * b < (θ₀ ^ 2 - (√n₀ / α₀ + δ) ^ 2) / 2 ∧
    (J + 2 * L₁ + 1) * b < δ ^ 2 / 16 := by
  have hα : 0 < α₀ := (Real.sqrt_nonneg _).trans_lt h1
  have hMs : 0 < √Mg := Real.sqrt_pos.2 (hn.trans_lt hM)
  set q := √n₀ / α₀ with hq
  have hq0 : 0 ≤ q := by positivity
  have hqM : q < √Mg := by
    rw [Real.sqrt_div hn, div_lt_iff₀ hMs] at h1
    rw [hq, div_lt_iff₀ hα]; linarith
  set δ := (√Mg - q) / 5 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
  have hΔ : 0 < ((q + 2 * δ) ^ 2 - (q + δ) ^ 2) / 2 := by nlinarith
  set m := min (((q + 2 * δ) ^ 2 - (q + δ) ^ 2) / 2) (δ ^ 2 / 16) with hm
  have hm0 : 0 < m := lt_min hΔ (by positivity)
  set S : ℝ := 3 * (J + 3) + 1 with hS
  have hS0 : 0 < S := by positivity
  have hb : S * (m / (2 * S)) = m / 2 := by field_simp
  have hb0 : 0 < m / (2 * S) := by positivity
  refine ⟨δ, q + 2 * δ, q + 3 * δ, q + 4 * δ, J + 3, J + 3, m / (2 * S), hδ0, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hb0, ?_, ?_⟩
  · calc ((J : ℝ) + 3 + 2 * (J + 3)) * (m / (2 * S)) ≤ S * (m / (2 * S)) := by gcongr; linarith
      _ = m / 2 := hb
      _ < m := by linarith
      _ ≤ _ := min_le_left _ _
  · calc ((J : ℝ) + 2 * (J + 3) + 1) * (m / (2 * S)) ≤ S * (m / (2 * S)) := by gcongr; linarith
      _ = m / 2 := hb
      _ < m := by linarith
      _ ≤ _ := min_le_right _ _

/-- the frequencies of the bracket have length at most `u_*/a` -/
theorem norm_frequency_le {n₀ α₀ δ a α : ℝ} (hα₀ : 0 < α₀) (ha : 0 < a) (hα : α₀ ≤ α) {ξ l : E d} (hξ : ‖ξ‖ ≤ δ / a) (hl : ‖l‖ ^ 2 ≤ n₀) :
    ‖ξ + (α * a)⁻¹ • l‖ ≤ (√n₀ / α₀ + δ) / a := by
  have h1 : ‖l‖ ≤ √n₀ := Real.le_sqrt_of_sq_le hl
  have h2 : 0 < α := hα₀.trans_le hα
  calc _ ≤ ‖ξ‖ + ‖(α * a)⁻¹ • l‖ := norm_add_le _ _
    _ ≤ δ / a + (α₀ * a)⁻¹ * √n₀ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
    _ = _ := by field_simp; ring

/-- **l. 10025–10042**: the constants can be chosen before `ε` and `v`, and for `α ≥ α₀` the frequencies of the bracket have length at most `u_*/a` -/
theorem exists_constants {n₀ Mg : ℝ} {J : ℕ} (hn : 0 ≤ n₀) (hM : n₀ < Mg) : ∃ α₀ δ θ₀ θ₁ θ₂ B L₁ b : ℝ, √(n₀ / Mg) < α₀ ∧ α₀ < 1 ∧ 0 < δ ∧
    √n₀ / α₀ + δ < θ₀ ∧ θ₀ < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < √Mg ∧ J + 2 < B ∧ J + 2 < L₁ ∧ 0 < b ∧ (B + 2 * L₁) * b < (θ₀ ^ 2 - (√n₀ / α₀ + δ) ^ 2) / 2 ∧
    (J + 2 * L₁ + 1) * b < δ ^ 2 / 16 ∧ ∀ a α : ℝ, 0 < a → α₀ ≤ α → ∀ ξ l : E d, ‖ξ‖ ≤ δ / a → ‖l‖ ^ 2 ≤ n₀ →
      ‖ξ + (α * a)⁻¹ • l‖ ≤ (√n₀ / α₀ + δ) / a := by
  have h1 : √(n₀ / Mg) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (hn.trans_lt hM)]; exact hM
  have h0 := Real.sqrt_nonneg (n₀ / Mg)
  obtain ⟨δ, θ₀, θ₁, θ₂, B, L₁, b, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := exists_constants_of (α₀ := (1 + √(n₀ / Mg)) / 2) J hn hM (by linarith)
  exact ⟨(1 + √(n₀ / Mg)) / 2, δ, θ₀, θ₁, θ₂, B, L₁, b, by linarith, by linarith, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
    fun a α ha hα ξ l hξ hl => norm_frequency_le (by linarith) ha hα hξ hl⟩

/-- the band of a dilated function -/
theorem HasBand.dilate {K m : ℝ} {v : E d → ℝ} (h : HasBand K m v) {c : ℝ} (hc : 0 < c) : HasBand (c * K) m (fun w => v (c • w)) := by
  obtain ⟨ν, θ, h1, h2, h3, h4, h5, h6⟩ := h
  have hm : Measurable fun x : E d => c • x := measurable_const_smul c
  refine ⟨ν.map fun x => c • x, fun x => θ (c⁻¹ • x), inferInstance, by fun_prop, fun x => h3 _, ?_, ?_, fun w => ?_⟩
  · rw [Measure.map_apply hm Metric.isClosed_closedBall.measurableSet.compl]
    refine measure_mono_null (fun x hx => ?_) h4
    simp only [mem_preimage, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hc.le] at hx
    exact lt_of_mul_lt_mul_left hx hc.le
  · rwa [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  · rw [h6, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- **l. 10058–10060**: the Fourier measure of `u` has the total variation of that of `v`, and its support lies in the unit ball for small `ε` -/
theorem scaled_band {K m lam : ℝ} {v : E d → ℝ} (hv : HasBand K m v) (hlam : 0 < lam) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e α : ℝ, 0 < e → e < e₀ → 0 < α → α < 1 → 1 - α ^ 2 = e * lam * α → HasBand 1 m (uu e α v) := by
  refine ⟨(K ^ 2 + 1)⁻¹, by positivity, fun e α he he0 hα hα1 _ => ?_⟩
  have h0 : 0 < α * e := mul_pos hα he
  obtain ⟨ν, θ, h1, h2, h3, h4, h5, h6⟩ := hv.dilate (Real.sqrt_pos.2 h0)
  refine ⟨ν, θ, h1, h2, h3, measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall ?_)) h4, h5, h6⟩
  refine (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).1 ?_)
  rw [mul_pow, Real.sq_sqrt h0.le]
  rw [lt_inv_comm₀ he (by positivity), ← one_div, lt_div_iff₀ he] at he0
  nlinarith [sq_nonneg K, mul_le_of_le_one_left he.le hα1.le]

/-- **l. 10256–10259**: the separation; `c` depends on the periods and the nodes only and is chosen before the other constants, `ε`, `v` and `L` -/
theorem lattice_separation {𝓛 : Submodule ℤ (E d)} (h𝓛 : DiscreteTopology 𝓛) {w : Fin N → E d} (hw : ∀ i j, i ≠ j → w i - w j ∉ 𝓛) : ∃ c : ℝ, 0 < c ∧
    (∀ a : ℝ, 0 < a → ∀ i j : Fin N × 𝓛, i ≠ j → c * a ≤ ‖a • (w i.1 + (i.2 : E d)) - a • (w j.1 + (j.2 : E d))‖) ∧
    ∀ D : Par d N, D.OK → D.𝓛 = 𝓛 → D.w = w → ∃ C : ℝ, ∀ lam : ℝ, 0 < lam → ∀ K : ℝ, 0 < K → Along K lam fun e a α => ∀ X, D.IsMotion e a X →
      (∀ j, ‖D.pos a X j - a • (D.w j.1 + (j.2 : E d))‖ ≤ C * (a * D.t a) + D.r a) ∧
      ∀ i j, i ≠ j → c / 2 * a * √(α * e) ≤ ‖√(α * e) • D.pos a X i - √(α * e) • D.pos a X j‖ := by
  obtain ⟨c, hc, h⟩ := exists_site_separation (𝓛 := 𝓛) hw
  have h' : ∀ a : ℝ, 0 < a → ∀ i j : Fin N × 𝓛, i ≠ j → c * a ≤ ‖a • (w i.1 + (i.2 : E d)) - a • (w j.1 + (j.2 : E d))‖ := fun a ha i j hij => by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, mul_comm]
    exact mul_le_mul_of_nonneg_left (h i j hij) ha.le
  refine ⟨c, hc, h', ?_⟩
  rintro D hD rfl rfl
  refine ⟨D.C, fun lam _ K hK => ?_⟩
  have hC := hD.C_pos
  have hs : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ i, ‖D.wt (D.t a) i - D.w i‖ ≤ D.C * D.t a) ∧ D.t a ≤ c / (8 * D.C) * a ^ 0 ∧ D.r a ≤ c / 8 * a ^ 1 := by
    filter_upwards [hD.tendsto_t.eventually hD.interp, hD.t_le 0 (η := c / (8 * D.C)) (by positivity), hD.r_le 1 (η := c / 8) (by positivity)] with a h1 h2 h3
      using ⟨fun i => (h1.2 i).1, h2, h3⟩
  refine (Along.of_scale hK hs).mono hK fun e a α he ha hα _ _ ⟨h1, h2, h3⟩ X hX => ?_
  have key : ∀ j, ‖D.pos a X j - a • (D.w j.1 + (j.2 : E d))‖ ≤ D.C * (a * D.t a) + D.r a := fun j => by
    have e1 : D.pos a X j - a • (D.w j.1 + (j.2 : E d)) = a • (D.wt (D.t a) j.1 - D.w j.1) + X j := by
      rw [Par.pos, Par.pos0, smul_sub, smul_add, smul_add]; abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hX.1 j))
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    calc _ ≤ a * (D.C * D.t a) := by gcongr; exact h1 _
      _ = _ := by ring
  refine ⟨key, fun i j hij => ?_⟩
  have hb : D.C * (a * D.t a) + D.r a ≤ c / 4 * a := by
    have h4 : D.C * (a * D.t a) ≤ D.C * (a * (c / (8 * D.C) * a ^ 0)) := by gcongr
    have h5 : D.C * (a * (c / (8 * D.C) * a ^ 0)) = c / 8 * a := by field_simp
    rw [pow_one] at h3
    linarith
  have h6 := h' a ha i j hij
  have h7 : ‖a • (D.w i.1 + (i.2 : E d)) - a • (D.w j.1 + (j.2 : E d))‖ ≤ ‖D.pos a X i - D.pos a X j‖ +
      (‖D.pos a X i - a • (D.w i.1 + (i.2 : E d))‖ + ‖D.pos a X j - a • (D.w j.1 + (j.2 : E d))‖) := by
    have e2 : a • (D.w i.1 + (i.2 : E d)) - a • (D.w j.1 + (j.2 : E d)) = (D.pos a X i - D.pos a X j) -
      ((D.pos a X i - a • (D.w i.1 + (i.2 : E d))) - (D.pos a X j - a • (D.w j.1 + (j.2 : E d)))) := by abel
    rw [e2]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  have h8 := key i
  have h9 := key j
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  gcongr
  linarith
end SGF.MeshText

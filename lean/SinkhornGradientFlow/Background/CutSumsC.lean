module
public import SinkhornGradientFlow.Background.CutSitesC
public import SinkhornGradientFlow.Background.CutMassC
import SinkhornGradientFlow.Background.CutLow
import SinkhornGradientFlow.Background.CutHigh
import SinkhornGradientFlow.Background.CutOmit
import SinkhornGradientFlow.Strip.Nonzero

/-! # N153: `ρ_X` and `ρ_R` on bounded complex sets

Manuscript, l. 7846-7848. By (eq:low) and (eq:high) of order zero, `ρ_X - H u` is uniformly small on the real space, with
constants that depend on the factor `u` through its frequency bound and its Fourier mass only. Applied to `u cos⟨θ,·⟩` and
`u sin⟨θ,·⟩`, `|θ| ≤ M`, this gives the convergence for `|z| ≤ M`. The omitted sites are at distance at least `R - M` from the
real part of `z`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
open SGF.Strip (imC reC heatC)
open SGF.Cut (sumC)
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-! ### the modulated factors -/

theorem hasBand_phase (c : ℂ) (hc : ‖c‖ ≤ 1) (θ : E d) : HasBand ‖θ‖ 1 fun y => (Complex.exp (Complex.I * (⟪θ, y⟫ : ℝ)) * c).re := by
  have h := Cut.hasBand_re (M := Measure.dirac ()) (S := fun _ => θ) (C := fun _ => c) (K := ‖θ‖) (m := 1) measurable_const (integrable_const _)
    (ae_of_all _ fun _ _ => le_rfl) (by simpa using hc)
  have e : (fun y => (Complex.exp (Complex.I * (⟪θ, y⟫ : ℝ)) * c).re) = rwave (Measure.dirac ()) (fun _ => θ) (fun _ => c) := by
    funext y; rw [rwave, wave, integral_dirac]
  rwa [e]

theorem hasBand_cos (θ : E d) : HasBand ‖θ‖ 1 fun y => Real.cos ⟪θ, y⟫ := by
  have h := hasBand_phase 1 (by simp) θ
  simpa [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using h

theorem hasBand_sin (θ : E d) : HasBand ‖θ‖ 1 fun y => Real.sin ⟪θ, y⟫ := by
  have h := hasBand_phase (-Complex.I) (by simp) θ
  simpa [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] using h

/-- the modulated factors have representations with one frequency bound and one mass -/
theorem exists_modulated {K m M : ℝ} {u : E d → ℝ} (h : HasBand K m u) (hK : 0 ≤ K) (hm : 0 ≤ m) {θ : E d} (hθ : ‖θ‖ ≤ M) :
    (∃ ν θ', FactorRep ν θ' (K + M) (fun y => u y * Real.cos ⟪θ, y⟫) ∧ ν.real univ ≤ m) ∧
      ∃ ν θ', FactorRep ν θ' (K + M) (fun y => u y * Real.sin ⟪θ, y⟫) ∧ ν.real univ ≤ m := by
  have hM : 0 ≤ K + M := add_nonneg hK ((norm_nonneg θ).trans hθ)
  have hle : K + ‖θ‖ ≤ K + M := by linarith
  exact ⟨((h.mul (hasBand_cos θ) hm zero_le_one).mono hle (mul_one m).le).exists_factorRep hM hm,
    ((h.mul (hasBand_sin θ) hm zero_le_one).mono hle (mul_one m).le).exists_factorRep hM hm⟩

/-! ### the comparison on the real space -/

/-- the bound of `T_a μ_X - 1` and its regularity, uniformly in the motions, (eq:low) of order zero -/
theorem Data.OK.exists_low (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    Continuous (D.Tμ ϑ a X) ∧ ∀ y, |D.Tμ ϑ a X y - 1| ≤ C * (D.t a + a⁻¹ * D.r a) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨C, hC, h⟩ := Cut.low_frequency hD.cubature hϑ hD.θ₁_pos hD.θ₂_lt 0
  have hC' := hD.C_pos
  refine ⟨C * (D.C + 1), by positivity, ?_⟩
  have ht0 : Tendsto (fun a => D.C * D.t a) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_nhdsWithin_iff.1 hD.tendsto_t).1.const_mul D.C
  filter_upwards [eventually_small one_pos, hD.r_le_id, hD.interp_t, ht0.eventually_le_const one_pos] with a ⟨ha, ha1⟩ hr hi ht X hX
  have h1 := h a (D.C * D.t a) (D.r a) ha ha1 (mul_pos hC' (D.t_pos a)).le ht (D.r_pos a).le hr (D.wt (D.t a)) (fun k => (hi.2 k).1) X hX.1
  refine ⟨h1.1.continuous, fun y => ?_⟩
  have h2 := h1.2 0 le_rfl y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul, zero_add, pow_one] at h2
  refine h2.trans ?_
  have h3 : 0 ≤ a⁻¹ * D.r a := (mul_pos (inv_pos.2 ha) (D.r_pos a)).le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  nlinarith [D.t_pos a]

/-- `ρ_X - H v → 0` uniformly on the real space, with one rate for all factors `v` of given frequency bound, mass and size -/
theorem Data.OK.exists_real_limit (hD : D.OK) (hϑ : IsSymbol ϑ D.θ₁ D.θ₂) (K m U : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ (ν : Measure (E d)) (θ : E d → ℂ) (v : E d → ℝ), FactorRep ν θ K v → ν.real univ ≤ m → (∀ x, |v x| ≤ U) → ∀ y,
      |(∑' j, D.mass a j * (v (D.pos a X j) * g (y - D.pos a X j))) - heat 1 v y| ≤ η := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨C₁, hC₁, hlow⟩ := hD.exists_low hϑ
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  obtain ⟨C₂, a₀, hC₂, ha₀, -, hhigh⟩ := Cut.high_frequency (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W hϑ hD.θ₀_pos hD.θ₀_lt K 0
  have l1 : Tendsto (fun a => |U| * (C₁ * (D.t a + a⁻¹ * D.r a))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_nhdsWithin_iff.1 hD.tendsto_t).1.add (hD.tendsto_r 1)
    simpa using (h1.const_mul C₁).const_mul |U|
  have l2 : Tendsto (fun a : ℝ => C₂ * |m| * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_power_exp 0 0 (c := D.θ₀ ^ 2 / 2) (by have := hD.θ₀_pos; positivity)).const_mul (C₂ * |m|)
    simpa [div_div] using h1
  filter_upwards [hlow, hsc, eventually_small ha₀, l1.eventually_le_const (half_pos hη), l2.eventually_le_const (half_pos hη)]
    with a h1 ⟨ha, ha1, _, _, hw, hXa⟩ h2 h3 h4 X hX ν θ v hv hm hU y
  obtain ⟨hc, hb⟩ := h1 X hX
  have hvc : Continuous v := (hv.hasBand.contDiff (n := 0)).continuous
  have h5 := hhigh a ha h2.2 ν θ v hv (D.wt (D.t a)) X hw (hXa X hX) 0 le_rfl y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h5
  have h6 : C₂ * ν.real univ * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) ≤ η / 2 := by
    refine le_trans ?_ h4; gcongr; exact hm.trans (le_abs_self m)
  have hU0 : 0 ≤ |U| := abs_nonneg _
  have hvU (x : E d) : |v x| ≤ |U| := (hU x).trans (le_abs_self U)
  set δ := C₁ * (D.t a + a⁻¹ * D.r a) with hδ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hb 0)
  have i1 : Integrable (fun w => v (y + √1 • w)) (stdGaussian (E d)) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) |U| (ae_of_all _ fun x => hvU _)
  have i2 : Integrable (fun w => v (y + √1 • w) * D.Tμ ϑ a X (y + √1 • w)) (stdGaussian (E d)) := by
    refine i1.mul_bdd (c := 1 + δ) (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    have h7 := hb (y + √1 • x)
    rw [Real.norm_eq_abs]
    calc _ = |(D.Tμ ϑ a X (y + √1 • x) - 1) + 1| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have h8 : |heat 1 (fun z => v z * D.Tμ ϑ a X z) y - heat 1 v y| ≤ |U| * δ := by
    rw [heat, heat, ← integral_sub i2 i1]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := stdGaussian (E d)) (C := |U| * δ) (ae_of_all _ fun x => ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs, ← mul_sub_one, abs_mul]
    exact mul_le_mul (hvU _) (hb _) (abs_nonneg _) hU0
  have h9 : |heat 1 (fun z => v z * D.Tμ ϑ a X z) y - ∑' j, D.mass a j * (v (D.pos a X j) * g (y - D.pos a X j))| ≤ η / 2 := h5.trans h6
  rw [abs_sub_comm] at h9
  calc _ = |((∑' j, D.mass a j * (v (D.pos a X j) * g (y - D.pos a X j))) - heat 1 (fun z => v z * D.Tμ ϑ a X z) y) +
        (heat 1 (fun z => v z * D.Tμ ϑ a X z) y - heat 1 v y)| := by rw [sub_add_sub_cancel]
    _ ≤ η / 2 + η / 2 := (abs_add_le _ _).trans (add_le_add h9 (h8.trans h3))
    _ = η := add_halves η

/-! ### the sites at complex points -/

/-- the weights of the array are summable and the omitted sites are far from the real parts -/
theorem Data.OK.summable_weight (hD : D.OK) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ y,
    Summable fun j => D.mass a j * (1 + ‖y - D.pos a X j‖)⁻¹ ^ (d + 1) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  obtain ⟨C, -, h⟩ := Cut.sum_weight_le (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W
  filter_upwards [hsc] with a ⟨ha, ha1, _, _, hw, hXa⟩ X hX y
  exact ((h (D.wt (D.t a)) a X hw ha (hXa X hX) y).2 ha1).1

/-- the omitted part of the extension is small on `|z| ≤ M` -/
theorem Data.OK.omitted_small (hD : D.OK) (U M : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ v : E d → ℝ, (∀ x, |v x| ≤ U) →
    ∀ z : CE d, ‖z‖ ≤ M → ‖sumC (fun j : ↥(D.ret a)ᶜ => D.mass a j) (fun j : ↥(D.ret a)ᶜ => D.pos a X j) v z‖ ≤ η := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  obtain ⟨C, c, hC, hc, h⟩ := Cut.omitted_sites (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W 0
  have hR : Tendsto (fun a => D.R a - M) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_inv_nhdsGT_zero.const_mul_atTop hD.B₀_pos)
  have l1 : Tendsto (fun a => Real.exp (M ^ 2 / 2) * (|U| * (C * Real.exp (-(c * (D.R a - M) ^ 2))))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun a => Real.exp (-(c * (D.R a - M) ^ 2))) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (((tendsto_pow_atTop two_ne_zero).comp hR).const_mul_atTop hc)
    simpa using ((h1.const_mul C).const_mul |U|).const_mul (Real.exp (M ^ 2 / 2))
  filter_upwards [hsc, hD.summable_weight, hR.eventually_ge_atTop 0, l1.eventually_le_const hη] with a ⟨ha, ha1, _, _, hw, hXa⟩ hs h2 h3 X hX v hv z hz
  have hM : 0 ≤ M := (norm_nonneg z).trans hz
  have h4 (j) (hj : j ∈ (D.ret a)ᶜ) : D.R a - M ≤ ‖reC z - D.pos a X j‖ := by
    obtain ⟨i, hi⟩ : ∃ i, D.R a < |D.pos0 a j i| := by
      by_contra! h5; exact hj h5
    have h5 : |D.pos0 a j i| ≤ ‖D.pos0 a j‖ := PiLp.norm_apply_le (D.pos0 a j) i
    have h6 : D.pos a X j = D.pos0 a j := by rw [Data.pos, hX.2 j hj, add_zero]
    have h7 := norm_sub_norm_le (D.pos0 a j) (reC z)
    have h8 := (Strip.norm_reC_le z).trans hz
    rw [h6, norm_sub_rev]; linarith
  have h5 := (h (D.wt (D.t a)) a X hw ha ha1 (hXa X hX) (D.ret a)ᶜ v |U| (D.R a - M) (reC z) (fun x => (hv x).trans (le_abs_self U)) h2 h4 0 le_rfl)
  have hg (x : E d) : ‖iteratedFDeriv ℝ 0 g x‖ = g x := by rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (g_pos x).le]
  simp only [hg] at h5
  have h6 : (∑' j : ↥(D.ret a)ᶜ, D.mass a j * (|v (D.pos a X j)| * g (reC z - D.pos a X j))) ≤ |U| * (C * Real.exp (-(c * (D.R a - M) ^ 2))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h5.2.1 (abs_nonneg U))
    rw [← tsum_mul_left]
    have h7 (j : ↥(D.ret a)ᶜ) : D.mass a j * (|v (D.pos a X j)| * g (reC z - D.pos a X j)) ≤ |U| * (D.mass a j * g (reC z - D.pos a X j)) := by
      have h8 := mul_nonneg (hD.mass_nonneg ha.le j) (g_pos (reC z - D.pos a X j)).le
      calc _ = |v (D.pos a X j)| * (D.mass a j * g (reC z - D.pos a X j)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((hv _).trans (le_abs_self U)) h8
    have s1 := h5.1.mul_left |U|
    exact Summable.tsum_le_tsum h7 (.of_nonneg_of_le (fun j => mul_nonneg (hD.mass_nonneg ha.le j) (mul_nonneg (abs_nonneg _) (g_pos _).le)) h7 s1) s1
  have s2 : Summable fun j : ↥(D.ret a)ᶜ => D.mass a j * (1 + ‖reC z - D.pos a X j‖)⁻¹ ^ (d + 1) := (hs X hX (reC z)).comp_injective Subtype.val_injective
  refine (Cut.norm_sumC_le (m := fun j : ↥(D.ret a)ᶜ => D.mass a j) (fun j => hD.mass_nonneg ha.le j) z s2 hv).trans (le_trans ?_ h3)
  have h9 : ‖imC z‖ ≤ M := (Strip.norm_imC_le z).trans hz
  exact mul_le_mul (Real.exp_le_exp.2 (by gcongr)) h6 (tsum_nonneg fun j => mul_nonneg (hD.mass_nonneg ha.le j) (mul_nonneg (abs_nonneg _) (g_pos _).le)) (Real.exp_pos _).le

/-- the extensions of `ρ_X` and `ρ_R` -/
theorem Data.OK.entire_sums (hD : D.OK) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    IsEntireExt (D.ρ a X) (sumC (D.mass a) (D.pos a X) D.u) ∧ IsEntireExt (D.ρR a X) (sumC (fun j : D.ret a => D.mass a j) (fun j : D.ret a => D.pos a X j) D.u) := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨-, -, ⟨U, hU⟩, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  have : Countable (Fin N × D.𝓛) := inferInstance
  filter_upwards [hD.summable_weight, self_mem_nhdsWithin] with a h (ha : 0 < a) X hX
  have h1 := h X hX 0
  simp only [zero_sub, norm_neg] at h1
  exact ⟨Cut.isEntireExt_sumC (fun j => hD.mass_nonneg ha.le j) h1 hU,
    Cut.isEntireExt_sumC (fun j => hD.mass_nonneg ha.le j) (h1.comp_injective Subtype.val_injective) hU⟩

/-- **l. 7846–7848**: `ρ_X` and `ρ_R` converge to `H u` on every bounded complex set -/
theorem complex_sums (hF : Full D ϑ χ) {ℋ : CE d → ℂ} (hℋ : IsEntireExt (heat 1 D.u) ℋ) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∃ Φ ΦR : CE d → ℂ, IsEntireExt (D.ρ a X) Φ ∧ IsEntireExt (D.ρR a X) ΦR ∧
      ∀ z, ‖z‖ ≤ M → ‖Φ z - ℋ z‖ ≤ η ∧ ‖ΦR z - ℋ z‖ ≤ η := by
  have hD := hF.ok
  obtain ⟨cu, -, ⟨U, hU⟩, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  obtain ⟨-, ν, θ, K, h2, h3, h4, h5, h6⟩ := hD.factor
  have hK : ν (Metric.closedBall 0 |K|)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall (le_abs_self K))) h5
  have hband : HasBand |K| (ν.real univ) D.u := FactorRep.hasBand ⟨h2, h3, h4, abs_nonneg K, hK, h6⟩
  have e1 : ℋ = heatC D.u := eq_of_eq_toC hℋ.1 (Strip.differentiable_heatC cu hU) fun x => by rw [hℋ.2, Strip.heatC_toC]
  have hη' : 0 < η / (4 * Real.exp (M ^ 2 / 2)) := by positivity
  filter_upwards [hD.entire_sums, hD.summable_weight, hD.exists_real_limit hF.symϑ (|K| + M) (ν.real univ) U hη', hD.omitted_small U M (half_pos hη),
    self_mem_nhdsWithin] with a he hs hr ho (ha : 0 < a) X hX
  refine ⟨_, _, (he X hX).1, (he X hX).2, fun z hz => ?_⟩
  have hm : ∀ j, 0 ≤ D.mass a j := hD.mass_nonneg ha.le
  obtain ⟨⟨ν₁, θ₁, k1, k2⟩, ν₂, θ₂, k3, k4⟩ := exists_modulated hband (abs_nonneg K) measureReal_nonneg ((Strip.norm_imC_le z).trans hz)
  have hU' (f : ℝ → ℝ) (hf : ∀ t, |f t| ≤ 1) (x : E d) : |D.u x * f ⟪imC z, x⟫| ≤ U := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hU x)
  have h7 := Cut.norm_sumC_sub_heatC_le hm (hs X hX) cu hU z
    (hr X hX ν₁ θ₁ _ k1 k2 (hU' _ Real.abs_cos_le_one) (reC z)) (hr X hX ν₂ θ₂ _ k3 k4 (hU' _ Real.abs_sin_le_one) (reC z))
  have h8 : ‖sumC (D.mass a) (D.pos a X) D.u z - ℋ z‖ ≤ η / 2 := by
    rw [e1]
    refine h7.trans ?_
    have h9 : ‖imC z‖ ≤ M := (Strip.norm_imC_le z).trans hz
    calc _ ≤ Real.exp (M ^ 2 / 2) * (2 * (η / (4 * Real.exp (M ^ 2 / 2)))) := by gcongr
      _ = η / 2 := by field_simp; norm_num
  have h9 := Cut.sumC_eq_add (u := D.u) hm z (hs X hX (reC z)) hU (D.ret a)
  refine ⟨h8.trans (by linarith), ?_⟩
  have h10 : sumC (fun j : D.ret a => D.mass a j) (fun j : D.ret a => D.pos a X j) D.u z - ℋ z = (sumC (D.mass a) (D.pos a X) D.u z - ℋ z) -
      sumC (fun j : ↥(D.ret a)ᶜ => D.mass a j) (fun j : ↥(D.ret a)ᶜ => D.pos a X j) D.u z := by rw [h9]; ring
  rw [h10]
  exact (norm_sub_le _ _).trans (by linarith [ho X hX D.u hU z hz])

end SGF.Arr

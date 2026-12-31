module

public import SinkhornGradientFlow.Independent.StartMehler

/-! # The gain of integrability of `M_ρ` (lines 17165 to 17178) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

/-- the pointwise bound from the kernel -/
lemma norm_mehler_le_kernel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ}
    (r0 : 0 ≤ ρ) (r1 : ρ < 1) {h : ℝ → E} (hh : MemLp h 2 (gaussianReal 0 1)) (u : ℝ) :
    ‖mehler ρ h u‖ ≤ √((√(1 - ρ ^ 4))⁻¹ * Real.exp (ρ ^ 2 * u ^ 2 / (1 + ρ ^ 2)))
      * √(∫ x, ‖h x‖ ^ 2 ∂gaussianReal 0 1) := by
  have r : ρ ^ 2 < 1 := pow_lt_one₀ r0 r1 two_ne_zero
  have e := (mehler_kernel (F := E) ⟨r0, r1⟩).1 h u
  have s := (mehler_kernel (F := ℝ) ⟨r0, r1⟩).2 u
  change _ = ∫ x, gk ρ u x • h x ∂gaussianReal 0 1 at e
  change ∫ x, gk ρ u x ^ 2 ∂gaussianReal 0 1 = _ at s
  rw [e, ← s]
  have m : AEStronglyMeasurable (fun x => gk ρ u x) (gaussianReal 0 1) := (continuous_gk ρ u).aestronglyMeasurable
  have k2 : MemLp (fun x => gk ρ u x) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq m]
    refine Integrable.of_integral_ne_zero ?_
    rw [s]
    have : 0 < 1 - ρ ^ 4 := by
      have := pow_lt_one₀ r0 r1 (by norm_num : (4 : ℕ) ≠ 0)
      linarith
    exact (mul_pos (inv_pos.2 (Real.sqrt_pos.2 this)) (Real.exp_pos _)).ne'
  have hn : MemLp (fun x => ‖h x‖) 2 (gaussianReal 0 1) := hh.norm
  have H := integral_mul_norm_le_Lp_mul_Lq (μ := gaussianReal 0 1) (f := fun x => gk ρ u x) (g := fun x => ‖h x‖)
    Real.HolderConjugate.two_two (by simpa using k2) (by simpa using hn)
  simp only [norm_norm] at H
  refine (norm_integral_le_integral_norm _).trans ?_
  have e1 : (fun x => ‖gk ρ u x • h x‖) = fun x => ‖gk ρ u x‖ * ‖h x‖ := funext fun x => norm_smul _ _
  rw [e1]
  refine H.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- the weight is in `L^40` -/
lemma memLp_kernelWeight {ρ : ℝ} (h : ρ ^ 2 < 1 / 39) :
    MemLp (fun u : ℝ => Real.exp (ρ ^ 2 * u ^ 2 / (2 * (1 + ρ ^ 2)))) 40 (gaussianReal 0 1) := by
  have m : AEStronglyMeasurable (fun u : ℝ => Real.exp (ρ ^ 2 * u ^ 2 / (2 * (1 + ρ ^ 2)))) (gaussianReal 0 1) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine (integrable_norm_rpow_iff m (by norm_num) (by norm_num)).1 ?_
  set b : ℝ := 1 / 2 - 20 * ρ ^ 2 / (1 + ρ ^ 2) with hb
  have p : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  have b0 : 0 < b := by
    rw [hb, sub_pos, div_lt_iff₀ p]
    linarith
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have i := (integrable_exp_neg_mul_sq b0).const_mul ((√(2 * Real.pi))⁻¹)
  refine i.congr (.of_forall fun x => ?_)
  unfold gaussianPDF
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  unfold gaussianPDFReal
  rw [NNReal.coe_one, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul, mul_left_comm,
    ← Real.exp_add]
  congr 2
  rw [hb]
  have e : (40 : ℝ≥0∞).toReal = 40 := by simp
  rw [e]
  field_simp
  ring

/-- `M_ρ₀` maps `L²(γ)` into `L^40(γ)` -/
lemma eLpNorm_mehler_two_forty {ρ : ℝ} (r0 : 0 ≤ ρ) (r : ρ ^ 2 < 1 / 39) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type) [Fintype ι] (h : ℝ → EuclideanSpace ℝ ι), MemLp h 2 (gaussianReal 0 1) →
      eLpNorm (mehler ρ h) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal C * eLpNorm h 2 (gaussianReal 0 1) := by
  have r1 : ρ < 1 := by
    by_contra c
    have := one_le_pow₀ (n := 2) (not_lt.1 c)
    linarith
  set W : ℝ → ℝ := fun u => Real.exp (ρ ^ 2 * u ^ 2 / (2 * (1 + ρ ^ 2))) with hW
  have mW := memLp_kernelWeight r
  set c : ℝ := √((√(1 - ρ ^ 4))⁻¹) with hc
  have c0 : 0 ≤ c := Real.sqrt_nonneg _
  set w : ℝ := (eLpNorm W 40 (gaussianReal 0 1)).toReal with hw
  refine ⟨c * w, mul_nonneg c0 ENNReal.toReal_nonneg, fun ι _ h hh => ?_⟩
  set n : ℝ := √(∫ x, ‖h x‖ ^ 2 ∂gaussianReal 0 1) with hn
  have n0 : 0 ≤ n := Real.sqrt_nonneg _
  have pt : ∀ u, ‖mehler ρ h u‖ ≤ (c * n) * ‖W u‖ := by
    intro u
    refine (norm_mehler_le_kernel r0 r1 hh u).trans (le_of_eq ?_)
    have e : √((√(1 - ρ ^ 4))⁻¹ * Real.exp (ρ ^ 2 * u ^ 2 / (1 + ρ ^ 2))) = c * W u := by
      rw [Real.sqrt_mul (inv_nonneg.2 (Real.sqrt_nonneg _)), ← Real.exp_half, hc, hW]
      congr 2
      field_simp
    rw [e, Real.norm_of_nonneg (show 0 ≤ W u from (Real.exp_pos _).le), ← hn]
    ring
  have sm : AEStronglyMeasurable (mehler ρ h) (gaussianReal 0 1) := by
    have ae : mehler ρ h = mehler ρ (hh.aestronglyMeasurable.mk h) := funext fun u => by
      have q : ρ ^ 2 < 1 := pow_lt_one₀ r0 r1 two_ne_zero
      rw [mehler_eq_kap q, mehler_eq_kap q]
      exact integral_congr_ae ((kap_absolutelyContinuous q u).ae_eq hh.aestronglyMeasurable.ae_eq_mk)
    rw [ae]
    exact (stronglyMeasurable_mehler' hh.aestronglyMeasurable.stronglyMeasurable_mk).aestronglyMeasurable
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul sm (.of_forall pt) 40).trans (le_of_eq ?_)
  rw [eLpNorm_two_eq hh, ← hn, ← ENNReal.ofReal_toReal mW.eLpNorm_lt_top.ne, ← hw,
    ← ENNReal.ofReal_mul (mul_nonneg c0 n0), ← ENNReal.ofReal_mul (mul_nonneg c0 ENNReal.toReal_nonneg)]
  congr 1
  ring

/-- **l. 17171–17178**: for `ρ ≤ ρ₀ < 1/√39` the operator `M_ρ` maps even centred `L²` functions into `L^40` with norm
`O(ρ²)` -/
theorem mehler_gain (ι : Type) [Fintype ι] {ρ₀ : ℝ} (h0 : 0 < ρ₀) (h1 : ρ₀ < 1 / √39) : ∃ C : ℝ, ∀ ρ ∈ Icc 0 ρ₀,
    ∀ g : ℝ → EuclideanSpace ℝ ι, MemLp g 2 (gaussianReal 0 1) → (∀ u, g (-u) = g u) → ∫ u, g u ∂gaussianReal 0 1 = 0 →
      eLpNorm (mehler ρ g) 40 (gaussianReal 0 1) ≤ ENNReal.ofReal (C * (ρ / ρ₀) ^ 2) * eLpNorm g 2 (gaussianReal 0 1) := by
  have s39 : (0 : ℝ) < √39 := Real.sqrt_pos.2 (by norm_num)
  have r39 : ρ₀ ^ 2 < 1 / 39 := by
    have a := pow_lt_pow_left₀ h1 h0.le two_ne_zero
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 39)] at a
  have r1 : ρ₀ < 1 := by
    refine h1.trans_le ?_
    rw [div_le_one s39]
    exact Real.one_le_sqrt.2 (by norm_num)
  obtain ⟨C, C0, H⟩ := eLpNorm_mehler_two_forty h0.le r39
  refine ⟨C, fun ρ hρ g hg even cen => ?_⟩
  have ρ1 : ρ < 1 := hρ.2.trans_lt r1
  have rρ : ρ ^ 2 < 1 := pow_lt_one₀ hρ.1 ρ1 two_ne_zero
  set h := hg.aestronglyMeasurable.mk g with hh
  have sh : StronglyMeasurable h := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have gh : g =ᵐ[gaussianReal 0 1] h := hg.aestronglyMeasurable.ae_eq_mk
  set k : ℝ → EuclideanSpace ℝ ι := fun u => (2 : ℝ)⁻¹ • (h u + h (-u)) with hk
  have sk : StronglyMeasurable k :=
    (sh.add (sh.comp_measurable measurable_neg)).const_smul (2 : ℝ)⁻¹
  have gk' : g =ᵐ[gaussianReal 0 1] k := by
    have r := measurePreserving_neg_gauss.quasiMeasurePreserving.ae gh
    filter_upwards [gh, r] with u a b
    change g u = (2 : ℝ)⁻¹ • (h u + h (-u))
    rw [← a, ← b, even, ← two_smul ℝ (g u), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have kk : ∀ u, k (-u) = k u := fun u => by
    change (2 : ℝ)⁻¹ • (h (-u) + h (- -u)) = (2 : ℝ)⁻¹ • (h u + h (-u))
    rw [neg_neg, add_comm]
  have hk2 : MemLp k 2 (gaussianReal 0 1) := hg.ae_eq gk'
  have kc : ∫ u, k u ∂gaussianReal 0 1 = 0 := by
    rw [← integral_congr_ae gk']
    exact cen
  have me : mehler ρ g = mehler ρ k := funext fun u => by
    rw [mehler_eq_kap rρ, mehler_eq_kap rρ]
    exact integral_congr_ae ((kap_absolutelyContinuous rρ u).ae_eq gk')
  set s : ℝ := ρ / ρ₀ with hs
  have s0 : 0 ≤ s := div_nonneg hρ.1 h0.le
  have s1 : s ≤ 1 := (div_le_one h0).2 hρ.2
  have prod : ρ₀ * s = ρ := by rw [hs, mul_div_cancel₀ _ h0.ne']
  have semi : mehler ρ k = mehler ρ₀ (mehler s k) := by
    rw [mehler_mehler h0.le r1 s0 s1 sk hk2, prod]
  have L2 : MemLp (mehler s k) 2 (gaussianReal 0 1) := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_mehler_le (pow_le_one₀ s0 s1) sk one_le_two ENNReal.ofNat_ne_top).trans_lt hk2.eLpNorm_lt_top
  have gain : eLpNorm (mehler s k) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (s ^ 2) * eLpNorm k 2 (gaussianReal 0 1) := by
    rcases s1.eq_or_lt with e | e
    · rw [e, mehler_one, one_pow, ENNReal.ofReal_one, one_mul]
    · exact eLpNorm_mehler_even_le s0 e sk hk2 kk kc
  rw [me, semi, eLpNorm_congr_ae gk']
  refine (H ι _ L2).trans ((mul_le_mul_right gain _).trans (le_of_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul C0]

end SGF.StartText

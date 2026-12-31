module

public import SinkhornGradientFlow.Independent.StartHerm
public import SinkhornGradientFlow.Independent.StartPlanA

/-! # The operators `M_ρ` on `L^p(γ)`: contraction, semigroup and the action on even Hermite sums
(lines 17154 to 17178) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `(u, z) ↦ ρu + √(1-ρ²) z` keeps the Gaussian -/
lemma measurePreserving_mehlerMap {ρ : ℝ} (h : ρ ^ 2 ≤ 1) :
    MeasurePreserving (fun w : ℝ × ℝ => ρ * w.1 + √(1 - ρ ^ 2) * w.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) := by
  have m : Measurable fun w : ℝ × ℝ => ρ * w.1 + √(1 - ρ ^ 2) * w.2 := by fun_prop
  refine ⟨m, ?_⟩
  have m1 : Measurable fun w : ℝ × ℝ => (ρ * w.1, √(1 - ρ ^ 2) * w.2) := by fun_prop
  have e : (fun w : ℝ × ℝ => ρ * w.1 + √(1 - ρ ^ 2) * w.2)
      = (fun p : ℝ × ℝ => p.1 + p.2) ∘ fun w => (ρ * w.1, √(1 - ρ ^ 2) * w.2) := rfl
  have p : (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun w => (ρ * w.1, √(1 - ρ ^ 2) * w.2))
      = ((gaussianReal 0 1).map (ρ * ·)).prod ((gaussianReal 0 1).map (√(1 - ρ ^ 2) * ·)) :=
    (Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) (measurable_const_mul ρ)
      (measurable_const_mul (√(1 - ρ ^ 2)))).symm
  have ma : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
  rw [e, ← Measure.map_map ma m1, p]
  change (((gaussianReal 0 1).map (ρ * ·)) ∗ ((gaussianReal 0 1).map (√(1 - ρ ^ 2) * ·))) = _
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · apply NNReal.coe_injective
    change ρ ^ 2 * 1 + √(1 - ρ ^ 2) ^ 2 * 1 = 1
    rw [Real.sq_sqrt (by linarith)]
    ring

lemma stronglyMeasurable_mehler' {ρ : ℝ} {h : ℝ → E} (sm : StronglyMeasurable h) : StronglyMeasurable (mehler ρ h) := by
  have a : StronglyMeasurable fun w : ℝ × ℝ => h (ρ * w.1 + √(1 - ρ ^ 2) * w.2) :=
    sm.comp_measurable (by fun_prop)
  exact a.integral_prod_right'

/-- `M_ρ` is a contraction of `L^p(γ)` -/
lemma eLpNorm_mehler_le {ρ : ℝ} (r : ρ ^ 2 ≤ 1) {h : ℝ → E} (sm : StronglyMeasurable h) {p : ℝ≥0∞} (p1 : 1 ≤ p)
    (pt : p ≠ ⊤) : eLpNorm (mehler ρ h) p (gaussianReal 0 1) ≤ eLpNorm h p (gaussianReal 0 1) := by
  have p0 : p ≠ 0 := (zero_lt_one.trans_le p1).ne'
  have q0 : 0 < p.toReal := ENNReal.toReal_pos p0 pt
  set F : ℝ × ℝ → E := fun w => h (ρ * w.1 + √(1 - ρ ^ 2) * w.2) with hF
  have sF : StronglyMeasurable F := sm.comp_measurable (by fun_prop)
  have mM := (stronglyMeasurable_mehler' (ρ := ρ) sm).aestronglyMeasurable (μ := gaussianReal 0 1)
  have row : ∀ u, ‖mehler ρ h u‖ₑ ^ p.toReal ≤ ∫⁻ z, ‖F (u, z)‖ₑ ^ p.toReal ∂gaussianReal 0 1 := by
    intro u
    have m : AEStronglyMeasurable (fun z => F (u, z)) (gaussianReal 0 1) :=
      (sF.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    have a : ‖mehler ρ h u‖ₑ ≤ eLpNorm (fun z => F (u, z)) 1 (gaussianReal 0 1) := by
      rw [eLpNorm_one_eq_lintegral_enorm m]
      exact enorm_integral_le_lintegral_enorm _
    have b := a.trans (eLpNorm_le_eLpNorm_of_exponent_le (μ := gaussianReal 0 1) (f := fun z => F (u, z)) p1)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 pt m] at b
    have c := ENNReal.rpow_le_rpow b q0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel q0.ne', ENNReal.rpow_one] at c
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 pt mM,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 pt sm.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine (lintegral_mono row).trans (le_of_eq ?_)
  have mG : Measurable fun x => ‖h x‖ₑ ^ p.toReal := sm.enorm.pow_const _
  have mP := measurePreserving_mehlerMap r
  have mF : Measurable fun w : ℝ × ℝ => ‖F w‖ₑ ^ p.toReal := sF.enorm.pow_const _
  rw [← lintegral_prod (fun w => ‖F w‖ₑ ^ p.toReal) mF.aemeasurable]
  conv_rhs => rw [← mP.map_eq]
  rw [lintegral_map mG mP.measurable]

lemma mehler_one (h : ℝ → E) : mehler 1 h = h := by
  funext u
  unfold mehler
  rw [one_pow, sub_self, Real.sqrt_zero]
  simp only [one_mul, zero_mul, add_zero, integral_const, probReal_univ, one_smul]

/-- a function of `L²(γ)` is integrable for every `N(ρu, 1-ρ²)` -/
lemma integrable_kap_of_memLp {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1) {h : ℝ → E} (hh : MemLp h 2 (gaussianReal 0 1))
    (u : ℝ) : Integrable h (kap ρ u) := by
  have r : ρ ^ 2 < 1 := pow_lt_one₀ r0 r1 two_ne_zero
  have m : AEStronglyMeasurable (fun x => gk ρ u x) (gaussianReal 0 1) := (continuous_gk ρ u).aestronglyMeasurable
  have k2 : MemLp (fun x => gk ρ u x) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq m]
    refine Integrable.of_integral_ne_zero ?_
    have e := (mehler_kernel (F := ℝ) ⟨r0, r1⟩).2 u
    change ∫ x, gk ρ u x ^ 2 ∂gaussianReal 0 1 = _ at e
    rw [e]
    have : 0 < 1 - ρ ^ 4 := by
      have := pow_lt_one₀ r0 r1 (by norm_num : (4 : ℕ) ≠ 0)
      linarith
    exact (mul_pos (inv_pos.2 (Real.sqrt_pos.2 this)) (Real.exp_pos _)).ne'
  unfold kap
  rw [← gauss_withDensity r u, integrable_withDensity_iff_integrable_smul' (continuous_gk ρ u).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have i : Integrable (fun x => gk ρ u x • h x) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (MemLp.smul (p := 2) (q := 2) (r := 1) k2 hh)
  refine i.congr (.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gk_pos r u x).le]

lemma integrable_mehlerRow {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ < 1) {h : ℝ → E} (hh : MemLp h 2 (gaussianReal 0 1)) (u : ℝ) :
    Integrable (fun z => h (ρ * u + √(1 - ρ ^ 2) * z)) (gaussianReal 0 1) := by
  have r : ρ ^ 2 < 1 := pow_lt_one₀ r0 r1 two_ne_zero
  have i := integrable_kap_of_memLp r0 r1 hh u
  rw [← kap_eq_map r.le] at i
  exact i.comp_measurable (by fun_prop)

/-- the semigroup law -/
lemma mehler_mehler {a s : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) (s0 : 0 ≤ s) (s1 : s ≤ 1) {h : ℝ → E}
    (sm : StronglyMeasurable h) (hh : MemLp h 2 (gaussianReal 0 1)) : mehler a (mehler s h) = mehler (a * s) h := by
  funext u
  have as0 : 0 ≤ a * s := mul_nonneg a0 s0
  have as1 : a * s < 1 := (mul_le_of_le_one_right a0 s1).trans_lt a1
  have ra : a ^ 2 < 1 := pow_lt_one₀ a0 a1 two_ne_zero
  have rs : s ^ 2 ≤ 1 := pow_le_one₀ s0 s1
  have ras : (a * s) ^ 2 < 1 := pow_lt_one₀ as0 as1 two_ne_zero
  have pa := one_sub_sq_pos ra
  set μ : Measure ℝ := kap a u with hμ
  set Φ : ℝ × ℝ → ℝ := fun w => s * w.1 + √(1 - s ^ 2) * w.2 with hΦ
  have mΦ : Measurable Φ := by
    rw [hΦ]
    fun_prop
  have law : (μ.prod (gaussianReal 0 1)).map Φ = kap (a * s) u := by
    have e : Φ = (fun p : ℝ × ℝ => p.1 + p.2) ∘ fun w => (s * w.1, √(1 - s ^ 2) * w.2) := rfl
    have p : ((μ.prod (gaussianReal 0 1)).map fun w => (s * w.1, √(1 - s ^ 2) * w.2))
        = (μ.map (s * ·)).prod ((gaussianReal 0 1).map (√(1 - s ^ 2) * ·)) :=
      (Measure.map_prod_map μ (gaussianReal 0 1) (measurable_const_mul s) (measurable_const_mul (√(1 - s ^ 2)))).symm
    have ma : Measurable fun p : ℝ × ℝ => p.1 + p.2 := by fun_prop
    have mb : Measurable fun w : ℝ × ℝ => (s * w.1, √(1 - s ^ 2) * w.2) := by fun_prop
    rw [e, ← Measure.map_map ma mb, p]
    change ((μ.map (s * ·)) ∗ ((gaussianReal 0 1).map (√(1 - s ^ 2) * ·))) = _
    rw [hμ]
    unfold kap
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
    congr 1
    · ring
    · apply NNReal.coe_injective
      rw [coe_vsq ras.le]
      change s ^ 2 * (vsq a : ℝ) + √(1 - s ^ 2) ^ 2 * 1 = _
      rw [coe_vsq ra.le, Real.sq_sqrt (by linarith)]
      ring
  have ih : Integrable h ((μ.prod (gaussianReal 0 1)).map Φ) := by
    rw [law]
    exact integrable_kap_of_memLp as0 as1 hh u
  have iΦ : Integrable (fun w => h (Φ w)) (μ.prod (gaussianReal 0 1)) := ih.comp_measurable mΦ
  rw [mehler_eq_kap ra, mehler_eq_kap ras, ← law, integral_map mΦ.aemeasurable sm.aestronglyMeasurable,
    integral_prod _ iΦ]
  rfl

/-! ### the action on even Hermite sums -/

variable {ι : Type} [Fintype ι]

lemma mehler_He {s : ℝ} (s0 : -1 ≤ s) (s1 : s ≤ 1) (j : ℕ) (u : ℝ) : mehler s (He j) u = s ^ j * He j u :=
  (mehler_hermite ⟨s0, s1⟩).2 j u

lemma integrable_He_row (j : ℕ) (a b : ℝ) : Integrable (fun z => He j (a + b * z)) (gaussianReal 0 1) := by
  have h := integrable_poly ((hermite j).map (algebraMap ℤ ℝ)) a b 0 1
  exact h.congr (.of_forall fun x => (He_eq_eval j _).symm)

lemma hermSum_eq (N : ℕ) (a : ℕ → E) (u : ℝ) : hermSum N a u = ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • a j := rfl

lemma continuous_hermSum (N : ℕ) (a : ℕ → E) : Continuous (hermSum N a) := by
  have e : hermSum N a = fun u => ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • a j := funext (hermSum_eq N a)
  rw [e]
  exact continuous_finsetSum _ fun j _ => (continuous_He _).smul continuous_const

lemma memLp_hermSum (N : ℕ) (a : ℕ → E) (q : ℝ≥0∞) (qt : q ≠ ⊤) : MemLp (hermSum N a) q (gaussianReal 0 1) := by
  have e : hermSum N a = fun u => ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • a j := funext (hermSum_eq N a)
  rw [e]
  refine memLp_finsetSum _ fun j _ => ?_
  exact MemLp.smul (p := q) (q := ⊤) (memLp_He (2 * j) q qt) (memLp_const (a j))

lemma mehler_hermSum {s : ℝ} (s0 : -1 ≤ s) (s1 : s ≤ 1) (N : ℕ) (a : ℕ → E) :
    mehler s (hermSum N a) = hermSum N fun j => s ^ (2 * j) • a j := by
  funext u
  change ∫ z, ∑ j ∈ Finset.Icc 1 N, He (2 * j) (s * u + √(1 - s ^ 2) * z) • a j ∂gaussianReal 0 1
    = ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • s ^ (2 * j) • a j
  rw [integral_finsetSum _ fun j _ => (integrable_He_row _ _ _).smul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_const]
  have m : ∫ z, He (2 * j) (s * u + √(1 - s ^ 2) * z) ∂gaussianReal 0 1 = s ^ (2 * j) * He (2 * j) u :=
    mehler_He s0 s1 (2 * j) u
  rw [m, smul_smul, mul_comm]

/-- the `L²(γ)` norm of an even Hermite sum -/
lemma integral_norm_sq_hermSum (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) :
    ∫ u, ‖hermSum N a u‖ ^ 2 ∂gaussianReal 0 1 = ∑ j ∈ Finset.Icc 1 N, ((2 * j) ! : ℝ) * ‖a j‖ ^ 2 := by
  have i : ∀ j k : ℕ, Integrable (fun u => He (2 * j) u * He (2 * k) u * ⟪a j, a k⟫) (gaussianReal 0 1) :=
    fun j k => ((memLp_He (2 * j) 2 ENNReal.ofNat_ne_top).integrable_mul
      (memLp_He (2 * k) 2 ENNReal.ofNat_ne_top)).mul_const _
  have e : (fun u => ‖hermSum N a u‖ ^ 2) = fun u => ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
      He (2 * j) u * He (2 * k) u * ⟪a j, a k⟫ := funext fun u => by
    rw [← real_inner_self_eq_norm_sq, hermSum_eq, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [e, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i j k]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => i j k, Finset.sum_eq_single j]
  · rw [integral_mul_const, integral_He_mul, ite_eq_left rfl, real_inner_self_eq_norm_sq]
  · intro k _ hk
    rw [integral_mul_const, integral_He_mul, ite_eq_right (by omega), zero_mul]
  · exact fun h => absurd hj h

lemma eLpNorm_two_eq {h : ℝ → EuclideanSpace ℝ ι} (hh : MemLp h 2 (gaussianReal 0 1)) :
    eLpNorm h 2 (gaussianReal 0 1) = ENNReal.ofReal (√(∫ u, ‖h u‖ ^ 2 ∂gaussianReal 0 1)) := by
  rw [hh.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

/-- `M_s` gains `s²` on even Hermite sums -/
lemma eLpNorm_mehler_hermSum_le {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) :
    eLpNorm (mehler s (hermSum N a)) 2 (gaussianReal 0 1)
      ≤ ENNReal.ofReal (s ^ 2) * eLpNorm (hermSum N a) 2 (gaussianReal 0 1) := by
  rw [mehler_hermSum (by linarith) s1, eLpNorm_two_eq (memLp_hermSum _ _ _ ENNReal.ofNat_ne_top),
    eLpNorm_two_eq (memLp_hermSum _ _ _ ENNReal.ofNat_ne_top), ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : s ^ 2 = √((s ^ 2) ^ 2) := (Real.sqrt_sq (sq_nonneg s)).symm
  conv_rhs => rw [e, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [integral_norm_sq_hermSum, integral_norm_sq_hermSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have j1 := (Finset.mem_Icc.1 hj).1
  have p : s ^ (2 * j) ≤ s ^ 2 := pow_le_pow_of_le_one s0 s1 (by omega)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg s0 _), mul_pow]
  have q := pow_le_pow_left₀ (pow_nonneg s0 _) p 2
  have r := mul_le_mul_of_nonneg_right q (sq_nonneg ‖a j‖)
  have t := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) (2 * j) !)
  linear_combination t

/-- **`‖M_s g‖₂ ≤ s² ‖g‖₂`** on even centred functions -/
lemma eLpNorm_mehler_even_le {s : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) {g : ℝ → EuclideanSpace ℝ ι} (sm : StronglyMeasurable g)
    (hg : MemLp g 2 (gaussianReal 0 1)) (even : ∀ u, g (-u) = g u) (cen : ∫ u, g u ∂gaussianReal 0 1 = 0) :
    eLpNorm (mehler s g) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal (s ^ 2) * eLpNorm g 2 (gaussianReal 0 1) := by
  have key : ∀ η : ℝ, 0 < η → eLpNorm (mehler s g) 2 (gaussianReal 0 1)
      ≤ ENNReal.ofReal (s ^ 2) * eLpNorm g 2 (gaussianReal 0 1) + ENNReal.ofReal (2 * η) := by
    intro η η0
    obtain ⟨N, a, ha⟩ := (polynomial_dense g (.inl rfl) hg η0).2 even cen
    set P := hermSum N a with hP
    have cP : Continuous P := continuous_hermSum N a
    have mP : MemLp P 2 (gaussianReal 0 1) := memLp_hermSum N a 2 ENNReal.ofNat_ne_top
    have e : mehler s g = fun u => mehler s (fun x => g x - P x) u + mehler s P u := funext fun u => by
      have i1 := integrable_mehlerRow s0 s1 hg u
      have i2 := integrable_mehlerRow s0 s1 mP u
      unfold mehler
      rw [integral_sub i1 i2, sub_add_cancel]
    have d : eLpNorm (mehler s fun x => g x - P x) 2 (gaussianReal 0 1) ≤ ENNReal.ofReal η :=
      (eLpNorm_mehler_le (pow_le_one₀ s0 s1.le) (sm.sub cP.stronglyMeasurable) one_le_two
        ENNReal.ofNat_ne_top).trans ha
    have PP : eLpNorm P 2 (gaussianReal 0 1) ≤ eLpNorm g 2 (gaussianReal 0 1) + ENNReal.ofReal η := by
      have e : P = g + fun x => -(g x - P x) := funext fun x => by
        rw [Pi.add_apply]
        abel
      conv_lhs => rw [e]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
      have n : (fun x => -(g x - P x)) = -fun x => g x - P x := rfl
      rw [n, eLpNorm_neg]
      exact ha
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans ?_
    refine (add_le_add d ((eLpNorm_mehler_hermSum_le s0 s1.le N a).trans (mul_le_mul_right PP _))).trans ?_
    rw [mul_add, ← add_assoc, add_comm (ENNReal.ofReal η), add_assoc]
    refine add_le_add le_rfl ?_
    have q : ENNReal.ofReal (s ^ 2) * ENNReal.ofReal η ≤ ENNReal.ofReal η := by
      refine mul_le_of_le_one_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ s0 s1.le)
    refine (add_le_add le_rfl q).trans ?_
    rw [← ENNReal.ofReal_add η0.le η0.le, two_mul]
  refine ENNReal.le_of_forall_pos_le_add fun ε ε0 _ => ?_
  have h := key (ε / 2) (by positivity)
  rwa [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal] at h

end SGF.StartText

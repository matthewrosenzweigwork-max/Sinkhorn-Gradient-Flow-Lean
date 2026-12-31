module
public import SinkhornGradientFlow.Nested.PlanGain
import SinkhornGradientFlow.Linear.LogMoment
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-! # The upper bound in the second-order expansion of the gain

Manuscript, l. 5310–5321. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory Asymptotics SGF.Lin
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

namespace Lin
variable {m L : ℝ} {ε : Coeff} {p : PTwo V} {H J : V → V} {ϖ : Measure (V × V)} {a b : V → ℝ}

theorem hasGaussianMoment_of_mem (hm : 0 < m) (hp : p ∈ targetClass ⊤ m L) : HasGaussianMoment p.meas := by
  obtain ⟨U, h1, h2, -, h4⟩ := hp
  exact IsStronglyLogConcave.hasGaussianMoment hm ⟨U, h1.of_le (by exact WithTop.coe_le_coe.2 le_top), h2, h4⟩

/-- the entropy variational inequality without marginal constraints -/
theorem gain_le (hG : HasGaussianMoment p.meas) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J)
    (ma : Measurable a) (mb : Measurable b) {A B : ℝ} (hA : ∀ x, |a x| ≤ A) (hB : ∀ x, |b x| ≤ B) (δ : ℝ) (hϖ : IsCoupling ϖ p.meas p.meas)
    (hK : klDiv ϖ (optimalPlan ε p p) ≠ ⊤) :
    Integrable (fun z : V × V => Real.exp (δ * (planSlope ε H J z - a z.1 - b z.2) + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1))) (optimalPlan ε p p) ∧
    planGain ε p H J δ ϖ - planGain ε p H J δ (optimalPlan ε p p) ≤
      Real.log (∫ z, Real.exp (δ * (planSlope ε H J z - a z.1 - b z.2) + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1)) ∂optimalPlan ε p p) -
        ∫ z, (δ * (planSlope ε H J z - a z.1 - b z.2) + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1)) ∂optimalPlan ε p p := by
  obtain ⟨cD, cE, K, K0, hD, hE⟩ := planSlope_bound ε hH hHc hJ hJc
  have mD := cD.measurable
  have mE := cE.measurable
  have hπ := isCoupling_optimalPlan ε p p
  have := hϖ.isProbabilityMeasure
  obtain ⟨F, hF⟩ : ∃ F : V × V → ℝ, F = fun z => δ * (planSlope ε H J z - a z.1 - b z.2) + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : V × V → ℝ, T = fun z => δ * planSlope ε H J z + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1) := ⟨_, rfl⟩
  have mF : Measurable F := by rw [hF]; fun_prop
  have mT : Measurable T := by rw [hT]; fun_prop
  have bT : ∀ z, |T z| ≤ |δ| * K * (‖z.1‖ + ‖z.2‖) + δ ^ 2 * K := fun z => by
    rw [hT]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hD z) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]; exact mul_le_mul_of_nonneg_left (hE z) (sq_nonneg _)
  have bF : ∀ z, |F z| ≤ |δ| * K * (‖z.1‖ + ‖z.2‖) + (δ ^ 2 * K + |δ| * A + |δ| * B) := fun z => by
    have e : F z = T z - δ * a z.1 - δ * b z.2 := by rw [hF, hT]; ring
    rw [e]
    have h1 : |δ * a z.1| ≤ |δ| * A := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
    have h2 : |δ * b z.2| ≤ |δ| * B := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
    linarith [abs_sub (T z - δ * a z.1) (δ * b z.2), abs_sub (T z) (δ * a z.1), bT z]
  have ie := integrable_exp_of_growth hG hπ mF fun z => (le_abs_self _).trans (bF z)
  have eq {ϖ : Measure (V × V)} (hϖ : IsCoupling ϖ p.meas p.meas) : ∫ z, T z ∂ϖ = ∫ z, F z ∂ϖ + δ * ∫ x, a x ∂p.meas + δ * ∫ x, b x ∂p.meas := by
    have := hϖ.isProbabilityMeasure
    have ia : Integrable a p.meas := Integrable.of_bound ma.aestronglyMeasurable A (ae_of_all _ hA)
    have ib : Integrable b p.meas := Integrable.of_bound mb.aestronglyMeasurable B (ae_of_all _ hB)
    have iF := (memLp_of_growth hG hϖ mF bF).integrable one_le_two
    have ja := (hϖ.integrable_comp_fst ia).const_mul δ
    have jb := (hϖ.integrable_comp_snd ib).const_mul δ
    rw [← hϖ.integral_comp_fst ia.1, ← hϖ.integral_comp_snd ib.1, ← integral_const_mul, ← integral_const_mul, ← integral_add iF ja]
    refine Eq.trans ?_ (integral_add (iF.add ja) jb)
    exact integral_congr_ae (ae_of_all _ fun z => by rw [hF, hT]; ring)
  rw [← hF]
  have ie' : Integrable (fun z => Real.exp (F z)) (optimalPlan ε p p) := ie
  refine ⟨by simpa only [hF] using ie', ?_⟩
  have iF := (memLp_of_growth hG hϖ mF bF).integrable one_le_two
  have dv := toReal_klDiv_tilted_right iF ie' hK
  have k0 : klDiv (optimalPlan ε p p) (optimalPlan ε p p) = 0 := klDiv_self _
  have e1 := eq hϖ
  have e2 := eq hπ
  rw [hT] at e1 e2
  rw [planGain, planGain, k0, e1, e2, ENNReal.toReal_zero]
  have := ENNReal.toReal_nonneg (a := klDiv ϖ ((optimalPlan ε p p).tilted F))
  rw [dv] at this
  have hF' : ∀ z, F z = δ * (planSlope ε H J z - a z.1 - b z.2) + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1) := fun z => by rw [hF]
  simp only [← hF']
  linarith

/-- `D = 𝖯D + a(X) + b(Y)` -/
theorem slope_decomposition (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {D w : V × V → ℝ} (hD : MemLp D 2 (optimalPlan ε p p))
    (hw : MemLp w 2 (optimalPlan ε p p)) (h0 : HasZeroMeans (optimalPlan ε p p) w)
    (ho : ∀ r, MemLp r 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) r → ∫ z, (D z - w z) * r z ∂optimalPlan ε p p = 0) :
    ∃ a b : V → ℝ, MemLp a 2 p.meas ∧ MemLp b 2 p.meas ∧ ∀ᵐ z ∂optimalPlan ε p p, D z = w z + (a z.1 + b z.2) := by
  obtain ⟨a, b, -, -, ha, hb, hr, hz⟩ := exists_projection hm hmL hp hD
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨r, er⟩ : ∃ r : V × V → ℝ, r = fun y => D y - a y.1 - b y.2 := ⟨_, rfl⟩
  rw [← er] at hr hz
  have hd : MemLp (r - w) 2 (optimalPlan ε p p) := hr.sub hw
  have hdz : HasZeroMeans (optimalPlan ε p p) (r - w) := by
    constructor
    · simpa using (condExp_sub (hr.integrable one_le_two) (hw.integrable one_le_two) _).trans (hz.1.sub h0.1)
    · simpa using (condExp_sub (hr.integrable one_le_two) (hw.integrable one_le_two) _).trans (hz.2.sub h0.2)
  have o1 := ho _ hd hdz
  have o2 := HasZeroMeans.orthogonal_sum hdz hd ha hb
  have i1 : Integrable (fun z => (D z - w z) * (r - w) z) (optimalPlan ε p p) := (hD.sub hw).integrable_mul hd
  have i2 : Integrable (fun z : V × V => (a z.1 + b z.2) * (r - w) z) (optimalPlan ε p p) := (memLp_sum ε ha hb).integrable_mul hd
  have e : ∫ z, (r - w) z ^ 2 ∂optimalPlan ε p p = 0 := by
    rw [← sub_eq_zero.2 (o1.trans o2.symm), ← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [er, Pi.sub_apply]; ring)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hd.integrable_sq).1 e] with z hz
  have h1 : (r - w) z ^ 2 = 0 := hz
  have h2 : r z - w z = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
  rw [er] at h2
  linarith

theorem variance_eq_integral {π : Measure (V × V)} [IsProbabilityMeasure π] {F : V × V → ℝ} (hF : MemLp F 2 π) :
    variance F π = ∫ z, F z ^ 2 ∂π - (∫ z, F z ∂π) ^ 2 := by
  rw [variance_eq_sub hF]; rfl

/-- the variance of `w + a(X) + b(Y)` -/
theorem variance_add_sum {w : V × V → ℝ} (hw : MemLp w 2 (optimalPlan ε p p)) (h0 : HasZeroMeans (optimalPlan ε p p) w) (ha : MemLp a 2 p.meas) (hb : MemLp b 2 p.meas) :
    variance (fun z : V × V => w z + (a z.1 + b z.2)) (optimalPlan ε p p) = ∫ z, w z ^ 2 ∂optimalPlan ε p p + variance (fun z : V × V => a z.1 + b z.2) (optimalPlan ε p p) := by
  have hs := memLp_sum ε ha hb
  have w0 : ∫ z, w z ∂optimalPlan ε p p = 0 := by
    have := (HasZeroMeans.orthogonal h0 hw (memLp_const (1 : ℝ)) (memLp_const (1 : ℝ))).1
    simpa using this
  have ws := HasZeroMeans.orthogonal_sum h0 hw ha hb
  have i1 := hw.integrable_sq
  have i2 := hs.integrable_sq
  have i3 : Integrable (fun z : V × V => (a z.1 + b z.2) * w z) (optimalPlan ε p p) := hs.integrable_mul hw
  rw [variance_eq_integral (F := fun z : V × V => w z + (a z.1 + b z.2)) (hw.add hs), variance_eq_integral hs]
  have e1 : ∫ z : V × V, w z + (a z.1 + b z.2) ∂optimalPlan ε p p = ∫ z : V × V, a z.1 + b z.2 ∂optimalPlan ε p p := by
    rw [integral_add (hw.integrable one_le_two) (hs.integrable one_le_two), w0, zero_add]
  have e2 : ∫ z : V × V, (w z + (a z.1 + b z.2)) ^ 2 ∂optimalPlan ε p p = ∫ z, w z ^ 2 ∂optimalPlan ε p p + ∫ z : V × V, (a z.1 + b z.2) ^ 2 ∂optimalPlan ε p p := by
    have k : Integrable (fun z : V × V => w z ^ 2 + 2 * ((a z.1 + b z.2) * w z)) (optimalPlan ε p p) := i1.add (i3.const_mul 2)
    have : ∫ z : V × V, (w z ^ 2 + 2 * ((a z.1 + b z.2) * w z)) ∂optimalPlan ε p p = ∫ z, w z ^ 2 ∂optimalPlan ε p p := by
      rw [integral_add i1 (i3.const_mul 2), integral_const_mul, ws, mul_zero, add_zero]
    rw [← this, ← integral_add k i2]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e1, e2, add_sub_assoc]

/-- bounded functions approximate a function in `L²(p)` -/
theorem exists_bounded_approx (ha : MemLp a 2 p.meas) {η : ℝ} (hη : 0 < η) :
    ∃ a' : V → ℝ, Measurable a' ∧ (∃ C, ∀ x, |a' x| ≤ C) ∧ MemLp a' 2 p.meas ∧ ∫ x, (a x - a' x) ^ 2 ∂p.meas < η := by
  obtain ⟨g, hg, hg2⟩ := ha.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) (ε := ENNReal.ofReal (√η)) (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hη)).ne'
  refine ⟨g, g.measurable, g.exists_forall_norm_le, hg2, ?_⟩
  have h := (ha.sub hg2).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [h, ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 hη)] at hg
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Pi.sub_apply, Real.norm_eq_abs, sq_abs] at hg
  rw [← one_div, ← Real.sqrt_eq_rpow] at hg
  exact (Real.sqrt_lt_sqrt_iff (integral_nonneg fun _ => sq_nonneg _)).1 hg

end Lin

/-- the upper bound in (planexpand), l. 5310–5321. The first clause holds for every
coupling, in particular for `π_δ`; the last one is the minimization over `a, b` with `w = 𝖯D` -/
theorem plan_expansion_upper (ε : Coeff) {p : PTwo V} {m L : ℝ} (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {H J : V → V}
    (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) :
    (∀ a b : V → ℝ, Measurable a → Measurable b → (∃ C, ∀ x, |a x| ≤ C) → (∃ C, ∀ x, |b x| ≤ C) →
      let D₀ := fun z : V × V => planSlope ε H J z - a z.1 - b z.2
      let F := fun (δ : ℝ) (z : V × V) => δ * D₀ z + δ ^ 2 * (⟪H z.1, J z.2⟫ / ε.1)
      (∀ (δ : ℝ) (ϖ : Measure (V × V)), IsCoupling ϖ p.meas p.meas → klDiv ϖ (optimalPlan ε p p) ≠ ⊤ →
        Integrable (fun z => Real.exp (F δ z)) (optimalPlan ε p p) ∧
        planGain ε p H J δ ϖ - planGain ε p H J δ (optimalPlan ε p p) ≤
          Real.log (∫ z, Real.exp (F δ z) ∂optimalPlan ε p p) - ∫ z, F δ z ∂optimalPlan ε p p) ∧
      (fun δ : ℝ => Real.log (∫ z, Real.exp (F δ z) ∂optimalPlan ε p p) - (∫ z, F δ z ∂optimalPlan ε p p) -
        2⁻¹ * δ ^ 2 * variance D₀ (optimalPlan ε p p)) =o[𝓝 0] (fun δ => δ ^ 2)) ∧
    ∀ w : V × V → ℝ, MemLp w 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) w →
      (∀ r, MemLp r 2 (optimalPlan ε p p) → HasZeroMeans (optimalPlan ε p p) r →
        ∫ z, (planSlope ε H J z - w z) * r z ∂optimalPlan ε p p = 0) →
      (∀ a b : V → ℝ, MemLp a 2 p.meas → MemLp b 2 p.meas → ∫ z, w z ^ 2 ∂optimalPlan ε p p ≤
        variance (fun z : V × V => planSlope ε H J z - a z.1 - b z.2) (optimalPlan ε p p)) ∧
      ∀ η : ℝ, 0 < η → ∃ a b : V → ℝ, Measurable a ∧ Measurable b ∧ (∃ C, ∀ x, |a x| ≤ C) ∧ (∃ C, ∀ x, |b x| ≤ C) ∧
        variance (fun z : V × V => planSlope ε H J z - a z.1 - b z.2) (optimalPlan ε p p) < (∫ z, w z ^ 2 ∂optimalPlan ε p p) + η := by
  have hG := hasGaussianMoment_of_mem hm hp
  have hπ := isCoupling_optimalPlan ε p p
  obtain ⟨cD, cE, K, K0, hD, hE⟩ := planSlope_bound ε hH hHc hJ hJc
  have mD := cD.measurable
  have mE := cE.measurable
  refine ⟨fun a b ma mb ⟨A, hA⟩ ⟨B, hB⟩ => ?_, fun w hw h0 ho => ?_⟩
  · intro D₀ F
    refine ⟨fun δ ϖ hϖ hK => gain_le hG hH hHc hJ hJc ma mb hA hB δ hϖ hK, ?_⟩
    have mD₀ : Measurable D₀ := by fun_prop
    refine (log_moment_bigO (μ := optimalPlan ε p p) (X := D₀) mD₀.aestronglyMeasurable mE.aestronglyMeasurable hE ?_).trans_isLittleO (isLittleO_pow_pow (by norm_num))
    refine integrable_exp_of_growth hG hπ (by fun_prop) (K := 2 * K) (B := 2 * A + 2 * B) fun z => ?_
    have : |D₀ z| ≤ |planSlope ε H J z| + |a z.1| + |b z.2| := (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    linarith [hD z, hA z.1, hB z.2]
  · have hD2 : MemLp (planSlope ε H J) 2 (optimalPlan ε p p) := memLp_of_growth hG hπ mD (K := K) (B := 0) fun z => by linarith [hD z]
    obtain ⟨a₀, b₀, ha₀, hb₀, hd⟩ := slope_decomposition hm hmL hp hD2 hw h0 ho
    have ev {a b : V → ℝ} (ha : MemLp a 2 p.meas) (hb : MemLp b 2 p.meas) : variance (fun z : V × V => planSlope ε H J z - a z.1 - b z.2) (optimalPlan ε p p) =
        ∫ z, w z ^ 2 ∂optimalPlan ε p p + variance (fun z : V × V => (a₀ z.1 - a z.1) + (b₀ z.2 - b z.2)) (optimalPlan ε p p) := by
      rw [← variance_add_sum (a := fun x => a₀ x - a x) (b := fun x => b₀ x - b x) hw h0 (ha₀.sub ha) (hb₀.sub hb)]
      exact variance_congr (hd.mono fun z hz => by dsimp only; rw [hz]; ring)
    refine ⟨fun a b ha hb => ?_, fun η hη => ?_⟩
    · rw [ev ha hb]; linarith [variance_nonneg (fun z : V × V => (a₀ z.1 - a z.1) + (b₀ z.2 - b z.2)) (optimalPlan ε p p)]
    · obtain ⟨a, ma, ba, ha, ia⟩ := exists_bounded_approx ha₀ (by positivity : 0 < η / 4)
      obtain ⟨b, mb, bb, hb, ib⟩ := exists_bounded_approx hb₀ (by positivity : 0 < η / 4)
      refine ⟨a, b, ma, mb, ba, bb, ?_⟩
      rw [ev ha hb]
      have qa : MemLp (fun x => a₀ x - a x) 2 p.meas := ha₀.sub ha
      have qb : MemLp (fun x => b₀ x - b x) 2 p.meas := hb₀.sub hb
      have hs := memLp_sum ε qa qb
      have k1 := hπ.integrable_comp_fst qa.integrable_sq
      have k2 := hπ.integrable_comp_snd qb.integrable_sq
      have v : variance (fun z : V × V => (a₀ z.1 - a z.1) + (b₀ z.2 - b z.2)) (optimalPlan ε p p) ≤
          ∫ z : V × V, (2 * (a₀ z.1 - a z.1) ^ 2 + 2 * (b₀ z.2 - b z.2) ^ 2) ∂optimalPlan ε p p := by
        refine (variance_le_expectation_sq hs.aestronglyMeasurable).trans ?_
        refine integral_mono hs.integrable_sq ((k1.const_mul 2).add (k2.const_mul 2)) fun z => ?_
        simp only [Pi.pow_apply]
        nlinarith [sq_nonneg ((a₀ z.1 - a z.1) - (b₀ z.2 - b z.2))]
      have e : ∫ z : V × V, (2 * (a₀ z.1 - a z.1) ^ 2 + 2 * (b₀ z.2 - b z.2) ^ 2) ∂optimalPlan ε p p =
          2 * ∫ x, (a₀ x - a x) ^ 2 ∂p.meas + 2 * ∫ x, (b₀ x - b x) ^ 2 ∂p.meas := by
        rw [integral_add (k1.const_mul 2) (k2.const_mul 2), integral_const_mul, integral_const_mul]
        congr 2
        · exact hπ.integral_comp_fst qa.integrable_sq.1
        · exact hπ.integral_comp_snd qb.integrable_sq.1
      linarith

end SGF

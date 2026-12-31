module
public import SinkhornGradientFlow.Linear.MeanStep
public import SinkhornGradientFlow.Linear.Extension

/-! # Differentiation of the conditional means

(conditional-derivative) of the manuscript (l. 5340–5412) for displacements `H` and `J` of the two marginals. The limit is written with the
solution of the two marginal equations `w₁ + P w₂ = f_H`, `w₂ + P w₁ = f_J`, and the estimate also covers every other pair of nearby
marginals. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ}

theorem avg_sub (hG : HasGaussianMoment p.meas) {u v : V → ℝ} (hu : MemLp u 2 p.meas) (hv : MemLp v 2 p.meas) :
    avg ε p (fun x => u x - v x) = fun x => avg ε p u x - avg ε p v x := funext fun x => by
  simp only [avg, mul_sub]
  exact integral_sub (integrable_kern_mul hG hu x) (integrable_kern_mul hG hv x)

theorem gradient_avg_sub (hG : HasGaussianMoment p.meas) {u v : V → ℝ} (hu : MemLp u 2 p.meas) (hv : MemLp v 2 p.meas) (x : V) :
    gradient (avg ε p fun x => u x - v x) x = gradient (avg ε p u) x - gradient (avg ε p v) x := by
  have d1 := (contDiff_avg (ε := ε) hG hu).differentiable (by simp) x
  have d2 := (contDiff_avg (ε := ε) hG hv).differentiable (by simp) x
  rw [avg_sub hG hu hv, gradient, gradient, gradient, fderiv_fun_sub d1 d2, map_sub]

/-- the first-order density of the approximating plan is close to that of the displaced law -/
theorem integral_density_sub_sq_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) {w₁ w₂ w₁' w₂' s : V → ℝ}
    (h₁ : MemLp w₁ 2 p.meas) (h₂ : MemLp w₂ 2 p.meas) (h₁' : MemLp w₁' 2 p.meas) (h₂' : MemLp w₂' 2 p.meas)
    (hs : ∀ᵐ x ∂p.meas, w₁ x + avg ε p w₂ x = s x) {η : ℝ} (hη : 0 ≤ η) (k₁ : ∫ x, (w₁' x - w₁ x) ^ 2 ∂p.meas ≤ η ^ 2)
    (k₂ : ∫ x, (w₂' x - w₂ x) ^ 2 ∂p.meas ≤ η ^ 2) : √(∫ x, (w₁' x + avg ε p w₂' x - s x) ^ 2 ∂p.meas) ≤ 2 * η := by
  have hε := ε.2
  have hd1 : MemLp (fun x => w₁' x - w₁ x) 2 p.meas := h₁'.sub h₁
  have hd2 : MemLp (fun x => w₂' x - w₂ x) 2 p.meas := h₂'.sub h₂
  obtain ⟨a1, a2, a3⟩ := integral_avg_sq_add_le (ε := ε) hm hp hG hd2
  have a4 : ∫ x, avg ε p (fun x => w₂' x - w₂ x) x ^ 2 ∂p.meas ≤ η ^ 2 := by
    have : 0 ≤ m * ε.1 ^ 2 * ∫ x, ‖gradient (avg ε p fun x => w₂' x - w₂ x) x‖ ^ 2 ∂p.meas := by positivity
    linarith
  rw [Real.sqrt_le_left (by positivity)]
  have i1 := hd1.integrable_sq
  have i2 := a1.integrable_sq
  calc _ ≤ ∫ x, (2 * (w₁' x - w₁ x) ^ 2 + 2 * avg ε p (fun x => w₂' x - w₂ x) x ^ 2) ∂p.meas := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ((i1.const_mul 2).add (i2.const_mul 2)) (hs.mono fun x hx => ?_)
        simp only
        rw [avg_sub hG h₂' h₂, ← hx]
        nlinarith [sq_nonneg ((w₁' x - w₁ x) - (avg ε p w₂' x - avg ε p w₂ x))]
    _ = 2 * ∫ x, (w₁' x - w₁ x) ^ 2 ∂p.meas + 2 * ∫ x, avg ε p (fun x => w₂' x - w₂ x) x ^ 2 ∂p.meas := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by nlinarith

theorem integral_gradient_sub_sq_le (hm : 0 < m) (hp : IsStronglyLogConcave m p) (hG : HasGaussianMoment p.meas) {w w' : V → ℝ}
    (h : MemLp w 2 p.meas) (h' : MemLp w' 2 p.meas) {η : ℝ} (hη : 0 ≤ η) (k : ∫ x, (w' x - w x) ^ 2 ∂p.meas ≤ η ^ 2) :
    √(∫ x, ‖gradient (avg ε p w') x - gradient (avg ε p w) x‖ ^ 2 ∂p.meas) ≤ η / (√m * ε.1) := by
  have hε := ε.2
  have hd : MemLp (fun x => w' x - w x) 2 p.meas := h'.sub h
  obtain ⟨a1, a2, a3⟩ := integral_avg_sq_add_le (ε := ε) hm hp hG hd
  have a4 : 0 ≤ ∫ x, avg ε p (fun x => w' x - w x) x ^ 2 ∂p.meas := integral_nonneg fun x => sq_nonneg _
  simp only [gradient_avg_sub hG h' h] at a3
  rw [Real.sqrt_le_left (by positivity), div_pow, mul_pow, Real.sq_sqrt hm.le, le_div_iff₀ (by positivity)]
  linarith

/-- the constant of the next theorem -/
def linLip (ε : Coeff) (m : ℝ) : ℝ := planLip ε (m / 32) + 2 / (m * ε.1)

theorem linLip_nonneg (hm : 0 < m) : 0 ≤ linLip ε m := by have := ε.2; have := planLip_nonneg ε (m / 32); unfold linLip; positivity

/-- the comparison on the space of labels of the given variables -/
theorem norm_condMeanLp_sub_explicit_le' (hm : 0 < m) (hp : IsStronglyLogConcave m p) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G X Z : Lp V 2 P) (hGp : lawOf G = p) (q ν ν' : PTwo V) {ϱ₁ ϱ₂ : V → ℝ} (h₁ : IsWeight (1 / 2) 2 ϱ₁) (h₂ : IsWeight (1 / 2) 2 ϱ₂)
    (hq : q.meas = p.meas.withDensity fun x => ENNReal.ofReal (ϱ₁ x)) (hν : ν.meas = p.meas.withDensity fun x => ENNReal.ofReal (ϱ₂ x))
    {δ W S : ℝ} (hδ : |δ| * W ≤ 1 / 8) {a : V → ℝ} (ha : ∀ x, |a x| ≤ W) {g g' : V → V} (hg : MemLp g 2 p.meas) (hg' : MemLp g' 2 p.meas) (hS : ∀ x, ‖g' x‖ ≤ S)
    (hB : ∀ x, condMean ε q ν x = condMean ε p p x + (δ * ε.1 / (1 + δ * a x)) • g' x) {η Λ : ℝ} (hΛ : 0 ≤ Λ)
    (D : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (X G : Lp V 2 P), (lawOf X).meas ≤ ENNReal.ofReal 2 • p.meas → lawOf G = p →
      ‖compL g X - compL g G‖ ≤ η + Λ * ‖X - G‖) :
    ‖condMeanLp ε ν' Z - compL (condMean ε p p) Z - (δ * ε.1) • compL g G‖ ≤
      linLip ε m * (‖Z - X‖ + dist (lawOf X) q + dist ν' ν) +
        |δ| * ε.1 * (2 * W * S * |δ| + (2 * √(∫ x, ‖g' x - g x‖ ^ 2 ∂p.meas) + (η + Λ * (dist (lawOf X) q + ‖X - G‖)))) := by
  have hε := ε.2
  obtain ⟨P', hP', hφ, X', hX', hd⟩ := exists_extension_dist X q
  set T : Lp V 2 P → Lp V 2 P' := fun F => Lp.compMeasurePreserving Prod.fst hφ F with hT
  have Tn : ∀ F F' : Lp V 2 P, ‖T F - T F'‖ = ‖F - F'‖ := fun F F' => by
    simp only [hT]; rw [← map_sub, Lp.norm_compMeasurePreserving]
  have hGT : lawOf (T G) = p := (lawOf_compMeasurePreserving hφ G).trans hGp
  have hXl : (lawOf X').meas = p.meas.withDensity fun x => ENNReal.ofReal (ϱ₁ x) := by rw [hX', hq]
  have main := norm_condMeanLp_sub_explicit_le (ε := ε) hm hp X' (T Z) (T G) ν ν' h₁ h₂ hXl hν hδ ha (g := g) hg' hS (by rw [hX']; exact hB)
  have mZ := memLp_condMean_comp' (ε := ε) hm hp Z
  have mG : MemLp (fun w => g (G w)) 2 P := memLp_comp_of_le (law_le_of_eq hGp) hg
  have et : ‖condMeanLp ε ν' Z - compL (condMean ε p p) Z - (δ * ε.1) • compL g G‖ =
      ‖condMeanLp ε ν' (T Z) - compL (condMean ε p p) (T Z) - (δ * ε.1) • compL g (T G)‖ := by
    simp only [hT]
    rw [condMeanLp_compMeasurePreserving, compL_compMeasurePreserving hφ Z mZ, compL_compMeasurePreserving hφ G mG, ← Lp.norm_compMeasurePreserving _ hφ]
    congr 1
    let L' : Lp V 2 P →L[ℝ] Lp V 2 P' := (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst hφ).toContinuousLinearMap
    change L' _ = L' _ - L' _ - (δ * ε.1) • L' _
    rw [map_sub, map_sub, map_smul]
  rw [et]
  rw [dist_comm] at hd
  have t₂ : ‖T Z - X'‖ ≤ ‖Z - X‖ + dist (lawOf X) q := by
    have := norm_sub_le_norm_sub_add_norm_sub (T Z) (T X) X'
    rwa [Tn, norm_sub_rev (T X), hd] at this
  have t₅ : ‖X' - T G‖ ≤ dist (lawOf X) q + ‖X - G‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub X' (T X) (T G)
    rwa [Tn, hd] at this
  have hle : (lawOf X').meas ≤ ENNReal.ofReal 2 • p.meas := law_le_of_density h₁ hXl
  have t₆ : ‖compL g' X' - compL g (T G)‖ ≤ 2 * √(∫ x, ‖g' x - g x‖ ^ 2 ∂p.meas) + (η + Λ * (dist (lawOf X) q + ‖X - G‖)) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (compL g X') _).trans (add_le_add ?_ ?_)
    · refine (norm_compL_sub_le (by norm_num) hle hg' hg).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    · exact (D X' (T G) hle hGT).trans (add_le_add_right (mul_le_mul_of_nonneg_left t₅ hΛ) _)
  refine main.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add_right t₆ _) (by positivity)))
  have q1 : 0 ≤ 2 / (m * ε.1) := by positivity
  have q2 : 2 / (m * ε.1) * ‖T Z - X'‖ ≤ 2 / (m * ε.1) * (‖T Z - X'‖ + dist ν' ν) := mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := ν') (y := ν)]) q1
  have q3 : planLip ε (m / 32) * (‖T Z - X'‖ + dist ν' ν) + 2 / (m * ε.1) * ‖T Z - X'‖ ≤ linLip ε m * (‖T Z - X'‖ + dist ν' ν) := by
    rw [linLip, add_mul]; linarith
  exact q3.trans (mul_le_mul_of_nonneg_left (add_le_add_left t₂ _) (linLip_nonneg hm))

/-- collecting the errors -/
theorem collect_errors {δ c e W S N η₁ Λ r₁ r₂ C₁ C₂ C₄ M K A η a z d x : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hΛ : 0 ≤ Λ) (hC₁ : 0 ≤ C₁) (hδ : |δ| ≤ 1)
    (h₁ : r₁ ≤ K * η₁ * |δ| + C₁ * |δ| * |δ|) (h₂ : r₂ ≤ K * η₁ * |δ| + C₂ * |δ| * |δ|) (hx : x ≤ M * |δ|) (hN : N ≤ a * η₁)
    (hz : z ≤ d + r₂) (hA : A = 2 * c * K + e * (2 * a + 1)) (hC₄ : C₄ = c * (C₁ + C₂) + e * (2 * W * S + Λ * (K * η₁ + C₁ + M)))
    (hη : A * η₁ + C₄ * |δ| ≤ η) (y : ℝ) :
    c * (y + r₁ + z) + |δ| * e * (2 * W * S * |δ| + (2 * N + (η₁ + Λ * (r₁ + x)))) ≤ c * (y + d) + η * |δ| := by
  have h0 := abs_nonneg δ
  have a1 : c * (y + r₁ + z) ≤ c * (y + d) + |δ| * (2 * c * K * η₁ + c * (C₁ + C₂) * |δ|) := by
    have := mul_le_mul_of_nonneg_left (by linarith : y + r₁ + z ≤ y + d + ((K * η₁ * |δ| + C₁ * |δ| * |δ|) + (K * η₁ * |δ| + C₂ * |δ| * |δ|))) hc
    refine this.trans_eq (by ring)
  have a2 : r₁ + x ≤ (K * η₁ + C₁ + M) * |δ| := by
    have : C₁ * |δ| * |δ| ≤ C₁ * |δ| := mul_le_of_le_one_right (by positivity) hδ
    nlinarith
  have a3 : 2 * W * S * |δ| + (2 * N + (η₁ + Λ * (r₁ + x))) ≤ (2 * a + 1) * η₁ + (2 * W * S + Λ * (K * η₁ + C₁ + M)) * |δ| := by
    have := mul_le_mul_of_nonneg_left a2 hΛ
    nlinarith
  have a4 := mul_le_mul_of_nonneg_left a3 (mul_nonneg h0 he)
  have a5 := mul_le_mul_of_nonneg_left hη h0
  rw [hA, hC₄] at a5
  nlinarith

/-- **(conditional-derivative)** for two displaced marginals, with a Lipschitz bound for all other pairs of marginals -/
theorem exists_condMean_expansion (hm : 0 < m) (hU : IsPotential m L p U) {H J : V → V} (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H)
    (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) {w₁ w₂ : V → ℝ} (h₁ : MemLp w₁ 2 p.meas) (h₂ : MemLp w₂ 2 p.meas)
    (h₁0 : ∫ x, w₁ x ∂p.meas = 0) (h₂0 : ∫ x, w₂ x ∂p.meas = 0) (e₁ : ∀ᵐ x ∂p.meas, w₁ x + avg ε p w₂ x = score U H x)
    (e₂ : ∀ᵐ x ∂p.meas, w₂ x + avg ε p w₁ x = score U J x) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ : ℝ, |δ| ≤ δ₀ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G X Y Z : Lp V 2 P) (ν' : PTwo V),
      lawOf G = p → X =ᵐ[P] (fun w => G w + δ • H (G w)) → Y =ᵐ[P] (fun w => G w + δ • J (G w)) →
      ‖condMeanLp ε ν' Z - compL (condMean ε p p) Z - (δ * ε.1) • compL (gradient (avg ε p w₂)) G‖ ≤
        linLip ε m * (‖Z - X‖ + dist ν' (lawOf Y)) + η * |δ| := by
  have hε := ε.2
  have hp := hU.isStronglyLogConcave
  have hG := hp.hasGaussianMoment hm
  have hc0 := linLip_nonneg (ε := ε) hm
  have hc1 := planLip_nonneg ε (m / 32)
  have hsm : 0 < √m := Real.sqrt_pos.2 hm
  set c := linLip ε m with hc
  -- the approximation
  set A := 2 * c * (8 / √m) + ε.1 * (2 / (√m * ε.1) + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set η₁ := η / (2 * (A + 1)) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  obtain ⟨u₁, W₁, K₁, b₁, l₁, k₁⟩ := exists_bump_near h₁ h₁0 hη₁0
  obtain ⟨u₂, W₂, K₂, b₂, l₂, k₂⟩ := exists_bump_near h₂ h₂0 hη₁0
  set W := max W₁ W₂ with hW
  have b₁' : IsBump p W u₁ := ⟨b₁.1, fun x => (b₁.2.1 x).trans (le_max_left _ _), b₁.2.2⟩
  have b₂' : IsBump p W u₂ := ⟨b₂.1, fun x => (b₂.2.1 x).trans (le_max_right _ _), b₂.2.2⟩
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (b₁'.2.1 0)
  obtain ⟨K₁', l₁'⟩ := b₁'.exists_lipschitz_avg (ε := ε) hm hp hG
  obtain ⟨K₂', l₂'⟩ := b₂'.exists_lipschitz_avg (ε := ε) hm hp hG
  have g₁ := b₁'.avg (ε := ε) hG
  have g₂ := b₂'.avg (ε := ε) hG
  obtain ⟨-, mg₂, -⟩ := integral_avg_sq_add_le (ε := ε) hm hp hG h₂
  obtain ⟨-, mg₂', -⟩ := integral_avg_sq_add_le (ε := ε) hm hp hG b₂'.memLp
  set S := W / (√m * ε.1) with hS
  have hS0 : 0 ≤ S := by positivity
  have hS2 : ∀ x, ‖gradient (avg ε p u₂) x‖ ≤ S := b₂'.norm_gradient_avg_le hm hp hG
  obtain ⟨C₁, hC₁, δ₁, hδ₁, D₁⟩ := exists_dist_displaced_le hm hU hH hHc (l₁.add l₂') (W := W + W) (b₁'.add g₂).2.1 (by positivity : 0 ≤ 3 * W ^ 2)
  obtain ⟨C₂, hC₂, δ₂, hδ₂, D₂⟩ := exists_dist_displaced_le hm hU hJ hJc (l₂.add l₁') (W := W + W) (b₂'.add g₁).2.1 (by positivity : 0 ≤ 3 * W ^ 2)
  obtain ⟨Λ, hΛ, D₃⟩ := exists_compL_bound mg₂ hη₁0
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuous hH.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have n₁ := integral_density_sub_sq_le (ε := ε) hm hp hG h₁ h₂ b₁'.memLp b₂'.memLp e₁ hη₁0.le k₁ k₂
  have n₂ := integral_density_sub_sq_le (ε := ε) hm hp hG h₂ h₁ b₂'.memLp b₁'.memLp e₂ hη₁0.le k₂ k₁
  have n₃ := integral_gradient_sub_sq_le (ε := ε) hm hp hG h₂ b₂'.memLp hη₁0.le k₂
  set C₄ := c * (C₁ + C₂) + ε.1 * (2 * W * S + Λ * (8 / √m * η₁ + C₁ + M)) with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨min (min δ₁ δ₂) (min 1 (min (8 * (W + 1))⁻¹ (η / (2 * (C₄ + 1))))), by positivity,
    fun δ hδ {Ω} _ {P} _ G X Y Z ν' hGp hX hY => ?_⟩
  have d1 : |δ| ≤ δ₁ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : |δ| ≤ δ₂ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : |δ| ≤ 1 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : |δ| * W ≤ 1 / 8 := by
    have h := hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 8 * (W + 1))
    rw [inv_mul_cancel₀ (by positivity)] at h'
    nlinarith [abs_nonneg δ]
  have d5 : C₄ * |δ| ≤ η / 2 := by
    have h := hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg δ]
  have d6 : A * η₁ ≤ η / 2 := by
    rw [hη₁, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hsq : δ ^ 2 = |δ| * |δ| := by rw [← sq_abs, sq]
  obtain ⟨q, ν, ϱ₁, ϱ₂, r₁, r₂, hq, hν, x₁, x₂, hB⟩ := exists_perturbed_plan (ε := ε) hG b₁' b₂' d4
  have y₁ := D₁ δ d1 ϱ₁ q r₁ x₁ hq G X hGp hX
  have y₂ := D₂ δ d2 ϱ₂ ν r₂ x₂ hν G Y hGp hY
  have z₁ : dist (lawOf X) q ≤ 8 / √m * η₁ * |δ| + C₁ * |δ| * |δ| := by
    refine y₁.trans (add_le_add ((mul_le_mul_of_nonneg_left n₁ (by positivity)).trans_eq (by ring)) (by rw [hsq]; exact (mul_assoc _ _ _).ge))
  have z₂ : dist (lawOf Y) ν ≤ 8 / √m * η₁ * |δ| + C₂ * |δ| * |δ| := by
    refine y₂.trans (add_le_add ((mul_le_mul_of_nonneg_left n₂ (by positivity)).trans_eq (by ring)) (by rw [hsq]; exact (mul_assoc _ _ _).ge))
  have t₄ : ‖X - G‖ ≤ M * |δ| := by
    have := norm_le_add_of_ae (F := X - G) (Y := 0) (b := 0) (by positivity : 0 ≤ M * |δ|) le_rfl ?_
    · simpa using this
    · filter_upwards [Lp.coeFn_sub X G, hX] with w w1 w2
      rw [w1, Pi.sub_apply, w2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, zero_mul, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  refine (norm_condMeanLp_sub_explicit_le' hm hp G X Z hGp q ν ν' r₁ r₂ hq hν d4 g₂.2.1 mg₂ mg₂' hS2 hB hΛ D₃).trans ?_
  exact collect_errors (K := 8 / √m) (a := 1 / (√m * ε.1)) (A := A) (C₄ := C₄) hc0 hε.le hΛ hC₁ d3 z₁ z₂ t₄ (n₃.trans_eq (by ring)) (dist_triangle ν' (lawOf Y) ν)
    (by rw [hA]; ring) hC₄ (by linarith) _

end SGF.Lin

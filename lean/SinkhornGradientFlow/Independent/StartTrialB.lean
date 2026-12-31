module

public import SinkhornGradientFlow.Independent.StartTrialA

/-! # Proof of Lemma C.10: the trial exponent and its marginals (lines 17049 to 17062) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-! ### the truncated exponent -/

/-- `E[Y_R | V = s]`, made bounded everywhere -/
def Htr (σ : ℝ → EuclideanSpace ℝ ι → ℝ) (R s : ℝ) : EuclideanSpace ℝ ι :=
  if ‖∫ y, σ s y • Yr R y ∂stdGaussian (EuclideanSpace ℝ ι)‖ ≤ R
  then ∫ y, σ s y • Yr R y ∂stdGaussian (EuclideanSpace ℝ ι) else 0

/-- `x_R` -/
def xRf (B t c R : ℝ) (σ : ℝ → EuclideanSpace ℝ ι → ℝ) (v : ℝ → EuclideanSpace ℝ ι)
    (s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ :=
  t * ⟪v s.1 - mehler c v (lastPart s.2 / B), Yr R (firstPart s.2) - Htr σ R (lastPart s.2 / B)⟫

variable {σ : ℝ → EuclideanSpace ℝ ι → ℝ} {m : ℝ → EuclideanSpace ℝ ι} {b Cf Cσ : ℝ}

lemma norm_Htr_le {R : ℝ} (R0 : 0 ≤ R) (s : ℝ) : ‖Htr σ R s‖ ≤ R := by
  unfold Htr
  split_ifs with hh
  · exact hh
  · simpa using R0

lemma measurable_Htr (h : Fib σ m b Cf Cσ) (R : ℝ) : Measurable (Htr σ R) := by
  have a : StronglyMeasurable (Function.uncurry fun s y => σ s y • Yr R y) :=
    (h.meas.smul ((measurable_Yr R).comp measurable_snd)).stronglyMeasurable
  have mH : Measurable fun s => ∫ y, σ s y • Yr R y ∂stdGaussian (EuclideanSpace ℝ ι) :=
    a.integral_prod_right.measurable
  exact Measurable.ite (measurableSet_le mH.norm measurable_const) mH measurable_const

lemma integrable_sigma_Yr (h : Fib σ m b Cf Cσ) {R : ℝ} (R0 : 0 ≤ R) (s : ℝ) :
    Integrable (fun y => σ s y • Yr R y) (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine (integrable_const (Cσ * R)).mono' ((h.measurable_right s).smul (measurable_Yr R)).aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h.nonneg _ _)]
  exact mul_le_mul (h.le _ _) (norm_Yr_le R0 _) (norm_nonneg _) ((h.nonneg s y).trans (h.le _ _))

/-- on almost every fibre `Htr` is the conditional mean of `Y_R` -/
lemma ae_Htr (h : Fib σ m b Cf Cσ) {R : ℝ} (R0 : 0 ≤ R) :
    ∀ᵐ s ∂gaussianReal 0 1, Htr σ R s = ∫ y, σ s y • Yr R y ∂stdGaussian (EuclideanSpace ℝ ι) := by
  filter_upwards [h.mass] with s hs
  refine if_pos ?_
  have i1 := (h.integrable_mul s (integrable_const (1 : ℝ))).mul_const R
  refine (norm_integral_le_of_norm_le i1 (.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (h.nonneg _ _), mul_one]
    exact mul_le_mul_of_nonneg_left (norm_Yr_le R0 _) (h.nonneg _ _)
  · rw [integral_mul_const]
    simp only [mul_one]
    rw [hs, one_mul]

lemma measurable_xRf {B t c R : ℝ} (h : Fib σ m b Cf Cσ) {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v) :
    Measurable (xRf B t c R σ v) := by
  have mV : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => lastPart s.2 / B :=
    (measurable_lastPart.comp measurable_snd).div_const B
  have mM : Measurable (mehler c v) := (stronglyMeasurable_mehler c mv.stronglyMeasurable).measurable
  have a : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => v s.1 - mehler c v (lastPart s.2 / B) :=
    (mv.comp measurable_fst).sub (mM.comp mV)
  have d : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) =>
      Yr R (firstPart s.2) - Htr σ R (lastPart s.2 / B) :=
    ((measurable_Yr R).comp (measurable_firstPart.comp measurable_snd)).sub ((measurable_Htr h R).comp mV)
  exact (a.inner d).const_mul t

lemma norm_sub_mehler_le {c δ : ℝ} {v : ℝ → EuclideanSpace ℝ ι} (bv : ∀ u, ‖v u‖ ≤ δ) (u s : ℝ) :
    ‖v u - mehler c v s‖ ≤ 2 * δ := by
  refine (norm_sub_le _ _).trans ?_
  have a := bv u
  have b := norm_mehler_le c bv s
  linarith

lemma abs_xRf_le {B t c R δ : ℝ} (ht : 0 < t) (R0 : 0 ≤ R) {v : ℝ → EuclideanSpace ℝ ι} (bv : ∀ u, ‖v u‖ ≤ δ)
    (sR : 4 * (t * δ) * R ≤ 1 / 2) (s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit)) : |xRf B t c R σ v s| ≤ 1 / 2 := by
  have d : 0 ≤ δ := (norm_nonneg _).trans (bv 0)
  have a : ‖Yr R (firstPart s.2) - Htr σ R (lastPart s.2 / B)‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by
      linarith [norm_Yr_le R0 (firstPart s.2), norm_Htr_le (σ := σ) R0 (lastPart s.2 / B)])
  unfold xRf
  rw [abs_mul, abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_sub_mehler_le bv _ _) a (norm_nonneg _) (by positivity))) ht.le).trans
    (le_trans (le_of_eq ?_) sR)
  ring

lemma xRf_Phi {B t c R : ℝ} (hB : 0 < B) (v : ℝ → EuclideanSpace ℝ ι) (u : ℝ) (z : ℝ × EuclideanSpace ℝ ι) :
    xRf B t c R σ v (u, Phi B z) = t * ⟪v u - mehler c v z.1, Yr R z.2 - Htr σ R z.1⟫ := by
  unfold xRf
  dsimp only
  rw [lastPart_Phi, mul_div_cancel_left₀ _ hB.ne', firstPart_Phi]

/-- the first marginal of `(1 + x_R) π₀` -/
lemma trial_row1 {B t c R δ : ℝ} (hB : 0 < B) (ht : 0 < t) (R0 : 0 ≤ R) (hc : c ^ 2 < 1)
    {ρ' : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ') (ρ0 : ∀ w, 0 ≤ ρ' w)
    {p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))} (pm : p = (dens B ρ').map Lm)
    (fib : Fib (fun s y => ρ' (y, B * s)) m b Cf Cσ) {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v)
    (bv : ∀ u, ‖v u‖ ≤ δ) (sR : 4 * (t * δ) * R ≤ 1 / 2) (u : ℝ) :
    ∫⁻ z, ENNReal.ofReal (gk c u (lastPart z / B) * (1 + xRf B t c R (fun s y => ρ' (y, B * s)) v (u, z))) ∂p = 1 := by
  set σ : ℝ → EuclideanSpace ℝ ι → ℝ := fun s y => ρ' (y, B * s) with hσ
  have mxR : Measurable (xRf B t c R σ v) := measurable_xRf fib mv
  have one0 : ∀ s, 0 ≤ 1 + xRf B t c R σ v s := fun s => by
    linarith [(abs_le.1 (abs_xRf_le (σ := σ) (B := B) (c := c) ht R0 bv sR s)).1]
  have mu : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ENNReal.ofReal (gk c u (lastPart z / B)) :=
    ((continuous_gk c u).measurable.comp (measurable_lastPart.div_const B)).ennreal_ofReal
  have m1 : Measurable fun z => ENNReal.ofReal (1 + xRf B t c R σ v (u, z)) :=
    ((mxR.comp measurable_prodMk_left).const_add 1).ennreal_ofReal
  have e1 : ∫⁻ z, ENNReal.ofReal (gk c u (lastPart z / B) * (1 + xRf B t c R σ v (u, z))) ∂p
      = ∫⁻ z, ENNReal.ofReal (1 + xRf B t c R σ v (u, z))
          ∂p.withDensity fun z => ENNReal.ofReal (gk c u (lastPart z / B)) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ mu m1]
    refine lintegral_congr fun z => ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gk_pos hc _ _).le]
  have w : p.withDensity (fun z => ENNReal.ofReal (gk c u (lastPart z / B))) = (tau σ c u).map (Phi B) := by
    rw [pm]
    exact withDensity_gk_eq hB hc mρ ρ0 u
  rw [e1, w, lintegral_map m1 (measurable_Phi B)]
  set F : ℝ × EuclideanSpace ℝ ι → ℝ := fun z => 1 + t * ⟪v u - mehler c v z.1, Yr R z.2 - Htr σ R z.1⟫ with hF
  have eF : ∀ z, 1 + xRf B t c R σ v (u, Phi B z) = F z := fun z => by rw [xRf_Phi hB]
  simp only [eF]
  have mM : Measurable (mehler c v) := (stronglyMeasurable_mehler c mv.stronglyMeasurable).measurable
  have mF : Measurable F := by
    have a : Measurable fun z : ℝ × EuclideanSpace ℝ ι => v u - mehler c v z.1 :=
      measurable_const.sub (mM.comp measurable_fst)
    have d : Measurable fun z : ℝ × EuclideanSpace ℝ ι => Yr R z.2 - Htr σ R z.1 :=
      ((measurable_Yr R).comp measurable_snd).sub ((measurable_Htr fib R).comp measurable_fst)
    exact ((a.inner d).const_mul t).const_add 1
  have F0 : ∀ z, 0 ≤ F z := fun z => (eF z) ▸ one0 _
  have Fb : ∀ z, |F z| ≤ 3 / 2 := fun z => by
    have a := abs_xRf_le (σ := σ) (B := B) (c := c) ht R0 bv sR (u, Phi B z)
    rw [← eF z]
    exact abs_le.2 ⟨by linarith [(abs_le.1 a).1], by linarith [(abs_le.1 a).2]⟩
  obtain ⟨iF, eqF⟩ := fib.integral_tau c u mF (G := fun _ => 3 / 2) (integrable_const _) fun s y =>
    (Fb (s, y)).trans (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity)))
  rw [← ofReal_integral_eq_lintegral_ofReal iF (.of_forall F0), eqF]
  have inner : ∀ᵐ s ∂kap c u, ∫ y, σ s y * F (s, y) ∂stdGaussian (EuclideanSpace ℝ ι) = 1 := by
    refine (kap_absolutelyContinuous hc u).ae_le ?_
    filter_upwards [ae_Htr fib R0, fib.mass] with s hs hm
    set Δ := v u - mehler c v s with hΔ
    have i1 := fib.integrable_mul s (integrable_const (1 : ℝ))
    simp only [mul_one] at i1
    have iY := integrable_sigma_Yr fib R0 s
    have i2 : Integrable (fun y => ⟪Δ, σ s y • Yr R y⟫) (stdGaussian (EuclideanSpace ℝ ι)) := iY.const_inner Δ
    have e : (fun y => σ s y * F (s, y))
        = fun y => σ s y + t * (⟪Δ, σ s y • Yr R y⟫ - σ s y * ⟪Δ, Htr σ R s⟫) := funext fun y => by
      rw [hF]
      dsimp only
      rw [← hΔ, inner_sub_right, real_inner_smul_right]
      ring
    have i3 : Integrable (fun y => σ s y * ⟪Δ, Htr σ R s⟫) (stdGaussian (EuclideanSpace ℝ ι)) := i1.mul_const _
    have i4 : Integrable (fun y => t * (⟪Δ, σ s y • Yr R y⟫ - σ s y * ⟪Δ, Htr σ R s⟫))
        (stdGaussian (EuclideanSpace ℝ ι)) := (i2.sub i3).const_mul t
    rw [e, integral_add i1 i4, integral_const_mul, integral_sub i2 i3, integral_mul_const, hm,
      integral_inner iY, hs]
    ring
  rw [integral_congr_ae inner, integral_const, probReal_univ, one_smul, ENNReal.ofReal_one]

/-- the second marginal of `(1 + x_R) π₀` -/
lemma trial_row2 {B t c R δ : ℝ} (ht : 0 < t) (R0 : 0 ≤ R) (hc : c ^ 2 < 1) {v : ℝ → EuclideanSpace ℝ ι}
    (mv : Measurable v) (bv : ∀ u, ‖v u‖ ≤ δ) (sR : 4 * (t * δ) * R ≤ 1 / 2) (z : EuclideanSpace ℝ (ι ⊕ Unit)) :
    ∫⁻ u, ENNReal.ofReal (gk c u (lastPart z / B) * (1 + xRf B t c R σ v (u, z))) ∂gaussianReal 0 1 = 1 := by
  set s : ℝ := lastPart z / B with hs
  set W : EuclideanSpace ℝ ι := Yr R (firstPart z) - Htr σ R s with hW
  have ig := integrable_gk hc s
  have iv : Integrable (fun u => gk c s u • v u) (gaussianReal 0 1) := by
    refine (ig.mul_const δ).mono' ((continuous_gk c s).aestronglyMeasurable.smul
      mv.stronglyMeasurable.aestronglyMeasurable) (.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_of_nonneg (gk_pos hc _ _).le]
    exact mul_le_mul_of_nonneg_left (bv u) (gk_pos hc _ _).le
  have ev : ∫ u, gk c s u • v u ∂gaussianReal 0 1 = mehler c v s := by
    rw [integral_gk_smul hc, mehler_eq_kap hc]
    rfl
  have e : (fun u => gk c u s * (1 + xRf B t c R σ v (u, z))) = fun u => gk c s u
      + t * (⟪W, gk c s u • v u⟫ - gk c s u * ⟪W, mehler c v s⟫) := funext fun u => by
    unfold xRf
    dsimp only
    rw [← hs, ← hW, gk_symm c u s, real_inner_comm, inner_sub_right, real_inner_smul_right]
    ring
  have i2 : Integrable (fun u => ⟪W, gk c s u • v u⟫) (gaussianReal 0 1) := iv.const_inner W
  have i3 : Integrable (fun u => gk c s u * ⟪W, mehler c v s⟫) (gaussianReal 0 1) := ig.mul_const _
  have i4 : Integrable (fun u => t * (⟪W, gk c s u • v u⟫ - gk c s u * ⟪W, mehler c v s⟫)) (gaussianReal 0 1) :=
    (i2.sub i3).const_mul t
  have i5 : Integrable (fun u => gk c u s * (1 + xRf B t c R σ v (u, z))) (gaussianReal 0 1) := by
    rw [e]
    exact ig.add i4
  have p0 : ∀ u, 0 ≤ gk c u s * (1 + xRf B t c R σ v (u, z)) := fun u =>
    mul_nonneg (gk_pos hc _ _).le (by
      linarith [(abs_le.1 (abs_xRf_le (σ := σ) (B := B) (c := c) ht R0 bv sR (u, z))).1])
  rw [← ofReal_integral_eq_lintegral_ofReal i5 (.of_forall p0), e, integral_add ig i4, integral_const_mul,
    integral_sub i2 i3, integral_mul_const, integral_gk hc, integral_inner iv, ev, one_mul, sub_self, mul_zero,
    add_zero, ENNReal.ofReal_one]

end SGF.StartText

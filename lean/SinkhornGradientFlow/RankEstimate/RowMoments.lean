module
public import SinkhornGradientFlow.RankEstimate.Rows
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.RowLaw
import SinkhornGradientFlow.Flow.CrossRow
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Interval.SiteFactors
import SinkhornGradientFlow.Interval.ExpIntegral

/-! # Moments of the rows on the line

Manuscript, Appendix B, lines 13244–13285: (sc:halfmass), the derivatives of the conditional mean and of the conditional
standard deviation, and (sc:secant). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {q ν : PTwo ℝ} {f g : ℝ → ℝ}

/-- the moments of the rows are quotients of derivatives of one function -/
theorem IsDualPair.exists_moments (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) :
    ∃ M : ℕ → ℝ → ℝ, (∀ n x, HasDerivAt (M n) (M (n + 1) x) x) ∧ (∀ x, 0 < M 0 x) ∧
      ∀ n x, Integrable (fun y => y ^ n) (rowLaw unitCoeff ν g x) ∧ ∫ y, y ^ n ∂rowLaw unitCoeff ν g x = M n x / M 0 x := by
  have hg := h.measurable_right
  have hne : NeZero ν.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  set μ := ν.meas.withDensity fun y => ENNReal.ofReal (Real.exp (-g y)) with hμ
  have hA : AllExp μ := fun x => (integrable_ofReal_exp_withDensity hg.fun_neg _).2 (h.integrable_exp_line hν x)
  have e (n : ℕ) (x : ℝ) : expInt μ (fun _ => 1) n x = ∫ y, y ^ n * (Real.exp (x * y) * Real.exp (-g y)) ∂ν.meas := by
    rw [expInt, hμ, integral_ofReal_exp_withDensity hg.fun_neg]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only; ring
  have hpos (x : ℝ) : 0 < expInt μ (fun _ => 1) 0 x := by
    rw [e]
    refine (integral_exp_pos (h.rowFinite hν x).1).trans_eq (integral_congr_ae (.of_forall fun y => ?_))
    simp only [unitCoeff, RCLike.inner_apply, conj_trivial, div_one, pow_zero, one_mul]
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨expInt μ fun _ => 1, fun n x => AllExp.hasDerivAt hA aestronglyMeasurable_const (M := 1) (by simp) n x, hpos, fun n x => ?_⟩
  have hφ (y : ℝ) : Real.exp ((⟪x, y⟫ - g y) / unitCoeff.1) = Real.exp (x * y) * Real.exp (-g y) := by
    simp only [unitCoeff, RCLike.inner_apply, conj_trivial, div_one]
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · rw [rowLaw, integrable_tilted_iff (h.rowFinite hν x).1]
    have := (integrable_ofReal_exp_withDensity hg.fun_neg _).1 (AllExp.integrable hA aestronglyMeasurable_const (M := 1) (by simp) n x (φ := fun _ => 1))
    refine this.congr (.of_forall fun y => ?_)
    simp only [smul_eq_mul, hφ]; ring
  · rw [rowLaw, integral_tilted, e, e, ← integral_div]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [smul_eq_mul, hφ, pow_zero, one_mul]; ring

/-- the variance of the row is the derivative of the conditional mean; the derivative of the variance is the third
central moment -/
theorem IsDualPair.hasDerivAt_row (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : ℝ) :
    MemLp id 2 (rowLaw unitCoeff ν g x) ∧
    HasDerivAt (condMean unitCoeff q ν) (variance id (rowLaw unitCoeff ν g x)) x ∧
    HasDerivAt (fun x => variance id (rowLaw unitCoeff ν g x)) (∫ y, (y - condMean unitCoeff q ν x) ^ 3 ∂rowLaw unitCoeff ν g x) x := by
  obtain ⟨M, hd, hp, hi⟩ := h.exists_moments hν
  have hP (x : ℝ) := h.isProbabilityMeasure_rowLaw hν x
  have mem (x : ℝ) : MemLp id 2 (rowLaw unitCoeff ν g x) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 (hi 2 x).1
  have em : condMean unitCoeff q ν = fun x => M 1 x / M 0 x := funext fun x => by
    rw [h.condMean_eq, ← (hi 1 x).2]; simp only [pow_one]
  have ev (x : ℝ) : variance id (rowLaw unitCoeff ν g x) = M 2 x / M 0 x - (M 1 x / M 0 x) ^ 2 := by
    rw [variance_eq_sub (mem x), ← (hi 2 x).2, ← (hi 1 x).2]; simp only [pow_one, id, Pi.pow_apply]
  have dm (n : ℕ) (x : ℝ) : HasDerivAt (fun x => M n x / M 0 x) (M (n + 1) x / M 0 x - M n x / M 0 x * (M 1 x / M 0 x)) x := by
    refine ((hd n x).fun_div (hd 0 x) (hp x).ne').congr_deriv ?_
    have := (hp x).ne'
    field_simp
  refine ⟨mem x, ?_, ?_⟩
  · rw [em, ev]; exact (dm 1 x).congr_deriv (by ring)
  · simp only [ev]
    refine ((dm 2 x).sub ((dm 1 x).fun_pow 2)).congr_deriv ?_
    have i (n : ℕ) := (hi n x).1
    have e (n : ℕ) := (hi n x).2
    set a := condMean unitCoeff q ν x with ha
    have ha' : a = M 1 x / M 0 x := congrFun em x
    have h3 : ∫ y, (y - a) ^ 3 ∂rowLaw unitCoeff ν g x =
        ∫ y, (y ^ 3 + ((-3 * a) * y ^ 2 + ((3 * a ^ 2) * y ^ 1 + (-a ^ 3) * y ^ 0))) ∂rowLaw unitCoeff ν g x :=
      integral_congr_ae (.of_forall fun y => by simp only; ring)
    have j0 : Integrable (fun y => (-a ^ 3) * y ^ 0) (rowLaw unitCoeff ν g x) := (i 0).const_mul (-a ^ 3)
    have j1 : Integrable (fun y => (3 * a ^ 2) * y ^ 1) (rowLaw unitCoeff ν g x) := (i 1).const_mul (3 * a ^ 2)
    have j2 : Integrable (fun y => (-3 * a) * y ^ 2) (rowLaw unitCoeff ν g x) := (i 2).const_mul (-3 * a)
    have j3 : Integrable (fun y => (3 * a ^ 2) * y ^ 1 + (-a ^ 3) * y ^ 0) (rowLaw unitCoeff ν g x) := j1.add j0
    have j4 : Integrable (fun y => (-3 * a) * y ^ 2 + ((3 * a ^ 2) * y ^ 1 + (-a ^ 3) * y ^ 0)) (rowLaw unitCoeff ν g x) := j2.add j3
    rw [h3, integral_add (i 3) j4, integral_add j2 j3, integral_add j1 j0, integral_const_mul, integral_const_mul,
      integral_const_mul, e, e, e, e, ha', div_self (hp x).ne']
    norm_num; ring

section target
variable {P : PTwo ℝ} {m : ℝ}

/-- the rows of a strongly log-concave target -/
theorem IsDualPair.row_logConcave (h : IsDualPair unitCoeff q P f g) (hP : IsStronglyLogConcave m P) (hm : 0 < m) (x : ℝ) :
    LogConcaveTails (rowLaw unitCoeff P g x) ∧ rowLaw unitCoeff P g x ≪ volume ∧ 0 < variance id (rowLaw unitCoeff P g x) := by
  have hG := hP.hasGaussianMoment hm
  have hp := h.isProbabilityMeasure_rowLaw (.inl hG) x
  obtain ⟨W, hW, e⟩ := h.exists_rowLaw_eq_tilted_neg hP hm x
  have hi : Integrable fun y => Real.exp (-W y) := by
    by_contra hn
    rw [e, tilted_of_not_integrable hn] at hp
    exact hp.ne_zero _ rfl
  have hac : rowLaw unitCoeff P g x ≪ volume := by rw [e]; exact tilted_absolutelyContinuous _ _
  refine ⟨by rw [e]; exact logConcaveTails_tilted (hW.convexOn (fun r => by positivity)) hi, hac, ?_⟩
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 => ?_
  have h1 := (h.hasDerivAt_row (.inl hG) x).1
  have h2 := ae_eq_integral_of_variance_eq_zero h1 h0.symm
  have h3 : rowLaw unitCoeff P g x {∫ y, id y ∂rowLaw unitCoeff P g x} = 0 := hac Real.volume_singleton
  have h4 : ∀ᵐ y ∂rowLaw unitCoeff P g x, y ∉ ({∫ y, id y ∂rowLaw unitCoeff P g x} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 h3
  obtain ⟨y, h5, h6⟩ := (h2.and h4).exists
  exact h6 h5

end target

/-- **(sc:halfmass)** -/
theorem exists_halfmass : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {m : ℝ} {q P : PTwo ℝ} {f g : ℝ → ℝ}, 0 < m → IsStronglyLogConcave m P →
    IsDualPair unitCoeff q P f g → ∀ x, c₀ ≤ (rowLaw unitCoeff P g x).real (Iic (condMean unitCoeff q P x)) ∧
      c₀ ≤ (rowLaw unitCoeff P g x).real (Ici (condMean unitCoeff q P x)) := by
  obtain ⟨c₀, h0, H⟩ := exists_mass_beside_mean
  refine ⟨c₀, h0, fun {m q P f g} hm hP h x => ?_⟩
  have hG : HasGaussianMoment P.meas ∨ P = q := .inl (hP.hasGaussianMoment hm)
  have hp := h.isProbabilityMeasure_rowLaw hG x
  obtain ⟨h1, -, h3⟩ := h.row_logConcave hP hm x
  rw [h.condMean_eq]
  exact H _ h1 (h.hasDerivAt_row hG x).1 h3

/-- `σ(x)`, the standard deviation of the row at `x`, by its variance `B'(x)` -/
@[expose] def rowSd (q ν : PTwo ℝ) (x : ℝ) : ℝ := √(deriv (condMean unitCoeff q ν) x)

theorem IsDualPair.rowSd_eq (h : IsDualPair unitCoeff q ν f g) (hν : HasGaussianMoment ν.meas ∨ ν = q) (x : ℝ) :
    rowSd q ν x = √(variance id (rowLaw unitCoeff ν g x)) := by
  rw [rowSd, (h.hasDerivAt_row hν x).2.1.deriv]

/-- integration of `(1/σ)' ≤ C` -/
theorem secant_aux {B σ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, HasDerivAt B (σ x ^ 2) x) (hσ : ∀ x, 0 < σ x)
    (hl : ∀ x z, (σ z)⁻¹ ≤ (σ x)⁻¹ + C * |z - x|) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    σ x ^ 2 * t / (1 + C * σ x * t) ≤ B (x + t) - B x := by
  have hs := hσ x
  have hD (u : ℝ) (hu : 0 ≤ u) : 0 < 1 + C * σ x * u := by positivity
  have d1 (u : ℝ) (hu : 0 ≤ u) : HasDerivAt (fun u => B (x + u) - σ x ^ 2 * u / (1 + C * σ x * u))
      (σ (x + u) ^ 2 - σ x ^ 2 / (1 + C * σ x * u) ^ 2) u := by
    have e1 : HasDerivAt (fun u => B (x + u)) (σ (x + u) ^ 2) u := (hd (x + u)).comp_const_add x u
    have e2 : HasDerivAt (fun u => σ x ^ 2 * u) (σ x ^ 2) u := by simpa using (hasDerivAt_id u).const_mul (σ x ^ 2)
    have e3 : HasDerivAt (fun u => 1 + C * σ x * u) (C * σ x) u := by simpa using ((hasDerivAt_id u).const_mul (C * σ x)).const_add 1
    refine (e1.sub (e2.fun_div e3 (hD u hu).ne')).congr_deriv ?_
    have := (hD u hu).ne'
    field_simp; ring
  have mono : MonotoneOn (fun u => B (x + u) - σ x ^ 2 * u / (1 + C * σ x * u)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun u hu => (d1 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (d1 u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
    have hu0 : 0 ≤ u := interior_subset hu
    rw [(d1 u hu0).deriv, sub_nonneg, ← div_pow]
    refine pow_le_pow_left₀ (div_nonneg hs.le (hD u hu0).le) ?_ 2
    have h1 := hl x (x + u)
    rw [add_sub_cancel_left, abs_of_nonneg hu0] at h1
    have h2 : (σ x)⁻¹ + C * u = (1 + C * σ x * u) / σ x := by field_simp
    rw [h2] at h1
    rw [← inv_inv (σ (x + u)), ← inv_div]
    exact inv_anti₀ (inv_pos.2 (hσ _)) h1
  have := mono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [add_zero, mul_zero, zero_div, sub_zero] at this
  linarith

/-- **l. 13248 and (sc:secant)**: `B' = σ²`, the bound on `(1/σ)'` and the lower bound for increments of `B` -/
theorem exists_secant : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ} {q P : PTwo ℝ}, 0 < m → IsStronglyLogConcave m P →
    (∀ x, 0 < rowSd q P x ∧ HasDerivAt (condMean unitCoeff q P) (rowSd q P x ^ 2) x) ∧
    (∀ x, ∃ D, HasDerivAt (fun x => (rowSd q P x)⁻¹) D x ∧ |D| ≤ C) ∧
    (∀ x z, |(rowSd q P z)⁻¹ - (rowSd q P x)⁻¹| ≤ C * |z - x|) ∧
    ∀ x z, rowSd q P x ^ 2 * |z - x| / (1 + C * rowSd q P x * |z - x|) ≤ |condMean unitCoeff q P z - condMean unitCoeff q P x| := by
  obtain ⟨C, hC, H⟩ := exists_third_moment_bound
  refine ⟨C, by linarith, fun {m q P} hm hP => ?_⟩
  obtain ⟨f, g, h⟩ := exists_isDualPair unitCoeff q P
  have hG : HasGaussianMoment P.meas ∨ P = q := .inl (hP.hasGaussianMoment hm)
  have hp (x : ℝ) := h.isProbabilityMeasure_rowLaw hG x
  have e (x : ℝ) := h.rowSd_eq hG x
  have hv (x : ℝ) := (h.row_logConcave hP hm x).2.2
  have p1 (x : ℝ) : 0 < rowSd q P x := by rw [e]; exact Real.sqrt_pos.2 (hv x)
  have p2 (x : ℝ) : HasDerivAt (condMean unitCoeff q P) (rowSd q P x ^ 2) x := by
    rw [e, Real.sq_sqrt (hv x).le]; exact (h.hasDerivAt_row hG x).2.1
  have p3 (x : ℝ) : ∃ D, HasDerivAt (fun x => (rowSd q P x)⁻¹) D x ∧ |D| ≤ C := by
    obtain ⟨h1, h2, h3⟩ := h.hasDerivAt_row hG x
    set s := √(variance id (rowLaw unitCoeff P g x)) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (hv x)
    have h4 := (h3.sqrt (hv x).ne').fun_inv hs0.ne'
    refine ⟨_, by simpa only [e] using h4, ?_⟩
    rw [← hs, abs_div, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * s), abs_of_pos (by positivity : 0 < s ^ 2)]
    obtain ⟨i3, b3⟩ := H _ (h.row_logConcave hP hm x).1 h1 (hv x)
    rw [← h.condMean_eq, ← hs] at b3
    have h5 : |∫ y, (y - condMean unitCoeff q P x) ^ 3 ∂rowLaw unitCoeff P g x| ≤ C * s ^ 3 := by
      refine (abs_integral_le_integral_abs).trans (le_trans (le_of_eq ?_) b3)
      simp only [abs_pow]
    rw [div_div, div_le_iff₀ (by positivity)]
    refine h5.trans ?_
    have : C * (2 * s * s ^ 2) = 2 * (C * s ^ 3) := by ring
    have h6 : 0 ≤ C * s ^ 3 := by positivity
    linarith
  have p4 (x z : ℝ) : |(rowSd q P z)⁻¹ - (rowSd q P x)⁻¹| ≤ C * |z - x| := by
    choose D hD hDb using p3
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => (rowSd q P x)⁻¹) (f' := D) (s := univ) (C := C)
      (fun x _ => (hD x).hasDerivWithinAt) (fun x _ => hDb x) convex_univ (mem_univ x) (mem_univ z)
    simpa only [Real.norm_eq_abs] using this
  have hC0 : 0 ≤ C := by linarith
  refine ⟨fun x => ⟨p1 x, p2 x⟩, p3, p4, fun x z => ?_⟩
  rcases le_total x z with hxz | hxz
  · have := secant_aux hC0 p2 p1 (fun x z => by linarith [le_abs_self ((rowSd q P z)⁻¹ - (rowSd q P x)⁻¹), p4 x z]) x (sub_nonneg.2 hxz)
    rw [add_sub_cancel] at this
    rw [abs_of_nonneg (sub_nonneg.2 hxz)]
    exact this.trans (le_abs_self _)
  · have d' (y : ℝ) : HasDerivAt (fun y => -condMean unitCoeff q P (-y)) (rowSd q P (-y) ^ 2) y := by
      have := ((p2 (-y)).comp y (hasDerivAt_neg y)).neg
      refine this.congr_deriv (by ring)
    have := secant_aux (B := fun y => -condMean unitCoeff q P (-y)) (σ := fun y => rowSd q P (-y)) hC0 d' (fun y => p1 _) (fun x z => by
      have h1 := p4 (-x) (-z)
      rw [show -z - -x = -(z - x) by ring, abs_neg] at h1
      linarith [le_abs_self ((rowSd q P (-z))⁻¹ - (rowSd q P (-x))⁻¹)]) (-x) (sub_nonneg.2 hxz)
    simp only [neg_neg] at this
    rw [show -(-x + (x - z)) = z by ring] at this
    rw [abs_sub_comm z x, abs_of_nonneg (sub_nonneg.2 hxz), abs_sub_comm]
    refine this.trans (le_trans (le_of_eq (by ring)) (le_abs_self _))

end SGF

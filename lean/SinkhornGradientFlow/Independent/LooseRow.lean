module
public import SinkhornGradientFlow.Independent.LooseClass
public import SinkhornGradientFlow.RankEstimate.LogConcaveLine
public import SinkhornGradientFlow.RankEstimate.RowMoments
import SinkhornGradientFlow.Independent.LooseCells
import SinkhornGradientFlow.Interval.ExpandingAtom
import SinkhornGradientFlow.Linear.PerturbedRows
import SinkhornGradientFlow.Plans.BasePoint
import SinkhornGradientFlow.Plans.ConditionalMean
import SinkhornGradientFlow.Plans.DualPair
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Stationary.LineWeight

/-! # N300, l. 13493: the rows in the wider class

The estimates of l. 13225–13284 use the target only through a convex potential and a Gaussian moment. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section

namespace SGF.LimitText
variable {q P p : PTwo ℝ} {f g U W : ℝ → ℝ} {τ : ℝ}

/-- the potential of the rescaled target -/
theorem IsLoose.rescaled (hU : IsLoose U p) (hτ : 0 < τ) (hP : IsRescaled τ p P) :
    HasPotential P (fun y => U (τ * y)) ∧ ConvexOn ℝ univ (fun y => U (τ * y)) ∧ HasGaussianMoment P.meas := by
  have h1 : HasPotential P fun y => U (τ * y) := by
    have := hU.potential.dilate (p' := P) hU.contDiff.continuous.measurable (inv_pos.2 hτ) (by
      rw [show P.meas = _ from hP]; congr 1; funext x; rw [smul_eq_mul]; ring)
    simpa only [inv_inv] using this
  refine ⟨h1, ?_, ?_⟩
  · exact hU.strictConvexOn.convexOn.comp_linearMap (LinearMap.mulLeft ℝ τ)
  · obtain ⟨c, C, hc, hC, H⟩ := loose_bounds
    have hb := (H U p hU).2.2
    refine ⟨c * τ ^ 2 / 2, by positivity, ?_⟩
    rw [show P.meas = _ from h1, integrable_tilted_iff h1.integrable_exp_neg_line]
    have hcont := hU.contDiff.continuous
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < c * τ ^ 2 / 2)).const_mul C).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [smul_eq_mul, ← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (hb (τ * y)) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, Real.norm_eq_abs, sq_abs]
    congr 2; ring

/-- **l. 13231–13246**: the rows of a target with a convex potential -/
theorem row_eq_tilted (h : IsDualPair unitCoeff q P f g) (hW : ConvexOn ℝ univ W) (hp : HasPotential P W) (hG : HasGaussianMoment P.meas) (x : ℝ) :
    ∃ w : ℝ → ℝ, ConvexOn ℝ univ w ∧ Integrable (fun y => Real.exp (-w y)) ∧ rowLaw unitCoeff P g x = volume.tilted fun y => -w y := by
  obtain ⟨g', hg', hgg'⟩ := Lin.exists_convexOn_of_ac h hp.volume_absolutelyContinuous_line
  have e : rowLaw unitCoeff P g x = volume.tilted fun y => -(W y + (g' y - ⟪x, y⟫) / unitCoeff.1) := by
    rw [rowLaw_congr unitCoeff P (g' := g') (a := 0) (by simpa using hgg') x, rowLaw, show P.meas = _ from hp,
      tilted_tilted hp.integrable_exp_neg_line]
    congr 1; funext y; simp only [Pi.add_apply]; ring
  refine ⟨_, ?_, ?_, e⟩
  · have hl : ConcaveOn ℝ univ fun y : ℝ => ⟪x, y⟫ := (innerSL ℝ x).toLinearMap.concaveOn convex_univ
    have := hW.add ((hg'.sub hl).smul (inv_nonneg.2 unitCoeff.2.le))
    refine this.congr fun y _ => ?_
    simp [div_eq_inv_mul]
  · have := h.isProbabilityMeasure_rowLaw (.inl hG) x
    by_contra hn
    rw [e, tilted_of_not_integrable hn] at this
    exact this.ne_zero _ rfl

/-- the rows have log-concave tails and a positive variance -/
theorem row_tails (h : IsDualPair unitCoeff q P f g) (hW : ConvexOn ℝ univ W) (hp : HasPotential P W) (hG : HasGaussianMoment P.meas) (x : ℝ) :
    LogConcaveTails (rowLaw unitCoeff P g x) ∧ 0 < variance id (rowLaw unitCoeff P g x) := by
  obtain ⟨w, hw, hi, e⟩ := row_eq_tilted h hW hp hG x
  have hP := h.isProbabilityMeasure_rowLaw (.inl hG) x
  have hac : rowLaw unitCoeff P g x ≪ volume := by rw [e]; exact tilted_absolutelyContinuous _ _
  refine ⟨by rw [e]; exact logConcaveTails_tilted hw hi, lt_of_le_of_ne (variance_nonneg _ _) fun h0 => ?_⟩
  have h2 := ae_eq_integral_of_variance_eq_zero (h.hasDerivAt_row (.inl hG) x).1 h0.symm
  have h4 : ∀ᵐ y ∂rowLaw unitCoeff P g x, y ∉ ({∫ y, id y ∂rowLaw unitCoeff P g x} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (hac Real.volume_singleton)
  obtain ⟨y, h5, h6⟩ := (h2.and h4).exists
  exact h6 h5

/-- **l. 13225–13246 and 13268–13271**: the target has a Gaussian moment, every row has a log-concave density and a positive variance, with the consequences
of l. 13258–13267 and **(sc:halfmass)**; for the targets of the text: `IsDualPair.row_logConcave`, `exists_halfmass` -/
theorem loose_row : ∃ c₀ c C : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (U : ℝ → ℝ) (p : PTwo ℝ), IsLoose U p → ∀ τ : ℝ, 0 < τ → ∀ P : PTwo ℝ, IsRescaled τ p P →
    HasGaussianMoment P.meas ∧ ∀ (q : PTwo ℝ) (f g : ℝ → ℝ), IsDualPair unitCoeff q P f g → ∀ x,
      let lam := rowLaw unitCoeff P g x
      let b := condMean unitCoeff q P x
      let σ := √(variance id lam)
      (∃ w : ℝ → ℝ, ConvexOn ℝ univ w ∧ Integrable (fun y => Real.exp (-w y)) ∧ lam = volume.tilted fun y => -w y) ∧ LogConcaveTails lam ∧ 0 < σ ∧
        (∀ t : ℝ, 0 ≤ t → lam.real {y | t * σ ≤ |y - b|} ≤ C * Real.exp (-(c * t))) ∧
        Integrable (fun y => |y - b| ^ 3) lam ∧ ∫ y, |y - b| ^ 3 ∂lam ≤ C * σ ^ 3 ∧ c₀ ≤ lam.real (Iic b) ∧ c₀ ≤ lam.real (Ici b) := by
  obtain ⟨c₀, h0, H0⟩ := exists_mass_beside_mean
  obtain ⟨C, hC, H3⟩ := exists_third_moment_bound
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨c₀, Real.log 3 / 4, max 4 C, h0, by positivity, by positivity, fun U p hU τ hτ P hP => ?_⟩
  obtain ⟨hp, hW, hG⟩ := hU.rescaled hτ hP
  refine ⟨hG, fun q f g h x => ?_⟩
  have hr := h.isProbabilityMeasure_rowLaw (.inl hG) x
  have h2 := (h.hasDerivAt_row (.inl hG) x).1
  obtain ⟨h1, h3⟩ := row_tails h hW hp hG x
  obtain ⟨i3, b3⟩ := H3 _ h1 h2 h3
  have hm := H0 _ h1 h2 h3
  rw [← h.condMean_eq] at i3 b3 hm
  refine ⟨row_eq_tilted h hW hp hG x, h1, Real.sqrt_pos.2 h3, fun t ht => ?_, i3, b3.trans ?_, hm.1, hm.2⟩
  · have := h1.tail_exp h2 h3 ht
    rw [← h.condMean_eq, neg_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SGF.LimitText

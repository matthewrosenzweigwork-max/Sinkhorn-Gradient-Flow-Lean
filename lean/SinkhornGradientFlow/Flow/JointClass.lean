module
public import SinkhornGradientFlow.DefsB.Rest4

/-! # The joint target as a log-concave law -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- a law with a positive density has the potential `-log r` -/
theorem HasDensity.hasPotential {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {p : PTwo V} {r : V → ℝ} (h : HasDensity p.meas r) (hr : Measurable r) (h0 : ∀ x, 0 < r x) : HasPotential p fun x => -Real.log (r x) := by
  have pr : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure V).2
  have h1 : ∫ x, r x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (h0 x).le) hr.aestronglyMeasurable]
    have := pr.measure_univ
    rw [show p.meas = _ from h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    rw [this, ENNReal.toReal_one]
  have e : ∀ x, Real.exp (- -Real.log (r x)) = r x := fun x => by rw [neg_neg, Real.exp_log (h0 x)]
  rw [HasPotential, Measure.tilted, show p.meas = _ from h]
  congr 1
  funext x
  simp only [e, h1, div_one]

variable {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η θ₀ t : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e} {S' : SiteArray J e'}
  {r₁ : Blk J e → ℝ} {r₂ : Blk J e' → ℝ} {C c₁ : ℝ} {Ck : ℕ → ℝ} {p : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))}
  {r : Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') → ℝ}

theorem IsJointTarget.contDiff_potential (H : IsJointTarget v B η θ₀ t h S S' r₁ r₂ C c₁ Ck p r) {n : ℕ∞ω} : ContDiff ℝ n fun z => -Real.log (r z) := by
  have : AnalyticOnNhd ℝ (fun z => -Real.log (r z)) univ := fun z hz => ((analyticAt_log (H.pos z)).comp (H.analytic z hz)).fun_neg
  exact contDiffOn_univ.1 (this.contDiffOn uniqueDiffOn_univ)

theorem IsJointTarget.hasPotential (H : IsJointTarget v B η θ₀ t h S S' r₁ r₂ C c₁ Ck p r) : HasPotential p fun z => -Real.log (r z) :=
  HasDensity.hasPotential H.density (continuousOn_univ.1 H.analytic.continuousOn).measurable H.pos

theorem IsJointTarget.isStronglyLogConcave (H : IsJointTarget v B η θ₀ t h S S' r₁ r₂ C c₁ Ck p r) {m : ℝ} (hm : m ≤ 0.93) : IsStronglyLogConcave m p := by
  refine ⟨_, H.contDiff_potential, fun z u => ?_, H.hasPotential⟩
  rcases eq_or_ne u 0 with rfl | hu
  · have : (![0, 0] : Fin 2 → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) = 0 := by ext i; fin_cases i <;> rfl
    rw [this]; simp
  · exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (H.hessian z u hu).1.le

end SGF

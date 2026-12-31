module

public import SinkhornGradientFlow.Independent.StartTiltedA

/-! # Proof of Lemma C.10: the conditional laws of a tilt of `π₀` (lines 17084 to 17096) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι] {σ : ℝ → EuclideanSpace ℝ ι → ℝ} {m : ℝ → EuclideanSpace ℝ ι} {b Cf Cσ : ℝ}

/-- `τ_u` is a probability -/
lemma isProbability_tau {B c : ℝ} (hB : 0 < B) (hc : c ^ 2 < 1) {ρ' : EuclideanSpace ℝ ι × ℝ → ℝ}
    (mρ : Measurable ρ') (ρ0 : ∀ w, 0 ≤ ρ' w) {p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))} [IsProbabilityMeasure p]
    (pm : p = (dens B ρ').map Lm) (line : p.map lastPart = lineGaussian B) (u : ℝ) :
    IsProbabilityMeasure (tau (fun s y => ρ' (y, B * s)) c u) := by
  refine ⟨?_⟩
  have w := withDensity_gk_eq hB hc mρ ρ0 u
  rw [← pm] at w
  have a := congrArg (fun μ : Measure (EuclideanSpace ℝ (ι ⊕ Unit)) => μ univ) w
  simp only [Measure.map_apply (measurable_Phi B) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at a
  have d := map_div_line hB line
  have mg : Measurable fun s => ENNReal.ofReal (gk c u s) := (continuous_gk c u).measurable.ennreal_ofReal
  rw [← lintegral_map mg (measurable_lastPart.div_const B), d, lintegral_gk hc] at a
  exact a.symm

/-- the conditional law of the tilt as a tilt of `τ_u` -/
lemma condKernel_tilted {B c : ℝ} (hB : 0 < B) (hc : c ^ 2 < 1) {ρ' : EuclideanSpace ℝ ι × ℝ → ℝ}
    (mρ : Measurable ρ') (ρ0 : ∀ w, 0 ≤ ρ' w) (p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))) [IsProbabilityMeasure p]
    (pm : p = (dens B ρ').map Lm) (line : p.map lastPart = lineGaussian B)
    {x : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (mx : Measurable x)
    (ix : Integrable (fun s => Real.exp (x s)) (basePlan B c p)) [IsProbabilityMeasure (basePlan B c p)]
    (iu : ∀ u, Integrable (fun w => Real.exp (x (u, Phi B w))) (tau (fun s y => ρ' (y, B * s)) c u))
    [IsProbabilityMeasure ((basePlan B c p).tilted x)] :
    ∀ᵐ u ∂gaussianReal 0 1, ((basePlan B c p).tilted x).condKernel u
      = (ENNReal.ofReal (∫ w, Real.exp (x (u, Phi B w)) ∂tau (fun s y => ρ' (y, B * s)) c u))⁻¹ •
        ((tau (fun s y => ρ' (y, B * s)) c u).withDensity fun w => ENNReal.ofReal (Real.exp (x (u, Phi B w)))).map
          (Phi B) := by
  set σ : ℝ → EuclideanSpace ℝ ι → ℝ := fun s y => ρ' (y, B * s) with hσ
  set ρ := (basePlan B c p).tilted x with hρ
  set Z : ℝ := ∫ s, Real.exp (x s) ∂basePlan B c p with hZ
  have Z0 : 0 < Z := integral_exp_pos ix
  set D : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ≥0∞ := fun s => ENNReal.ofReal (gk c s.1 (lastPart s.2 / B)) with hD
  have mD : Measurable D := ((measurable_gk c).comp (measurable_fst.prodMk
    ((measurable_lastPart.comp measurable_snd).div_const B))).ennreal_ofReal
  set E : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (x s) / Z) with hE
  have mE : Measurable E := (mx.exp.div_const _).ennreal_ofReal
  set G : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ≥0∞ := D * E with hG
  have mG : Measurable G := mD.mul mE
  have rep : ρ = ((gaussianReal 0 1).prod p).withDensity G := by
    rw [hG, withDensity_mul _ mD mE, hD, ← basePlan_eq hc p]
    rfl
  have row : ∀ u, p.withDensity (fun z => G (u, z))
      = (ENNReal.ofReal Z⁻¹) • ((tau σ c u).withDensity fun w => ENNReal.ofReal (Real.exp (x (u, Phi B w)))).map
        (Phi B) := by
    intro u
    have m1 : Measurable fun z => D (u, z) := mD.comp measurable_prodMk_left
    have m2 : Measurable fun z => E (u, z) := mE.comp measurable_prodMk_left
    have m3 : Measurable fun w => ENNReal.ofReal (Real.exp (x (u, Phi B w))) :=
      ((mx.comp (measurable_prodMk_left.comp (measurable_Phi B))).exp).ennreal_ofReal
    have w : p.withDensity (fun z => D (u, z)) = (tau σ c u).map (Phi B) := by
      have a := withDensity_gk_eq hB hc mρ ρ0 u
      rw [← pm] at a
      exact a
    have e : (fun z => G (u, z)) = (fun z => D (u, z)) * fun z => E (u, z) := rfl
    rw [e, withDensity_mul _ m1 m2, w]
    refine Measure.ext_of_lintegral _ fun g mg => ?_
    have m4 : Measurable fun w => g (Phi B w) := mg.comp (measurable_Phi B)
    have m5 : Measurable fun w => E (u, Phi B w) := m2.comp (measurable_Phi B)
    have m6 : Measurable fun z => E (u, z) * g z := m2.mul mg
    rw [lintegral_withDensity_eq_lintegral_mul _ m2 mg, lintegral_smul_measure, lintegral_map mg (measurable_Phi B),
      lintegral_withDensity_eq_lintegral_mul _ m3 m4]
    rw [show (∫⁻ a, ((fun z => E (u, z)) * g) a ∂(tau σ c u).map (Phi B))
      = ∫⁻ w, E (u, Phi B w) * g (Phi B w) ∂tau σ c u from lintegral_map m6 (measurable_Phi B), smul_eq_mul]
    have m7 : Measurable fun w => ENNReal.ofReal (Real.exp (x (u, Phi B w))) * g (Phi B w) := m3.mul m4
    rw [show (∫⁻ a, ((fun w => ENNReal.ofReal (Real.exp (x (u, Phi B w)))) * fun w => g (Phi B w)) a ∂tau σ c u)
      = ∫⁻ w, ENNReal.ofReal (Real.exp (x (u, Phi B w))) * g (Phi B w) ∂tau σ c u from rfl,
      ← lintegral_const_mul _ m7]
    refine lintegral_congr fun w => ?_
    rw [hE]
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 Z0.le), inv_mul_eq_div]
  set f0 : ℝ → ℝ := fun u => ∫ w, Real.exp (x (u, Phi B w)) ∂tau σ c u with hf0
  have prob : ∀ u, IsProbabilityMeasure (tau σ c u) := fun u => isProbability_tau hB hc mρ ρ0 pm line u
  have f00 : ∀ u, 0 < f0 u := fun u => by
    have := prob u
    exact integral_exp_pos (iu u)
  have mass : ∀ u, ∫⁻ z, G (u, z) ∂p = ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (f0 u) := by
    intro u
    have a := congrArg (fun μ : Measure (EuclideanSpace ℝ (ι ⊕ Unit)) => μ univ) (row u)
    simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_Phi B) MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at a
    rw [a, hf0]
    dsimp only
    rw [← ofReal_integral_eq_lintegral_ofReal (iu u) (.of_forall fun _ => (Real.exp_pos _).le)]
  have Zi : ENNReal.ofReal Z⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 Z0)).ne'
  have pos : ∀ u, ∫⁻ z, G (u, z) ∂p ≠ 0 := fun u => by
    rw [mass u]
    exact mul_ne_zero Zi (ENNReal.ofReal_pos.2 (f00 u)).ne'
  have fin : ∀ u, ∫⁻ z, G (u, z) ∂p ≠ ⊤ := fun u => by
    rw [mass u]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  obtain ⟨f1, ck⟩ := condKernel_withDensity_prod (μ := gaussianReal 0 1) (ν := p) mG (ρ := ρ) rep pos fin
  have ac : gaussianReal 0 1 ≪ ρ.fst := by
    rw [f1]
    exact withDensity_absolutelyContinuous' (mG.lintegral_prod_right').aemeasurable (.of_forall pos)
  filter_upwards [ac.ae_le ck] with u hu
  rw [hu]
  have m8 : Measurable fun z => G (u, z) := mG.comp measurable_prodMk_left
  have e : (fun y => (∫⁻ y', G (u, y') ∂p)⁻¹ * G (u, y)) = (∫⁻ y', G (u, y') ∂p)⁻¹ • fun y => G (u, y) := rfl
  rw [e, withDensity_smul _ m8, row u, mass u, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (.inl Zi) (.inl ENNReal.ofReal_ne_top), mul_right_comm,
    ENNReal.inv_mul_cancel Zi ENNReal.ofReal_ne_top, one_mul]

end SGF.StartText

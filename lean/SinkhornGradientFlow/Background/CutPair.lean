module
public import SinkhornGradientFlow.Background.FactorPair
import SinkhornGradientFlow.Flow.Empirical

/-! # The two laws of an atomic factor and a second factor, in the form of integrals

Shared by the array of Section 5.4 (manuscript, l. 6260-6275) and the array of Section 8.2 (l. 10016-10260): the pair of
(eq:density-inverse) exists, and its velocity is `ε ∇ log (F/G)` everywhere. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Cut
variable {d : ℕ}

/-- (eq:density-inverse) in the form of integrals, as in both texts -/
def IsPair (ε : Coeff) (σ β : Measure (E d)) (s p : PTwo (E d)) : Prop :=
  s.meas = σ.withDensity (fun x => ENNReal.ofReal ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / ∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ)) ∧
    p.meas = β.withDensity fun y => ENNReal.ofReal (∫ x, (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ) / (∫ x, ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂σ ∂σ) /
      (∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) * Real.exp (⟪x, y⟫ / ε.1) ∂σ)

variable {ε : Coeff} {n : ℕ} [Nonempty (Fin n)] {z : Fin n → E d} {c : Fin n → ℝ} {β : Measure (E d)} {b : ℝ}

/-- the pair of the file FactorPair, with its conditional means -/
theorem exists_pair_condMean (ε : Coeff) (z : Fin n → E d) (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0) :
    ∃ s p : PTwo (E d), IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (z i)) β s p ∧ (∀ x, condMean ε s p x = tiltMean β ((ε.1)⁻¹ • x)) ∧
      ∀ x, condMean ε s s x = tiltMean (atomic c z) ((ε.1)⁻¹ • x) := by
  have : NeZero β := ⟨hβ0⟩
  obtain ⟨s, p, h1, h2, h3, h4⟩ := exists_factor_pair z ε hc hb hβ
  have := atomic_ne_zero (x := z) hc
  refine ⟨s, p, ?_, h3, h4⟩
  change IsPair ε (atomic c z) β s p
  have eG (x : E d) : ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂atomic c z = lap ε (atomic c z) x := (laplace_smul_one ε _ x).symm
  have eF (x : E d) : ∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β = lap ε β x := (laplace_smul_one ε _ x).symm
  have eZ : ∫ x, lap ε (atomic c z) x ∂atomic c z = facZ ε c z := integral_atomic hc _
  constructor
  · simp only [eG, eZ]
    rw [h1, withDensity_atomic ((measurable_lap one_pos (integrable_atomic _)).div_const _) hc]
  · simp only [eG, eZ, eF]
    rw [h2]
    congr 1
    funext y
    rw [integral_atomic hc, facH, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_pair (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0) :
    ∃ s p : PTwo (E d), IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (z i)) β s p := by
  obtain ⟨s, p, h, -⟩ := exists_pair_condMean ε z hc hb hβ hβ0
  exact ⟨s, p, h⟩

/-- the velocity is `ε ∇ log(F/G)`, everywhere -/
theorem velocity_pair (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0) {s p : PTwo (E d)}
    (h : IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (z i)) β s p) (x : E d) :
    velocity ε s p x = ε.1 • gradient (fun x => Real.log ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) / ∑ i, c i * Real.exp (⟪x, z i⟫ / ε.1))) x := by
  obtain ⟨s', p', h', h1, h2⟩ := exists_pair_condMean ε z hc hb hβ hβ0
  obtain rfl : s = s' := PTwo.ext_meas (h.1.trans h'.1.symm)
  obtain rfl : p = p' := PTwo.ext_meas (h.2.trans h'.2.symm)
  have : NeZero β := ⟨hβ0⟩
  have := atomic_ne_zero (x := z) hc
  have hσ := integrable_atomic (c := c) (x := z) fun y => Real.exp (b * ‖y‖ ^ 2)
  have e : (fun x => Real.log ((∫ y, Real.exp (⟪x, y⟫ / ε.1) ∂β) / ∑ i, c i * Real.exp (⟪x, z i⟫ / ε.1))) = fun x => logQuot β (atomic c z) ((ε.1)⁻¹ • x) := by
    funext x
    rw [← lap_atomic ε hc, ← laplace_smul_one, logQuot, Real.log_div (laplace_one_pos hb hβ _).ne' (lap_atomic_pos hc x).ne']; rfl
  have hd : HasFDerivAt (fun x => logQuot β (atomic c z) ((ε.1)⁻¹ • x)) ((ε.1)⁻¹ • fderiv ℝ (logQuot β (atomic c z)) ((ε.1)⁻¹ • x)) x := by
    refine (((analyticOnNhd_logQuot hb hβ hσ _ (mem_univ _)).differentiableAt.hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul (ε.1)⁻¹)).congr_fderiv ?_
    ext v; simp
  rw [velocity_of_factors hb hβ hσ h1 h2, e, gradient, hd.fderiv, map_smul, smul_smul, mul_inv_cancel₀ ε.2.ne', one_smul]
  rfl

end SGF.Cut

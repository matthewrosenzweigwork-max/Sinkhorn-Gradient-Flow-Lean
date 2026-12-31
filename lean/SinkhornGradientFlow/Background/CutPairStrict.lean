module
public import SinkhornGradientFlow.Background.CutStrict
public import SinkhornGradientFlow.Background.CutPair

/-! # The first law of a pair is a strict equilibrium

Support for Section 5.4 (manuscript, l. 6611-6619, N142) and Section 8.2 (l. 10220-10233, N219): for the pair of
(eq:density-inverse) with finitely many sites `T z_i`, critical points of `log (F/G)` at all sites with negative definite second
derivative give a strict equilibrium, and the target has a positive analytic density. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
variable {d : ℕ} {ι : Type} [Fintype ι] {ε : Coeff} {T : E d ≃L[ℝ] E d} {z x : ι → E d} {c : ι → ℝ} {β : Measure (E d)} {b : ℝ} {s p : PTwo (E d)}

theorem integral_sites (hc : ∀ i, 0 < c i) (f : E d → ℝ) : ∫ y, f y ∂(∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)) = ∑ i, c i * f (x i) := by
  rw [integral_finsetSum_measure fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i).le, smul_eq_mul]

theorem IsPair.nonempty (h : IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)) β s p) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h1 := h.1
  rw [Finset.univ_eq_empty, Finset.sum_empty, withDensity_zero_left] at h1
  have h2 : s.meas univ = 1 := measure_univ
  rw [h1] at h2
  simp at h2

/-- the densities of the two laws, as finite sums -/
theorem IsPair.densities (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0)
    (h : IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)) β s p) : ∃ H K : E d → ℝ, AnalyticOnNhd ℝ H univ ∧ (∀ y, 0 < H y) ∧ AnalyticOnNhd ℝ K univ ∧
      (∀ y, 0 < K y) ∧ s.meas = (∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)).withDensity (fun y => ENNReal.ofReal (H y)) ∧
        p.meas = β.withDensity fun y => ENNReal.ofReal (K y) := by
  have := h.nonempty
  have : NeZero β := ⟨hβ0⟩
  obtain ⟨h1, h2⟩ := h
  simp only [integral_sites hc] at h1 h2
  set G : E d → ℝ := fun y => ∑ i, c i * Real.exp (⟪y, x i⟫ / ε.1) with hG
  have hG0 : ∀ y, 0 < G y := fun y => Finset.sum_pos (fun i _ => mul_pos (hc i) (Real.exp_pos _)) Finset.univ_nonempty
  have hZ : 0 < ∑ i, c i * G (x i) := Finset.sum_pos (fun i _ => mul_pos (hc i) (hG0 _)) Finset.univ_nonempty
  have hF : ∀ y, 0 < ∫ u, Real.exp (⟪y, u⟫ / ε.1) ∂β := fun y => by rw [← laplace_smul_one]; exact laplace_one_pos hb hβ _
  refine ⟨fun y => G y / ∑ i, c i * G (x i), fun y => ∑ i, c i * (G (x i) / (∑ i, c i * G (x i)) / (∫ u, Real.exp (⟪x i, u⟫ / ε.1) ∂β) * Real.exp (⟪x i, y⟫ / ε.1)),
    fun y _ => (analyticOnNhd_expSum _ _ _ y (mem_univ y)).div analyticAt_const hZ.ne', fun y => div_pos (hG0 y) hZ, fun y _ => ?_, fun y => ?_, h1, h2⟩
  · have e := analyticOnNhd_expSum ε.1 x (fun i => c i * (G (x i) / (∑ i, c i * G (x i)) / ∫ u, Real.exp (⟪x i, u⟫ / ε.1) ∂β)) y (mem_univ y)
    refine e.congr (Eventually.of_forall fun y => ?_)
    simp only [real_inner_comm, mul_assoc]
  · exact Finset.sum_pos (fun i _ => mul_pos (hc i) (mul_pos (div_pos (div_pos (hG0 _) hZ) (hF _)) (Real.exp_pos _))) Finset.univ_nonempty

/-- the velocity of the pair, for any finite index type -/
theorem IsPair.velocity_eq (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0)
    (h : IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (x i)) β s p) (y : E d) : velocity ε s p y = ε.1 • gradient (logQ ε x c β) y := by
  have := h.nonempty
  let e := (Fintype.equivFin ι).symm
  have : Nonempty (Fin (Fintype.card ι)) := e.nonempty
  rw [← Equiv.sum_comp e] at h
  have h1 := velocity_pair (z := fun j => x (e j)) (c := fun j => c (e j)) (fun j => hc _) hb hβ hβ0 h y
  rw [h1]
  congr 2
  funext y
  rw [logQ, ← Equiv.sum_comp e]

/-- every site has positive mass -/
theorem IsPair.mass_pos (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0)
    (h : IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (T (z i))) β s p) (i : ι) : 0 < s.meas {T (z i)} := by
  obtain ⟨H, -, h1, h2, -, -, h3, -⟩ := h.densities hc hb hβ hβ0
  exact mass_pos_of_density (x := fun i => T (z i)) hc h1.continuous.measurable h2 h3 i

/-- the velocity and its derivative at every point -/
theorem IsPair.velocity_deriv (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0)
    (h : IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (T (z i))) β s p) (y : E d) :
    AnalyticOnNhd ℝ (logFG ε T z c β) univ ∧ (gradient (logFG ε T z c β) y = 0 → velocity ε s p (T y) = 0) ∧
      ∀ v, ⟪fderiv ℝ (velocity ε s p) (T y) v, v⟫ = ε.1 * iteratedFDeriv ℝ 2 (logFG ε T z c β) y ![T.symm v, T.symm v] :=
  have := h.nonempty
  deriv_of_velocity hc hb hβ hβ0 (h.velocity_eq hc hb hβ hβ0) y

/-- **the strict equilibrium**: critical points at all sites with negative definite second derivative -/
theorem IsPair.exists_strict (hz : Function.Injective z) (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) (hβ0 : β ≠ 0)
    (h : IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (T (z i))) β s p) (hcrit : ∀ i, gradient (logFG ε T z c β) (z i) = 0) {κ : ℝ} (hκ : 0 < κ)
    (hneg : ∀ i v, iteratedFDeriv ℝ 2 (logFG ε T z c β) (z i) ![v, v] ≤ -κ * ‖v‖ ^ 2) :
    ∃ (n : ℕ) (e : Fin n ≃ ι) (a : Fin n → ℝ) (κ' : ℝ), IsStrictEquilibrium ε p (fun j => T (z (e j))) a s κ' := by
  obtain ⟨H, -, h1, h2, -, -, h3, -⟩ := h.densities hc hb hβ hβ0
  exact exists_strict_of_velocity hz hc hb hβ hβ0 (h.velocity_eq hc hb hβ hβ0) h1.continuous.measurable h2 h3 hcrit hκ hneg

/-- the density of the target is analytic as soon as that of `β` is -/
theorem IsPair.hasAnalyticDensity (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β)
    (h : IsPair ε (∑ i, ENNReal.ofReal (c i) • Measure.dirac (T (z i))) β s p) (hA : HasAnalyticDensity β) : HasAnalyticDensity p.meas := by
  have hβ0 : β ≠ 0 := fun h0 => by
    have h1 := h.2
    rw [h0, withDensity_zero_left] at h1
    have h2 : p.meas univ = 1 := measure_univ
    rw [h1] at h2
    simp at h2
  obtain ⟨-, K, -, -, h1, h2, -, h3⟩ := h.densities hc hb hβ hβ0
  exact hasAnalyticDensity_withDensity hA h1 h2 h3
end SGF.Cut

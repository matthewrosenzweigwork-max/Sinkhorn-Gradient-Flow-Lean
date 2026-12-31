module
public import SinkhornGradientFlow.Strict.CrossMean
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Continuous differentiability of the velocities at the centers

`u ↦ 𝒱(u)` is `C¹`; manuscript l. 5574–5583. The cross means come from the implicit function theorem, the self means from the
analytic dependence of the optimal self table. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {n : ℕ} {ε : Coeff} {ν : PTwo V} {a : Weights n}

theorem forall_of_ae_discrete (ha : ∀ i, 0 < a.1 i) {u : Fin n → V} {P : V → Prop} (h : ∀ᵐ x ∂(discrete a u).meas, P x)
    (i : Fin n) : P (u i) := forall_of_ae_weightedPoints ha (by rwa [discrete_meas] at h) i

/-- the potentials of the optimal plan solve the system -/
theorem exists_labelSystem_eq_zero (ε : Coeff) (ν : PTwo V) (ha : ∀ i, 0 < a.1 i) (u : Fin n → V) :
    ∃ b, labelSystem ε ν a (u, b) = 0 := by
  have hε := ε.2
  have : NeZero n := ⟨fun h => by subst h; simpa using a.2.2⟩
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  obtain ⟨f, g, h⟩ := exists_isDualPair ε (discrete a u) ν
  have h1 := forall_of_ae_discrete ha h.ae_exp_eq
  have h2 := h.swap.ae_exp_eq
  set t := (∑ i, (Real.log (a.1 i) - f (u i) / ε.1)) / n with ht
  refine ⟨fun i => Real.log (a.1 i) - f (u i) / ε.1 - t, funext fun i => ?_⟩
  have hb : ∑ i, (Real.log (a.1 i) - f (u i) / ε.1 - t) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ht, mul_div_cancel₀ _ hn, sub_self]
  have e : ∀ᵐ y ∂ν.meas, labelProb ε (u, fun i => Real.log (a.1 i) - f (u i) / ε.1 - t) y i =
      a.1 i * Real.exp (-f (u i) / ε.1) * Real.exp ((⟪u i, y⟫ - g y) / ε.1) := by
    filter_upwards [h2] with y hy
    have h3 : ∀ j, Real.exp (⟪u j, y⟫ / ε.1 + (Real.log (a.1 j) - f (u j) / ε.1 - t)) =
        Real.exp (-t) * (a.1 j * Real.exp ((⟪y, u j⟫ - f (u j)) / ε.1)) := fun j => by
      nth_rewrite 2 [← Real.exp_log (ha j)]
      rw [← Real.exp_add, ← Real.exp_add, real_inner_comm]; congr 1; ring
    have h4 : ∑ j, a.1 j * Real.exp ((⟪y, u j⟫ - f (u j)) / ε.1) = Real.exp (g y / ε.1) := by
      rw [← hy.2, discrete_meas, integral_weightedPoints a.2.1]
    simp only [labelProb, softmax, exponentMap_apply, h3]
    rw [← Finset.mul_sum, h4, mul_div_mul_left _ _ (Real.exp_pos _).ne', mul_div_assoc, ← Real.exp_sub, mul_assoc,
      ← Real.exp_add, real_inner_comm]
    congr 2; ring
  simp only [labelSystem, smul_eq_mul, mul_one, hb, mul_zero, add_zero, Pi.zero_apply]
  rw [integral_congr_ae e, integral_const_mul, (h1 i).2, mul_assoc, ← Real.exp_add]
  rw [show -f (u i) / ε.1 + f (u i) / ε.1 = 0 by ring, Real.exp_zero, mul_one, sub_self]

/-- the conditional mean at a center from a solution of the system -/
theorem condMean_eq_of_labelSystem (ha : ∀ i, 0 < a.1 i) {u : Fin n → V} {b : Fin n → ℝ} (h : labelSystem ε ν a (u, b) = 0)
    (i : Fin n) : condMean ε (discrete a u) ν (u i) = (a.1 i)⁻¹ • ∫ y, labelProb ε (u, b) y i • y ∂ν.meas := by
  have hε := ε.2
  have : NeZero n := ⟨fun h => (h ▸ i).elim0⟩
  have h1 := labelSystem_eq_zero h
  set S : V → ℝ := fun y => ∑ j, Real.exp (⟪u j, y⟫ / ε.1 + b j) with hS
  have hS0 : ∀ y, 0 < S y := fun y => sum_exp_pos 0 fun j => ⟪u j, y⟫ / ε.1 + b j
  have hSm : Measurable S := by fun_prop
  set g : V → ℝ := fun y => ε.1 * Real.log (S y) with hg
  have hgm : Measurable g := by fun_prop
  set f : V → ℝ := fun x => ε.1 * Real.log (∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂ν.meas) with hf
  have hfm : Measurable f := (measurable_rowMass ε ν hgm).log.const_mul _
  have e : ∀ j y, Real.exp ((⟪u j, y⟫ - g y) / ε.1) = Real.exp (-b j) * labelProb ε (u, b) y j := fun j y => by
    simp only [labelProb, softmax, exponentMap_apply, hg]
    rw [mul_div_assoc', ← Real.exp_add, sub_div, mul_div_cancel_left₀ _ hε.ne', Real.exp_sub, Real.exp_log (hS0 y)]
    congr 2; ring
  have hZ : ∀ j, ∫ y, Real.exp ((⟪u j, y⟫ - g y) / ε.1) ∂ν.meas = Real.exp (-b j) * a.1 j := fun j => by
    simp only [e]; rw [integral_const_mul, h1]
  have hfu : ∀ j, Real.exp (-f (u j) / ε.1) = Real.exp (b j) * (a.1 j)⁻¹ := fun j => by
    simp only [hf, hZ]
    rw [← mul_neg, mul_div_cancel_left₀ _ hε.ne', Real.exp_neg, Real.exp_log (mul_pos (Real.exp_pos _) (ha j)), mul_inv,
      ← Real.exp_neg, neg_neg]
  have hd : ∀ j y, Real.exp ((⟪u j, y⟫ - f (u j) - g y) / ε.1) = (a.1 j)⁻¹ * labelProb ε (u, b) y j := fun j y => by
    rw [show (⟪u j, y⟫ - f (u j) - g y) / ε.1 = -f (u j) / ε.1 + (⟪u j, y⟫ - g y) / ε.1 by ring, Real.exp_add, hfu, e,
      mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hdual : IsDualPair ε (discrete a u) ν f g := by
    refine ⟨hfm, hgm, isCoupling_withDensity_of_lintegral_eq (by simp) (by fun_prop) ?_ (κ := 1) (ae_of_all _ fun y => ?_)⟩
    · have hm : MeasurableSet {x : V | ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - f x - g y) / ε.1)) ∂ν.meas = 1} :=
        (Measurable.lintegral_prod_right' (f := fun z : V × V => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)))
          (by fun_prop)) (measurableSet_singleton 1)
      rw [discrete_meas, weightedPoints, ae_finsetSum_measure_iff]
      intro j _
      refine Measure.ae_smul_measure ((ae_dirac_iff hm).2 ?_) _
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · simp only [hd]
        rw [integral_const_mul, h1, inv_mul_cancel₀ (ha j).ne', ENNReal.ofReal_one]
      · simp only [hd]
        simpa using (integrable_labelProb_mul (ν := ν) ε (u, b) j (F := fun _ => 1) continuous_const (C := 1) (fun _ => by simp)).const_mul _
      · exact ae_of_all _ fun y => (Real.exp_pos _).le
    · rw [discrete_meas, lintegral_weightedPoints a.1 u (F := fun x => ENNReal.ofReal (Real.exp ((⟪x, y⟫ - f x - g y) / ε.1)))
        (by fun_prop)]
      simp only [hd]
      simp_rw [← ENNReal.ofReal_mul (a.2.1 _), mul_inv_cancel_left₀ (ha _).ne']
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (labelProb_pos ε (u, b) y j).le]
      simp [labelProb, sum_softmax]
  rw [hdual.condMean_eq, rowLaw, integral_tilted, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_smul]
  rw [hZ, e, mul_div_mul_left _ _ (Real.exp_pos _).ne', div_eq_inv_mul]

/-- the cross means at the centers are `C¹` in the centers -/
theorem contDiff_condMean_discrete (ε : Coeff) (ν : PTwo V) (ha : ∀ i, 0 < a.1 i) (i : Fin n) :
    ContDiff ℝ 1 fun u : Fin n → V => condMean ε (discrete a u) ν (u i) := by
  have : NeZero n := ⟨fun h => (h ▸ i).elim0⟩
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  obtain ⟨b, hb⟩ := exists_labelSystem_eq_zero ε ν ha u
  have h1 : ContDiffAt ℝ 1 (labelSystem ε ν a) (u, b) := (contDiff_labelSystem ε ν a).contDiffAt
  have h2 := isInvertible_fderiv_labelSystem ε ν a (u, b)
  have h3 := h1.contDiffAt_implicitFunction one_ne_zero h2
  have h4 : ContDiffAt ℝ 1 (fun u' => (a.1 i)⁻¹ • ∫ y, labelProb ε (u', h1.implicitFunction one_ne_zero h2 u') y i • y ∂ν.meas) u :=
    ((contDiff_integral_labelProb ε ν i).contDiffAt.comp u (contDiffAt_id.prodMk h3)).const_smul _
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h1.eventually_apply_implicitFunction one_ne_zero h2] with u' hu'
  exact condMean_eq_of_labelSystem ha (hu'.trans hb) i

/-- the self means at the centers are `C¹` in the centers -/
theorem contDiff_condMean_discrete_self (ε : Coeff) (ha : ∀ i, 0 < a.1 i) (i : Fin n) :
    ContDiff ℝ 1 fun u : Fin n → V => condMean ε (discrete a u) (discrete a u) (u i) := by
  have hT : ∀ j, ContDiff ℝ 1 fun u : Fin n → V => optimalTable ε a.1 a.1 (fun i j => ⟪u i, u j⟫) i j := fun j =>
    (((contDiff_optimalTable_inner (V := V) ε ha ha a.2.2 a.2.2).1 i j).comp (contDiff_id.prodMk contDiff_id)).of_le le_top
  have e : (fun u : Fin n → V => condMean ε (discrete a u) (discrete a u) (u i)) = fun u : Fin n → V =>
      (a.1 i)⁻¹ • ∑ j, optimalTable ε a.1 a.1 (fun i j => ⟪u i, u j⟫) i j • u j := by
    funext u
    obtain ⟨f, g, h, hf, hg⟩ := exists_isDualPair_weightedPoints (ε := ε) ha ha a.2.2 a.2.2 (discrete_meas a u) (discrete_meas a u)
    rw [h.condMean_eq, forall_of_ae_discrete ha h.ae_rowLaw_eq i, integral_withDensity_eq_integral_toReal_smul
      (by have := h.measurable_right; fun_prop) (ae_of_all _ fun z => ENNReal.ofReal_lt_top), discrete_meas, weightedPoints,
      integral_finsetSum_measure fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (a.2.1 j), ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_smul,
      smul_smul, hf, hg, optimalTable, gibbsTable]
    congr 1
    field_simp [(ha i).ne']
  rw [e]
  exact (ContDiff.sum fun j _ => (hT j).smul (contDiff_pi.1 contDiff_id j)).const_smul _

/-- `𝒱` is `C¹` -/
theorem contDiff_centerVelocity (ε : Coeff) (p : PTwo V) (ha : ∀ i, 0 < a.1 i) : ContDiff ℝ 1 (centerVelocity ε p a) :=
  contDiff_pi.2 fun i => (contDiff_condMean_discrete ε p ha i).sub (contDiff_condMean_discrete_self ε ha i)

end SGF

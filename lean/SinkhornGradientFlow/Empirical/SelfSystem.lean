module
public import SinkhornGradientFlow.Flow.Empirical
public import SinkhornGradientFlow.Plans.Payoff

/-! # The self plan of labelled points as a finite system, for Proposition 3.5

For points `Z_1, …, Z_N`, which may coincide, the self potentials are the solutions `u` of
`N⁻¹ ∑_j e^{(Z_i·Z_j - u_i - u_j)/ε} = 1`; manuscript lines 3395–3420. The payoff is `2 N⁻¹ ∑ u_i`, and it is
the minimum of the dual function. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N] {ε : Coeff}

theorem lintegral_empirical (x : Fin N → V) {F : V → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(empirical x).meas = (N : ℝ≥0∞)⁻¹ * ∑ i, F (x i) := by
  rw [empirical_meas, empiricalMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp_rw [lintegral_dirac' _ hF]

theorem integral_empirical (x : Fin N → V) (F : V → ℝ) :
    ∫ y, F y ∂(empirical x).meas = (N : ℝ)⁻¹ * ∑ i, F (x i) := by
  rw [empirical_meas, empiricalMeasure, integral_smul_measure, integral_finsetSum_measure fun i _ => integrable_dirac (by simp)]
  simp

/-- averages of nonnegative reals as extended nonnegative numbers -/
theorem ofReal_average (F : Fin N → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (N : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (F i) = ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, F i) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun i _ => hF i]

/-- an almost everywhere property of an empirical measure holds at the points -/
theorem forall_of_ae_empirical {x : Fin N → V} {p : V → Prop} (h : ∀ᵐ y ∂(empirical x).meas, p y) (i : Fin N) :
    p (x i) := by
  have h1 : Measure.dirac (x i) ≪ (empirical x).meas := by
    rw [empirical_meas, empiricalMeasure]
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [smul_apply, smul_eq_mul, mul_eq_zero, sum_apply] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N))
    · exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
  simpa using h1.ae_le h

/-- the entry `N² π_ij` of the self table with potentials `u` -/
@[expose] def selfTable (ε : Coeff) (Z : Fin N → V) (u : Fin N → ℝ) (i j : Fin N) : ℝ :=
  Real.exp ((⟪Z i, Z j⟫ - u i - u j) / ε.1)

/-- the row sums -/
@[expose] def selfRow (ε : Coeff) (Z : Fin N → V) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j

theorem selfTable_pos (Z : Fin N → V) (u : Fin N → ℝ) (i j : Fin N) : 0 < selfTable ε Z u i j := Real.exp_pos _

theorem selfTable_comm (Z : Fin N → V) (u : Fin N → ℝ) (i j : Fin N) :
    selfTable ε Z u i j = selfTable ε Z u j i := by
  unfold selfTable; rw [real_inner_comm]; congr 2; ring

/-- the self potentials exist at every set of labelled points -/
theorem exists_selfRow_eq_one (ε : Coeff) (Z : Fin N → V) : ∃ u, selfRow ε Z u = 1 := by
  obtain ⟨f, h⟩ := exists_isDualPair_self ε (empirical Z)
  have hf := h.measurable_left
  refine ⟨fun i => f (Z i), funext fun i => ?_⟩
  have h1 := forall_of_ae_empirical (ae_lintegral_row_eq_one h.measurable_density.ennreal_ofReal h.isCoupling) i
  simp only at h1
  rw [lintegral_empirical Z (F := fun y => ENNReal.ofReal (Real.exp ((⟪Z i, y⟫ - f (Z i) - f y) / ε.1))) (by fun_prop),
    ofReal_average _ fun j => (Real.exp_pos _).le, ENNReal.ofReal_eq_one] at h1
  exact h1

/-- a solution of the finite system is the restriction of a self potential -/
theorem exists_isDualPair_of_selfRow {Z : Fin N → V} {u : Fin N → ℝ} (hu : selfRow ε Z u = 1) :
    ∃ f, IsDualPair ε (empirical Z) (empirical Z) f f ∧ ∀ i, f (Z i) = u i := by
  have hε := ε.2
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set w : V → ℝ := fun x => (N : ℝ)⁻¹ * ∑ j, Real.exp ((⟪x, Z j⟫ - u j) / ε.1) with hw
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hw0 : ∀ x, 0 < w x := fun x => mul_pos (inv_pos.2 hN) (Finset.sum_pos (fun j _ => Real.exp_pos _) hne)
  set f : V → ℝ := fun x => ε.1 * Real.log (w x) with hf
  have hfm : Measurable f := by fun_prop
  have hfu : ∀ i, f (Z i) = u i := by
    intro i
    have h1 : w (Z i) = Real.exp (u i / ε.1) := by
      have h2 := congrFun hu i
      simp only [selfRow, selfTable, Pi.one_apply] at h2
      calc w (Z i) = Real.exp (u i / ε.1) * ((N : ℝ)⁻¹ * ∑ j, Real.exp ((⟪Z i, Z j⟫ - u i - u j) / ε.1)) := by
            simp only [hw]
            rw [mul_left_comm (Real.exp (u i / ε.1)), Finset.mul_sum (a := Real.exp (u i / ε.1))]
            refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
            rw [← Real.exp_add]; congr 1; ring
        _ = _ := by rw [h2, mul_one]
    rw [hf]
    simp only [h1, Real.log_exp]
    field_simp
  have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - f x - f y) / ε.1)) ∂(empirical Z).meas = 1 := by
    intro x
    rw [lintegral_empirical Z (F := fun y => ENNReal.ofReal (Real.exp ((⟪x, y⟫ - f x - f y) / ε.1))) (by fun_prop),
      ofReal_average _ fun j => (Real.exp_pos _).le, ENNReal.ofReal_eq_one]
    have h3 : Real.exp (-f x / ε.1) = (w x)⁻¹ := by
      rw [hf, ← mul_neg, mul_div_cancel_left₀ _ hε.ne', Real.exp_neg, Real.exp_log (hw0 x)]
    calc _ = Real.exp (-f x / ε.1) * w x := by
          simp only [hw]
          rw [mul_left_comm (Real.exp (-f x / ε.1)), Finset.mul_sum (a := Real.exp (-f x / ε.1))]
          refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
          rw [hfu, ← Real.exp_add]; congr 1; ring
      _ = 1 := by rw [h3, inv_mul_cancel₀ (hw0 x).ne']
  refine ⟨f, ⟨hfm, hfm, isCoupling_withDensity_of_lintegral_eq (by simp) (by fun_prop) (ae_of_all _ hrow) (κ := 1)
    (ae_of_all _ fun y => ?_)⟩, hfu⟩
  rw [← hrow y]
  refine lintegral_congr fun x => ?_
  rw [real_inner_comm]
  congr 3; ring

theorem payoff_empirical_self {Z : Fin N → V} {u : Fin N → ℝ} (hu : selfRow ε Z u = 1) :
    payoff ε (empirical Z) (empirical Z) / 2 = (N : ℝ)⁻¹ * ∑ i, u i := by
  obtain ⟨f, h, hf⟩ := exists_isDualPair_of_selfRow hu
  rw [(payoff_spec ε _ _).1 f f h, integral_empirical]
  simp_rw [hf]
  ring

/-- the double average of `a_i P_ij` and of `a_j P_ij` for a symmetric table with row sums one -/
theorem average_selfTable {Z : Fin N → V} {u : Fin N → ℝ} (hu : selfRow ε Z u = 1) (a : Fin N → ℝ) :
    (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * a i = (N : ℝ)⁻¹ * ∑ i, a i ∧
    (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * a j = (N : ℝ)⁻¹ * ∑ i, a i := by
  have h1 : (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j * a i = (N : ℝ)⁻¹ * ∑ i, a i := by
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := congrFun hu i
    simp only [selfRow, Pi.one_apply] at h2
    rw [← Finset.sum_mul, ← mul_assoc, h2, one_mul]
  refine ⟨h1, ?_⟩
  rw [← h1]
  congr 1
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [selfTable_comm]

/-- the dual function of the self problem -/
@[expose] def selfDual (ε : Coeff) (Z : Fin N → V) (u : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, u i + ε.1 / 2 * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j) - ε.1 / 2

theorem selfDual_eq {Z : Fin N → V} {u : Fin N → ℝ} (hu : selfRow ε Z u = 1) :
    selfDual ε Z u = payoff ε (empirical Z) (empirical Z) / 2 := by
  have h1 := (average_selfTable hu fun _ => 1).1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel₀ hN] at h1
  rw [selfDual, h1, payoff_empirical_self hu]; ring

/-- the dual inequality -/
theorem payoff_le_selfDual (Z : Fin N → V) (u : Fin N → ℝ) :
    payoff ε (empirical Z) (empirical Z) / 2 ≤ selfDual ε Z u := by
  have hε := ε.2
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  obtain ⟨w, hw⟩ := exists_selfRow_eq_one ε Z
  rw [← selfDual_eq hw]
  obtain ⟨h1, h2⟩ := average_selfTable hw fun i => (u i - w i) / ε.1
  have h3 : ∀ i j, selfTable ε Z w i j - selfTable ε Z w i j * ((u i - w i) / ε.1) -
      selfTable ε Z w i j * ((u j - w j) / ε.1) ≤ selfTable ε Z u i j := by
    intro i j
    have e : selfTable ε Z u i j = selfTable ε Z w i j * Real.exp (-((u i - w i) / ε.1 + (u j - w j) / ε.1)) := by
      unfold selfTable; rw [← Real.exp_add]; congr 1; ring
    rw [e]
    nlinarith [selfTable_pos (ε := ε) Z w i j, Real.add_one_le_exp (-((u i - w i) / ε.1 + (u j - w j) / ε.1))]
  have h4 : (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, (selfTable ε Z w i j - selfTable ε Z w i j * ((u i - w i) / ε.1) -
      selfTable ε Z w i j * ((u j - w j) / ε.1)) ≤ (N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z u i j := by
    gcongr with i _ j _
    exact h3 i j
  simp only [Finset.sum_sub_distrib, mul_sub] at h4
  rw [h1, h2] at h4
  have h5 : (N : ℝ)⁻¹ * ∑ i, (u i - w i) / ε.1 = ((N : ℝ)⁻¹ * ∑ i, u i - (N : ℝ)⁻¹ * ∑ i, w i) / ε.1 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]; ring
  rw [h5] at h4
  have h6 := mul_le_mul_of_nonneg_left h4 (half_pos hε).le
  have h7 : ε.1 / 2 * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z w i j -
      ((N : ℝ)⁻¹ * ∑ i, u i - (N : ℝ)⁻¹ * ∑ i, w i) / ε.1 - ((N : ℝ)⁻¹ * ∑ i, u i - (N : ℝ)⁻¹ * ∑ i, w i) / ε.1) =
      ε.1 / 2 * ((N : ℝ)⁻¹ * ∑ i, (N : ℝ)⁻¹ * ∑ j, selfTable ε Z w i j) -
        ((N : ℝ)⁻¹ * ∑ i, u i - (N : ℝ)⁻¹ * ∑ i, w i) := by
    field_simp; ring
  rw [h7] at h6
  unfold selfDual
  linarith

end SGF

module
public import SinkhornGradientFlow.Empirical.AnalyticEnergy

/-! # First and exact second derivative of the self payoff of labelled points

Manuscript, lines 3442–3480. The first derivative follows from the maximum property of the self table (the difference of the payoff and the value of a
fixed table has a minimum), so the symmetry of the table is not used. For the second derivative the constraints and the additive form of
`ε log π_{ij} - X_i · X_j` are differentiated in the positions. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.CoverText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {N : ℕ} [NeZero N]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `ε log π_{ij} - X_i · X_j` is a function of `i` plus a function of `j`, written with the four entries -/
theorem selfPlanTable_additive (ε : Coeff) (X : Fin N → V) (i j k l : Fin N) :
    ε.1 * Real.log (selfPlanTable ε X i j) - ⟪X i, X j⟫ =
      (ε.1 * Real.log (selfPlanTable ε X i l) - ⟪X i, X l⟫) + (ε.1 * Real.log (selfPlanTable ε X k j) - ⟪X k, X j⟫) -
        (ε.1 * Real.log (selfPlanTable ε X k l) - ⟪X k, X l⟫) := by
  have hε := ε.2
  have hN := inv_card_pos N i
  have h : ∀ i j, ε.1 * Real.log (selfPlanTable ε X i j) = ε.1 * Real.log ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) + (⟪X i, X j⟫ -
      (potential ε (fun _ : Fin N => (N : ℝ)⁻¹) (fun _ : Fin N => (N : ℝ)⁻¹) fun i j => ⟪X i, X j⟫).1 i -
      (potential ε (fun _ : Fin N => (N : ℝ)⁻¹) (fun _ : Fin N => (N : ℝ)⁻¹) fun i j => ⟪X i, X j⟫).2 j) := fun i j => by
    rw [selfPlanTable, optimalTable, Real.log_mul (by positivity) (gibbsTable_pos ..).ne', gibbsTable, Real.log_exp, mul_add, mul_div_cancel₀ _ hε.ne']
  rw [h, h, h, h]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NeZero N] in
theorem hasFDerivAt_pair (X : Fin N → V) (i j : Fin N) :
    HasFDerivAt (fun X : Fin N → V => ⟪X i, X j⟫) (fderiv ℝ (fun X : Fin N → V => ⟪X i, X j⟫) X) X ∧
      ∀ H : Fin N → V, fderiv ℝ (fun X : Fin N → V => ⟪X i, X j⟫) X H = ⟪H i, X j⟫ + ⟪X i, H j⟫ := by
  have a : ∀ i, HasFDerivAt (fun X : Fin N → V => X i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => V) i) X := fun i => hasFDerivAt_apply i X
  have h := (a i).inner ℝ (a j)
  refine ⟨h.differentiableAt.hasFDerivAt, fun H => ?_⟩
  rw [h.fderiv]
  simp [add_comm]

/-- the first derivative: `Df(X)[H] = ½ E Δ` -/
theorem fderiv_self_payoff (ε : Coeff) (X H : Fin N → V) :
    fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X H =
      1 / 2 * ∑ i, ∑ j, selfPlanTable ε X i j * (⟪H i, X j⟫ + ⟪X i, H j⟫) := by
  set T := selfPlanTable ε X with hT
  have d1 : DifferentiableAt ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X := by
    simpa only [div_eq_mul_inv] using ((analyticOnNhd_payoff_empirical_self (N := N) (V := V) ε X (mem_univ X)).differentiableAt).mul_const (2 : ℝ)⁻¹
  -- the payoff minus the value of the fixed table `T` is minimal at `X`
  have hmin : IsLocalMin (fun Y : Fin N → V => payoff ε (empirical Y) (empirical Y) / 2 - 1 / 2 * ∑ i, ∑ j, T i j * ⟪Y i, Y j⟫) X := by
    refine Eventually.of_forall fun Y => ?_
    have v : ∀ Y : Fin N → V, tableValue ε (fun _ => (N : ℝ)⁻¹) (fun _ => (N : ℝ)⁻¹) (fun i j => ⟪Y i, Y j⟫) T =
        ∑ i, ∑ j, T i j * ⟪Y i, Y j⟫ - ∑ i, ∑ j, T i j * (ε.1 * Real.log (T i j / ((N : ℝ)⁻¹ * (N : ℝ)⁻¹))) := fun Y => by
      simp only [tableValue, mul_sub, Finset.sum_sub_distrib]
    have h1 := ((selfPlanTable_spec ε Y).1.2 T (selfPlanTable_spec ε X).1.1).1
    have h2 := (selfPlanTable_spec ε Y).2.2
    have h3 := (selfPlanTable_spec ε X).2.2
    rw [← h2, v Y] at h1
    rw [← hT, v X] at h3
    dsimp only
    linarith
  have d2 : HasFDerivAt (fun Y : Fin N → V => 1 / 2 * ∑ i, ∑ j, T i j * ⟪Y i, Y j⟫)
      ((1 / 2 : ℝ) • ∑ i, ∑ j, T i j • fderiv ℝ (fun X : Fin N → V => ⟪X i, X j⟫) X) X :=
    (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_pair X i j).1.const_mul (T i j)).const_mul (1 / 2)
  have h0 := hmin.hasFDerivAt_eq_zero (d1.hasFDerivAt.sub d2)
  have h1 := DFunLike.congr_fun (sub_eq_zero.1 h0) H
  rw [h1]
  simp [_root_.sum_apply, (hasFDerivAt_pair X _ _).2]

/-- **l. 3442-3480**: the first derivative and the exact second derivative of the self payoff; `Z = P Δ` is the
projection onto the functions with vanishing conditional means -/
theorem self_payoff_hessian (ε : Coeff) {N : ℕ} [NeZero N] (X H : Fin N → V) :
    let π := selfPlanTable ε X
    let Δ (i j : Fin N) : ℝ := ⟪H i, X j⟫ + ⟪X i, H j⟫
    let mean0 (Z : Fin N → Fin N → ℝ) : Prop := (∀ i, ∑ j, π i j * Z i j = 0) ∧ ∀ j, ∑ i, π i j * Z i j = 0
    fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X H = 1 / 2 * ∑ i, ∑ j, π i j * Δ i j ∧
    ∃! Z : Fin N → Fin N → ℝ, mean0 Z ∧ (∀ Z', mean0 Z' → ∑ i, ∑ j, π i j * ((Δ i j - Z i j) * Z' i j) = 0) ∧
      (∀ i j, ε.1 * fderiv ℝ (fun X : Fin N → V => Real.log (selfPlanTable ε X i j)) X H = Z i j) ∧
      iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] =
        ∑ i, ∑ j, π i j * ⟪H i, H j⟫ + (2 * ε.1)⁻¹ * ∑ i, ∑ j, π i j * Z i j ^ 2 := by
  intro π Δ mean0
  have hε := ε.2
  refine ⟨fderiv_self_payoff ε X H, ?_⟩
  obtain ⟨pos, an⟩ := selfPlanTable_pos_analytic (V := V) (N := N) ε
  have dT : ∀ (X : Fin N → V) i j, DifferentiableAt ℝ (fun X : Fin N → V => selfPlanTable ε X i j) X := fun X i j => (an i j X (mem_univ X)).differentiableAt
  have dL : ∀ i j, DifferentiableAt ℝ (fun X : Fin N → V => Real.log (selfPlanTable ε X i j)) X := fun i j => (dT X i j).log (pos X i j).ne'
  set Z : Fin N → Fin N → ℝ := fun i j => ε.1 * fderiv ℝ (fun X : Fin N → V => Real.log (selfPlanTable ε X i j)) X H with hZ
  -- the derivative of the table is `π Z / ε`
  have dZ : ∀ i j, ε.1 * fderiv ℝ (fun X : Fin N → V => selfPlanTable ε X i j) X H = π i j * Z i j := fun i j => by
    have h := ((dT X i j).hasFDerivAt.log (pos X i j).ne').fderiv
    have p := (pos X i j).ne'
    simp only [hZ, h, smul_apply, smul_eq_mul, π]
    field_simp
  -- the constraints
  have mZ : mean0 Z := by
    have s : ∀ e : Fin N → Fin N × Fin N, (∀ Y : Fin N → V, ∑ j, selfPlanTable ε Y (e j).1 (e j).2 = (N : ℝ)⁻¹) →
        ∑ j, π (e j).1 (e j).2 * Z (e j).1 (e j).2 = 0 := fun e he => by
      have h1 : HasFDerivAt (fun Y : Fin N → V => ∑ j, selfPlanTable ε Y (e j).1 (e j).2)
          (∑ j, fderiv ℝ (fun Y : Fin N → V => selfPlanTable ε Y (e j).1 (e j).2) X) X := HasFDerivAt.fun_sum fun j _ => (dT X _ _).hasFDerivAt
      rw [funext he] at h1
      have h2 := DFunLike.congr_fun (h1.unique (hasFDerivAt_const _ X)) H
      rw [_root_.sum_apply, zero_apply] at h2
      simp only [← dZ, ← Finset.mul_sum, h2, mul_zero]
    exact ⟨fun i => s (fun j => (i, j)) fun Y => (selfPlanTable_spec ε Y).1.1.2.1 i, fun j => s (fun i => (i, j)) fun Y => (selfPlanTable_spec ε Y).1.1.2.2 j⟩
  -- `Δ - Z` is a function of `i` plus a function of `j`
  have o : Fin N := ⟨0, NeZero.pos N⟩
  have dc : ∀ i j, HasFDerivAt (fun Y : Fin N → V => ε.1 * Real.log (selfPlanTable ε Y i j) - ⟪Y i, Y j⟫)
      (ε.1 • fderiv ℝ (fun Y : Fin N → V => Real.log (selfPlanTable ε Y i j)) X - fderiv ℝ (fun Y : Fin N → V => ⟪Y i, Y j⟫) X) X := fun i j =>
    ((dL i j).hasFDerivAt.const_mul ε.1).sub (hasFDerivAt_pair X i j).1
  have add : ∀ i j, Δ i j - Z i j = (Δ i o - Z i o) + (Δ o j - Z o j - (Δ o o - Z o o)) := fun i j => by
    have h1 := ((dc i o).add (dc o j)).sub (dc o o)
    have h2 := dc i j
    rw [funext fun Y : Fin N → V => selfPlanTable_additive ε Y i j o o] at h2
    have h3 := DFunLike.congr_fun (h2.unique h1) H
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, (hasFDerivAt_pair X _ _).2] at h3
    simp only [hZ, Δ]
    linarith
  have orth : ∀ Z', mean0 Z' → ∑ i, ∑ j, π i j * ((Δ i j - Z i j) * Z' i j) = 0 := fun Z' h => by
    have e : ∑ i, ∑ j, π i j * ((Δ i j - Z i j) * Z' i j) = ∑ i, (Δ i o - Z i o) * ∑ j, π i j * Z' i j +
        ∑ j, (Δ o j - Z o j - (Δ o o - Z o o)) * ∑ i, π i j * Z' i j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j i => (Δ o j - Z o j - (Δ o o - Z o o)) * (π i j * Z' i j)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add i j]; ring
    rw [e]
    simp [h.1, h.2]
  -- the second derivative
  have key : iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] =
      ∑ i, ∑ j, π i j * ⟪H i, H j⟫ + (2 * ε.1)⁻¹ * ∑ i, ∑ j, π i j * Z i j ^ 2 := by
    have c2 : ContDiff ℝ 2 fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2 := by
      have := (analyticOnNhd_payoff_empirical_self (N := N) (V := V) ε).contDiffOn (n := 2) uniqueDiffOn_univ
      exact (contDiffOn_univ.1 this).div_const 2
    have h1 : iteratedFDeriv ℝ 2 (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) X ![H, H] =
        fderiv ℝ (fun Y => fderiv ℝ (fun X : Fin N → V => payoff ε (empirical X) (empirical X) / 2) Y H) X H := by
      rw [iteratedFDeriv_two_apply]
      have d := ((c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) X
      rw [fderiv_clm_apply d (differentiableAt_const H)]
      simp
    have dD : ∀ i j, HasFDerivAt (fun Y : Fin N → V => ⟪H i, Y j⟫ + ⟪Y i, H j⟫)
        (fderiv ℝ (fun Y : Fin N → V => ⟪H i, Y j⟫ + ⟪Y i, H j⟫) X) X ∧ fderiv ℝ (fun Y : Fin N → V => ⟪H i, Y j⟫ + ⟪Y i, H j⟫) X H = 2 * ⟪H i, H j⟫ := fun i j => by
      have a : ∀ i, HasFDerivAt (fun X : Fin N → V => X i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => V) i) X := fun i => hasFDerivAt_apply i X
      have h := ((hasFDerivAt_const (H i) X).inner ℝ (a j)).fun_add ((a i).inner ℝ (hasFDerivAt_const (H j) X))
      refine ⟨h.differentiableAt.hasFDerivAt, ?_⟩
      rw [h.fderiv]
      simp; ring
    have h2 : HasFDerivAt (fun Y : Fin N → V => 1 / 2 * ∑ i, ∑ j, selfPlanTable ε Y i j * (⟪H i, Y j⟫ + ⟪Y i, H j⟫)) _ X :=
      (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => (dT X i j).hasFDerivAt.mul (dD i j).1).const_mul (1 / 2)
    rw [h1, funext fun Y => fderiv_self_payoff ε Y H, h2.fderiv]
    simp only [smul_apply, _root_.sum_apply, add_apply, smul_eq_mul, (dD _ _).2]
    have z2 : ∑ i, ∑ j, π i j * Z i j ^ 2 = ∑ i, ∑ j, π i j * (Δ i j * Z i j) := by
      have := orth Z mZ
      rw [← sub_eq_zero, ← neg_eq_zero, ← this, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [z2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : fderiv ℝ (fun X : Fin N → V => selfPlanTable ε X i j) X H = π i j * Z i j / ε.1 := by
      rw [← dZ, mul_div_cancel_left₀ _ hε.ne']
    rw [h3]
    simp only [π, Δ]
    field_simp
  exact ⟨Z, ⟨mZ, orth, fun _ _ => rfl, key⟩, fun Z' h => funext fun i => funext fun j => (h.2.2.1 i j).symm⟩

end SGF.CoverText

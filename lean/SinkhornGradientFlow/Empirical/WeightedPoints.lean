module
public import SinkhornGradientFlow.Empirical.OptimalTable
public import SinkhornGradientFlow.Plans.Payoff
public import SinkhornGradientFlow.Flow.Empirical

/-! # Optimal plans between weighted points are optimal tables of the labels

For `q = ∑ a_i δ_{x_i}` and `ν = ∑ b_j δ_{y_j}`, where points may coincide, the optimal plan is the image of the optimal
table for `c_ij = x_i·y_j`, and the payoff is the value of that table; manuscript lines 2829–2848 and 8186–8193. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {I J : Type} [Fintype I] [Fintype J] {ε : Coeff}

/-- `∑ a_i δ_{x_i}` -/
@[expose] def weightedPoints {S : Type*} [MeasurableSpace S] (a : I → ℝ) (x : I → S) : Measure S :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i)

theorem lintegral_weightedPoints {S : Type*} [MeasurableSpace S] (a : I → ℝ) (x : I → S) {F : S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F s ∂weightedPoints a x = ∑ i, ENNReal.ofReal (a i) * F (x i) := by
  rw [weightedPoints, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hF, smul_eq_mul]

theorem integral_weightedPoints {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (x : I → V) (F : V → ℝ) :
    ∫ s, F s ∂weightedPoints a x = ∑ i, a i * F (x i) := by
  rw [weightedPoints, integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha i), smul_eq_mul]

theorem empirical_eq_weightedPoints {N : ℕ} [NeZero N] (X : Fin N → V) :
    (empirical X).meas = weightedPoints (fun _ => (N : ℝ)⁻¹) X := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [empirical_meas, empiricalMeasure, weightedPoints, ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast, Finset.smul_sum]

theorem sum_inv_card (N : ℕ) [NeZero N] : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by
  simp [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N) : (N : ℝ) ≠ 0)]

section
variable {a : I → ℝ} {b : J → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1)
  {q ν : PTwo V} {x : I → V} {y : J → V} (hq : q.meas = weightedPoints a x) (hν : ν.meas = weightedPoints b y)
include ha hb ha1 hb1 hq hν

/-- the potentials of the labels are restrictions of a dual pair -/
theorem exists_isDualPair_weightedPoints : ∃ f g, IsDualPair ε q ν f g ∧
    (∀ i, f (x i) = (potential ε a b fun i j => ⟪x i, y j⟫).1 i) ∧
      ∀ j, g (y j) = (potential ε a b fun i j => ⟪x i, y j⟫).2 j := by
  have hε := ε.2
  obtain ⟨h1, h2, -⟩ := isPotential_potential ε ha hb ha1 hb1 fun i j => ⟪x i, y j⟫
  set w := potential ε a b fun i j => ⟪x i, y j⟫ with hw
  have nI : (Finset.univ : Finset I).Nonempty := Finset.ne_empty_iff_nonempty.1 fun h0 => by
    rw [h0, Finset.sum_empty] at ha1; exact zero_ne_one ha1
  have nJ : (Finset.univ : Finset J).Nonempty := Finset.ne_empty_iff_nonempty.1 fun h0 => by
    rw [h0, Finset.sum_empty] at hb1; exact zero_ne_one hb1
  set zf : V → ℝ := fun s => ∑ j, b j * Real.exp ((⟪s, y j⟫ - w.2 j) / ε.1) with hzf
  set zg : V → ℝ := fun t => ∑ i, a i * Real.exp ((⟪x i, t⟫ - w.1 i) / ε.1) with hzg
  have zf0 : ∀ s, 0 < zf s := fun s => Finset.sum_pos (fun j _ => mul_pos (hb j) (Real.exp_pos _)) nJ
  have zg0 : ∀ t, 0 < zg t := fun t => Finset.sum_pos (fun i _ => mul_pos (ha i) (Real.exp_pos _)) nI
  set f : V → ℝ := fun s => ε.1 * Real.log (zf s) with hf
  set g : V → ℝ := fun t => ε.1 * Real.log (zg t) with hg
  have hfm : Measurable f := by fun_prop
  have hgm : Measurable g := by fun_prop
  have hfx : ∀ i, f (x i) = w.1 i := fun i => by
    have h3 : zf (x i) = Real.exp (w.1 i / ε.1) := by
      calc zf (x i) = Real.exp (w.1 i / ε.1) * ∑ j, b j * gibbsTable ε (fun i j => ⟪x i, y j⟫) w i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [gibbsTable, mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ = _ := by rw [h1, mul_one]
    simp only [hf, h3, Real.log_exp]
    field_simp
  have hgy : ∀ j, g (y j) = w.2 j := fun j => by
    have h3 : zg (y j) = Real.exp (w.2 j / ε.1) := by
      calc zg (y j) = Real.exp (w.2 j / ε.1) * ∑ i, a i * gibbsTable ε (fun i j => ⟪x i, y j⟫) w i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [gibbsTable, mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ = _ := by rw [h2, mul_one]
    simp only [hg, h3, Real.log_exp]
    field_simp
  have ef : ∀ s, Real.exp (-f s / ε.1) = (zf s)⁻¹ := fun s => by
    simp only [hf]; rw [← mul_neg, mul_div_cancel_left₀ _ hε.ne', Real.exp_neg, Real.exp_log (zf0 s)]
  have eg : ∀ t, Real.exp (-g t / ε.1) = (zg t)⁻¹ := fun t => by
    simp only [hg]; rw [← mul_neg, mul_div_cancel_left₀ _ hε.ne', Real.exp_neg, Real.exp_log (zg0 t)]
  refine ⟨f, g, ⟨hfm, hgm, isCoupling_withDensity_of_lintegral_eq (by simp) (by fun_prop) (ae_of_all _ fun s => ?_)
    (κ := 1) (ae_of_all _ fun t => ?_)⟩, hfx, hgy⟩
  · rw [hν, lintegral_weightedPoints b y (F := fun t => ENNReal.ofReal (Real.exp ((⟪s, t⟫ - f s - g t) / ε.1))) (by fun_prop)]
    simp_rw [← ENNReal.ofReal_mul (hb _).le]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hb j).le (Real.exp_pos _).le, ENNReal.ofReal_eq_one]
    calc _ = Real.exp (-f s / ε.1) * zf s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hgy, mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ = 1 := by rw [ef, inv_mul_cancel₀ (zf0 s).ne']
  · rw [hq, lintegral_weightedPoints a x (F := fun s => ENNReal.ofReal (Real.exp ((⟪s, t⟫ - f s - g t) / ε.1))) (by fun_prop)]
    simp_rw [← ENNReal.ofReal_mul (ha _).le]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha i).le (Real.exp_pos _).le, ENNReal.ofReal_eq_one]
    calc _ = Real.exp (-g t / ε.1) * zg t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hfx, mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ = 1 := by rw [eg, inv_mul_cancel₀ (zg0 t).ne']

/-- the payoff is the value of the optimal table of the labels -/
theorem payoff_eq_tableValue : payoff ε q ν =
    tableValue ε a b (fun i j => ⟪x i, y j⟫) (optimalTable ε a b fun i j => ⟪x i, y j⟫) := by
  obtain ⟨f, g, h, hf, hg⟩ := exists_isDualPair_weightedPoints (ε := ε) ha hb ha1 hb1 hq hν
  rw [tableValue_optimalTable ε ha hb ha1 hb1, (payoff_spec ε q ν).1 f g h, hq, hν,
    integral_weightedPoints fun i => (ha i).le, integral_weightedPoints fun j => (hb j).le]
  simp_rw [hf, hg]

/-- the optimal plan is the image of the optimal table of the labels -/
theorem optimalPlan_eq_weightedPoints : optimalPlan ε q ν =
    weightedPoints (fun z : I × J => optimalTable ε a b (fun i j => ⟪x i, y j⟫) z.1 z.2) fun z => (x z.1, y z.2) := by
  obtain ⟨f, g, h, hf, hg⟩ := exists_isDualPair_weightedPoints (ε := ε) ha hb ha1 hb1 hq hν
  have hfm := h.measurable_left
  have hgm := h.measurable_right
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mF : Measurable fun z : V × V => ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / ε.1)) * F z := by fun_prop
  rw [h.optimalPlan_eq, lintegral_withDensity_eq_lintegral_mul _ h.measurable_density.ennreal_ofReal hF,
    lintegral_weightedPoints _ _ hF, Fintype.sum_prod_type]
  refine (lintegral_prod _ mF.aemeasurable).trans ?_
  have hν' : SFinite (weightedPoints b y) := hν ▸ inferInstance
  rw [hq, hν, lintegral_weightedPoints a x (Measurable.lintegral_prod_right' mF)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_weightedPoints b y (F := fun t => ENNReal.ofReal (Real.exp ((⟪x i, t⟫ - f (x i) - g t) / ε.1)) * F (x i, t))
    (by fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf, hg, optimalTable, ENNReal.ofReal_mul (mul_pos (ha i) (hb j)).le, ENNReal.ofReal_mul (ha i).le, gibbsTable]
  ring

end

/-- the optimal table of positions and its value are real analytic in all positions, for fixed weights -/
theorem contDiff_optimalTable_inner (ε : Coeff) {a : I → ℝ} {b : J → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1) :
    (∀ i j, ContDiff ℝ ω fun z : (I → V) × (J → V) => optimalTable ε a b (fun i j => ⟪z.1 i, z.2 j⟫) i j) ∧
      ContDiff ℝ ω fun z : (I → V) × (J → V) =>
        tableValue ε a b (fun i j => ⟪z.1 i, z.2 j⟫) (optimalTable ε a b fun i j => ⟪z.1 i, z.2 j⟫) := by
  have h1 : ContDiff ℝ ω fun z : (I → V) × (J → V) => fun i j => ⟪z.1 i, z.2 j⟫ :=
    contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
      (contDiff_pi.1 contDiff_fst i).inner ℝ (contDiff_pi.1 contDiff_snd j)
  obtain ⟨h2, h3⟩ := contDiff_optimalTable ε ha hb ha1 hb1
  exact ⟨fun i j => (h2 i j).comp h1, h3.comp h1⟩

end SGF

module
public import SinkhornGradientFlow.Defs.Basic
import SinkhornGradientFlow.Plans.Potentials

/-! # Entropic transport between two finite sets of labels

For positive weights `a`, `b` of total mass one and a matrix `c`, the potentials `(u,v)` of the optimal table
`a_i b_j e^{(c_ij - u_i - v_j)/ε}`, normalized by `∑ a_i u_i = ∑ b_j v_j`, are real analytic functions of `c`; manuscript
lines 3412–3424 and 8186–8197. The labels need not correspond to distinct points. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {I J : Type} [Fintype I] [Fintype J]

/-- `e^{(c_ij - u_i - v_j)/ε}`, the table divided by the product of the weights -/
def gibbsTable (ε : Coeff) (c : I → J → ℝ) (w : (I → ℝ) × (J → ℝ)) (i : I) (j : J) : ℝ :=
  Real.exp ((c i j - w.1 i - w.2 j) / ε.1)

theorem gibbsTable_pos (ε : Coeff) (c : I → J → ℝ) (w : (I → ℝ) × (J → ℝ)) (i : I) (j : J) : 0 < gibbsTable ε c w i j :=
  Real.exp_pos _

/-- the potentials `w = (u,v)` of the optimal table: the two marginals and the normalization -/
def IsPotential (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (c : I → J → ℝ) (w : (I → ℝ) × (J → ℝ)) : Prop :=
  (∀ i, ∑ j, b j * gibbsTable ε c w i j = 1) ∧ (∀ j, ∑ i, a i * gibbsTable ε c w i j = 1) ∧
    ∑ i, a i * w.1 i = ∑ j, b j * w.2 j

section system
variable {ε : Coeff} {a : I → ℝ} {b : J → ℝ}

/-- the potentials exist -/
theorem exists_isPotential (ε : Coeff) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1)
    (c : I → J → ℝ) : ∃ w, IsPotential ε a b c w := by
  have hε := ε.2
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSpace J := ⊤
  have wt : ∀ {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] {d : K → ℝ}, (∀ k, 0 < d k) → ∑ k, d k = 1 →
      IsProbabilityMeasure (∑ k, ENNReal.ofReal (d k) • Measure.dirac k) := fun {K _ _ _ d} hd hd1 => ⟨by
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (hd k).le, hd1, ENNReal.ofReal_one]⟩
  have li : ∀ {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] (d : K → ℝ) (F : K → ℝ≥0∞),
      ∫⁻ k, F k ∂(∑ k, ENNReal.ofReal (d k) • Measure.dirac k) = ∑ k, ENNReal.ofReal (d k) * F k := fun d F => by
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have at_ : ∀ {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] {d : K → ℝ}, (∀ k, 0 < d k) →
      ∀ {p : K → Prop}, (∀ᵐ k ∂(∑ k, ENNReal.ofReal (d k) • Measure.dirac k), p k) → ∀ k, p k := fun {K _ _ _ d} hd {p} h k => by
    have h1 : Measure.dirac k ≪ ∑ k, ENNReal.ofReal (d k) • Measure.dirac k := by
      refine Measure.AbsolutelyContinuous.mk fun s _ h0 => ?_
      rw [sum_apply] at h0
      have h2 := (Finset.sum_eq_zero_iff.1 h0) k (Finset.mem_univ k)
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at h2
      exact h2.resolve_left (ENNReal.ofReal_pos.2 (hd k)).ne'
    simpa using h1.ae_le h
  set μ : Measure I := ∑ i, ENNReal.ofReal (a i) • Measure.dirac i with hμ
  set ν : Measure J := ∑ j, ENNReal.ofReal (b j) • Measure.dirac j with hν
  have : IsProbabilityMeasure μ := wt ha ha1
  have : IsProbabilityMeasure ν := wt hb hb1
  -- a constant makes the cost nonnegative
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i j, c i j ≤ M := by
    obtain ⟨M, hM⟩ := Set.Finite.bddAbove (Set.finite_range fun z : I × J => c z.1 z.2)
    exact ⟨M, fun i j => hM ⟨(i, j), rfl⟩⟩
  obtain ⟨φ, ψ, hφ, hψ, h⟩ := exists_potentials (μ := μ) (ν := ν) (c := fun z : I × J => (M - c z.1 z.2) / ε.1)
    (measurable_of_finite _) (fun z => div_nonneg (sub_nonneg.2 (hM _ _)) hε.le) .of_finite
  have hm : Measurable fun z : I × J => ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 - (M - c z.1 z.2) / ε.1)) :=
    measurable_of_finite _
  have r1 := at_ ha (ae_lintegral_row_eq_one hm h)
  have r2 := at_ hb (ae_lintegral_col_eq_one hm h)
  simp only [hν, hμ, li] at r1 r2
  -- the normalization
  set u₀ : I → ℝ := fun i => -(ε.1 * φ i) with hu₀
  set v₀ : J → ℝ := fun j => M - ε.1 * ψ j with hv₀
  set t := (∑ i, a i * u₀ i - ∑ j, b j * v₀ j) / 2 with ht
  have e : ∀ i j, gibbsTable ε c (fun i => u₀ i - t, fun j => v₀ j + t) i j =
      Real.exp (φ i + ψ j - (M - c i j) / ε.1) := fun i j => by
    unfold gibbsTable; congr 1; simp only [hu₀, hv₀]; field_simp; ring
  refine ⟨(fun i => u₀ i - t, fun j => v₀ j + t), fun i => ?_, fun j => ?_, ?_⟩
  · have h1 := r1 i
    simp_rw [← ENNReal.ofReal_mul (hb _).le] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hb j).le (Real.exp_pos _).le, ENNReal.ofReal_eq_one] at h1
    simp_rw [e]; exact h1
  · have h1 := r2 j
    simp_rw [← ENNReal.ofReal_mul (ha _).le] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha i).le (Real.exp_pos _).le, ENNReal.ofReal_eq_one] at h1
    simp_rw [e]; exact h1
  · simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ha1, hb1]
    rw [ht]; ring

/-- double sums against a table with the marginals `a` and `b` -/
theorem sum_table_mul_add {π : I → J → ℝ} (h1 : ∀ i, ∑ j, π i j = a i) (h2 : ∀ j, ∑ i, π i j = b j) (u : I → ℝ) (v : J → ℝ) :
    ∑ i, ∑ j, π i j * (u i + v j) = ∑ i, a i * u i + ∑ j, b j * v j := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, h1]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, h2]

theorem IsPotential.marginals {c : I → J → ℝ} {w : (I → ℝ) × (J → ℝ)} (h : IsPotential ε a b c w) :
    (∀ i, ∑ j, a i * b j * gibbsTable ε c w i j = a i) ∧ ∀ j, ∑ i, a i * b j * gibbsTable ε c w i j = b j := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp_rw [mul_assoc]; rw [← Finset.mul_sum, h.1, mul_one]
  · simp_rw [mul_right_comm (a _) (b j)]; rw [← Finset.sum_mul, h.2.1, one_mul]

/-- a pair of functions with constant sum and the normalization vanishes -/
theorem eq_zero_of_add_eq_zero (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1) {u : I → ℝ} {v : J → ℝ}
    (h : ∀ i j, u i + v j = 0) (hn : ∑ i, a i * u i = ∑ j, b j * v j) : (∀ i, u i = 0) ∧ ∀ j, v j = 0 := by
  have h1 : ∀ i, u i = -∑ j, b j * v j := fun i => by
    have : ∑ j, b j * (u i + v j) = 0 := Finset.sum_eq_zero fun j _ => by rw [h, mul_zero]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hb1, one_mul] at this
    linarith
  have h2 : ∑ i, a i * u i = -∑ j, b j * v j := by
    rw [Finset.sum_congr rfl fun i _ => by rw [h1 i], ← Finset.sum_mul, ha1, one_mul]
  have h3 : ∑ j, b j * v j = 0 := by linarith
  have h4 : ∀ i, u i = 0 := fun i => by rw [h1, h3, neg_zero]
  refine ⟨h4, fun j => ?_⟩
  have hne : (Finset.univ : Finset I).Nonempty := Finset.ne_empty_iff_nonempty.1 fun h0 => by
    rw [h0, Finset.sum_empty] at ha1; exact zero_ne_one ha1
  obtain ⟨i, -⟩ := hne
  have := h i j
  rw [h4] at this
  linarith

/-- the potentials are unique -/
theorem IsPotential.eq (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1)
    {c : I → J → ℝ} {w w' : (I → ℝ) × (J → ℝ)} (h : IsPotential ε a b c w) (h' : IsPotential ε a b c w') : w = w' := by
  have hε := ε.2
  set d : I → J → ℝ := fun i j => (w'.1 i - w.1 i) + (w'.2 j - w.2 j) with hd
  -- the monotonicity of the exponential
  have h0 : ∀ i j, 0 ≤ a i * b j * ((gibbsTable ε c w i j - gibbsTable ε c w' i j) * d i j) ∧
      (a i * b j * ((gibbsTable ε c w i j - gibbsTable ε c w' i j) * d i j) = 0 → d i j = 0) := by
    intro i j
    have e : gibbsTable ε c w i j = gibbsTable ε c w' i j * Real.exp (d i j / ε.1) := by
      unfold gibbsTable; rw [← Real.exp_add]; congr 1; simp only [hd]; ring
    have h1 : 0 ≤ (Real.exp (d i j / ε.1) - 1) * d i j ∧ ((Real.exp (d i j / ε.1) - 1) * d i j = 0 → d i j = 0) := by
      rcases lt_trichotomy (d i j) 0 with hs | hs | hs
      · have : Real.exp (d i j / ε.1) < 1 := by
          rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (div_neg_of_neg_of_pos hs hε)
        have := mul_pos_of_neg_of_neg (sub_neg.2 this) hs
        exact ⟨this.le, fun h => absurd h this.ne'⟩
      · rw [hs]; simp
      · have : 1 < Real.exp (d i j / ε.1) := Real.one_lt_exp_iff.2 (div_pos hs hε)
        have := mul_pos (sub_pos.2 this) hs
        exact ⟨this.le, fun h => absurd h this.ne'⟩
    have h2 : 0 < a i * b j * gibbsTable ε c w' i j := mul_pos (mul_pos (ha i) (hb j)) (gibbsTable_pos ..)
    have h3 : a i * b j * ((gibbsTable ε c w i j - gibbsTable ε c w' i j) * d i j) =
        a i * b j * gibbsTable ε c w' i j * ((Real.exp (d i j / ε.1) - 1) * d i j) := by rw [e]; ring
    rw [h3]
    exact ⟨mul_nonneg h2.le h1.1, fun h => h1.2 ((mul_eq_zero.1 h).resolve_left h2.ne')⟩
  have h4 : ∑ i, ∑ j, a i * b j * ((gibbsTable ε c w i j - gibbsTable ε c w' i j) * d i j) = 0 := by
    have m := sum_table_mul_add h.marginals.1 h.marginals.2 (fun i => w'.1 i - w.1 i) fun j => w'.2 j - w.2 j
    have m' := sum_table_mul_add h'.marginals.1 h'.marginals.2 (fun i => w'.1 i - w.1 i) fun j => w'.2 j - w.2 j
    rw [← sub_self (∑ i, a i * (w'.1 i - w.1 i) + ∑ j, b j * (w'.2 j - w.2 j))]
    nth_rewrite 1 [← m]
    rw [← m', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hd]; ring
  have h5 : ∀ i j, d i j = 0 := fun i j => by
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => (h0 i j).1).1 h4 i (Finset.mem_univ i)
    exact (h0 i j).2 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => (h0 i j).1).1 h6 j (Finset.mem_univ j))
  have h6 : ∑ i, a i * (w'.1 i - w.1 i) = ∑ j, b j * (w'.2 j - w.2 j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, h.2.2, h'.2.2]
  obtain ⟨h7, h8⟩ := eq_zero_of_add_eq_zero ha1 hb1 h5 h6
  exact Prod.ext (funext fun i => (sub_eq_zero.1 (h7 i)).symm) (funext fun j => (sub_eq_zero.1 (h8 j)).symm)

end system

/-! ### analytic dependence on the matrix -/

/-- the two marginals together with the normalization -/
def gibbsSystem (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (z : (I → J → ℝ) × ((I → ℝ) × (J → ℝ))) : (I → ℝ) × (J → ℝ) :=
  (fun i => ∑ j, b j * gibbsTable ε z.1 z.2 i j - (∑ i, a i * z.2.1 i - ∑ j, b j * z.2.2 j),
    fun j => ∑ i, a i * gibbsTable ε z.1 z.2 i j + (∑ i, a i * z.2.1 i - ∑ j, b j * z.2.2 j))

section analytic
variable {ε : Coeff} {a : I → ℝ} {b : J → ℝ}

theorem gibbsSystem_eq_one_iff (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1) (c : I → J → ℝ) (w : (I → ℝ) × (J → ℝ)) :
    gibbsSystem ε a b (c, w) = (1, 1) ↔ IsPotential ε a b c w := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · set g := ∑ i, a i * w.1 i - ∑ j, b j * w.2 j with hg
    have h1 : ∀ i, ∑ j, b j * gibbsTable ε c w i j = 1 + g := fun i => by
      have := congrFun (congrArg Prod.fst h) i
      simp only [gibbsSystem, Pi.one_apply] at this
      linarith
    have h2 : ∀ j, ∑ i, a i * gibbsTable ε c w i j = 1 - g := fun j => by
      have := congrFun (congrArg Prod.snd h) j
      simp only [gibbsSystem, Pi.one_apply] at this
      linarith
    have h3 : ∑ i, a i * ∑ j, b j * gibbsTable ε c w i j = ∑ j, b j * ∑ i, a i * gibbsTable ε c w i j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [h1, h2, ← Finset.sum_mul, ha1, hb1] at h3
    have h4 : g = 0 := by linarith
    refine ⟨fun i => by rw [h1, h4, add_zero], fun j => by rw [h2, h4, sub_zero], ?_⟩
    linarith
  · obtain ⟨h1, h2, h3⟩ := h
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp only [gibbsSystem, h1, h3, sub_self, sub_zero, Pi.one_apply]
    · simp only [gibbsSystem, h2, h3, sub_self, add_zero, Pi.one_apply]

theorem contDiff_gibbsTable (ε : Coeff) (i : I) (j : J) :
    ContDiff ℝ ω fun z : (I → J → ℝ) × ((I → ℝ) × (J → ℝ)) => gibbsTable ε z.1 z.2 i j := by
  unfold gibbsTable
  have h1 : ContDiff ℝ ω fun z : (I → J → ℝ) × ((I → ℝ) × (J → ℝ)) => z.1 i j :=
    contDiff_pi.1 (contDiff_pi.1 contDiff_fst i) j
  have h2 : ContDiff ℝ ω fun z : (I → J → ℝ) × ((I → ℝ) × (J → ℝ)) => z.2.1 i :=
    contDiff_pi.1 (contDiff_fst.comp contDiff_snd) i
  have h3 : ContDiff ℝ ω fun z : (I → J → ℝ) × ((I → ℝ) × (J → ℝ)) => z.2.2 j :=
    contDiff_pi.1 (contDiff_snd.comp contDiff_snd) j
  exact (((h1.sub h2).sub h3).div_const _).exp

theorem contDiff_gibbsSystem (ε : Coeff) (a : I → ℝ) (b : J → ℝ) : ContDiff ℝ ω (gibbsSystem ε a b) := by
  have h1 : ∀ i, ContDiff ℝ ω fun z : (I → J → ℝ) × ((I → ℝ) × (J → ℝ)) => z.2.1 i :=
    contDiff_pi.1 (contDiff_fst.comp contDiff_snd)
  have h2 : ∀ j, ContDiff ℝ ω fun z : (I → J → ℝ) × ((I → ℝ) × (J → ℝ)) => z.2.2 j :=
    contDiff_pi.1 (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ ω fun z : (I → J → ℝ) × ((I → ℝ) × (J → ℝ)) => ∑ i, a i * z.2.1 i - ∑ j, b j * z.2.2 j :=
    (ContDiff.sum fun i _ => contDiff_const.mul (h1 i)).sub (ContDiff.sum fun j _ => contDiff_const.mul (h2 j))
  exact (contDiff_pi.2 fun i => (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_gibbsTable ε i j)).sub h3).prodMk
    (contDiff_pi.2 fun j => (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_gibbsTable ε i j)).add h3)

end analytic

end SGF

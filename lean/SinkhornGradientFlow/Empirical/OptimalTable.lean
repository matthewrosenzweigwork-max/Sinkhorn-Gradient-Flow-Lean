module
public import SinkhornGradientFlow.Empirical.AnalyticPotentials
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-! # The optimal table of the finite problem

Among all tables with marginals `a` and `b`, one table maximizes `∑ π_ij (c_ij - ε log (π_ij / (a_i b_j)))`. It is
strictly positive and a real analytic function of `c`; manuscript lines 3412–3424 and 8186–8197. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF

variable {I J : Type} [Fintype I] [Fintype J] {ε : Coeff} {a : I → ℝ} {b : J → ℝ}

/-- nonnegative tables with marginals `a` and `b` -/
def IsTable (a : I → ℝ) (b : J → ℝ) (π : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = a i) ∧ ∀ j, ∑ i, π i j = b j

/-- the objective of the finite problem; `0 log 0 = 0` -/
def tableValue (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (c π : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, π i j * (c i j - ε.1 * Real.log (π i j / (a i * b j)))

/-- the table with the normalized potentials -/
def optimalTable (ε : Coeff) (a : I → ℝ) (b : J → ℝ) (c : I → J → ℝ) (i : I) (j : J) : ℝ :=
  a i * b j * gibbsTable ε c (potential ε a b c) i j

section
variable (ε) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (ha1 : ∑ i, a i = 1) (hb1 : ∑ j, b j = 1) (c : I → J → ℝ)
include ha hb

theorem optimalTable_pos (i : I) (j : J) : 0 < optimalTable ε a b c i j :=
  mul_pos (mul_pos (ha i) (hb j)) (gibbsTable_pos ..)

include ha1 hb1

theorem isTable_optimalTable : IsTable a b (optimalTable ε a b c) :=
  ⟨fun i j => (optimalTable_pos ε ha hb c i j).le, (isPotential_potential ε ha hb ha1 hb1 c).marginals⟩

theorem tableValue_optimalTable : tableValue ε a b c (optimalTable ε a b c) =
    ∑ i, a i * (potential ε a b c).1 i + ∑ j, b j * (potential ε a b c).2 j := by
  have hε := ε.2
  obtain ⟨-, h1, h2⟩ := isTable_optimalTable ε ha hb ha1 hb1 c
  rw [← sum_table_mul_add h1 h2, tableValue]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h3 : optimalTable ε a b c i j / (a i * b j) = gibbsTable ε c (potential ε a b c) i j := by
    rw [optimalTable, mul_div_cancel_left₀ _ (mul_pos (ha i) (hb j)).ne']
  rw [h3, gibbsTable, Real.log_exp, mul_div_cancel₀ _ hε.ne']
  congr 1; ring

/-- the optimality of the table, with equality only for the table itself -/
theorem tableValue_le_optimalTable {π : I → J → ℝ} (hπ : IsTable a b π) :
    tableValue ε a b c π ≤ tableValue ε a b c (optimalTable ε a b c) ∧
      (tableValue ε a b c π = tableValue ε a b c (optimalTable ε a b c) → π = optimalTable ε a b c) := by
  have hε := ε.2
  set P := optimalTable ε a b c with hP
  have hP0 : ∀ i j, 0 < P i j := optimalTable_pos ε ha hb c
  have hT : IsTable a b P := isTable_optimalTable ε ha hb ha1 hb1 c
  obtain ⟨-, h1, h2⟩ := hT
  obtain ⟨p0, p1, p2⟩ := hπ
  set w := potential ε a b c with hw
  -- the relative entropy, term by term
  have e1 : ∀ i j, π i j * (c i j - ε.1 * Real.log (π i j / (a i * b j))) =
      π i j * (w.1 i + w.2 j) + ε.1 * (P i j - π i j) - ε.1 * (P i j * InformationTheory.klFun (π i j / P i j)) := by
    intro i j
    have hab := mul_pos (ha i) (hb j)
    have hP1 := hP0 i j
    rw [InformationTheory.klFun_apply]
    rcases (p0 i j).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have e2 : Real.log (P i j / (a i * b j)) = (c i j - w.1 i - w.2 j) / ε.1 := by
        rw [hP, optimalTable, mul_div_cancel_left₀ _ hab.ne', gibbsTable, Real.log_exp]
      have e3 : Real.log (π i j / (a i * b j)) = Real.log (π i j / P i j) + Real.log (P i j / (a i * b j)) := by
        rw [← Real.log_mul (div_pos h0 hP1).ne' (div_pos hP1 hab).ne']; congr 1; field_simp
      rw [e3, e2]
      field_simp
      ring
  have e4 : tableValue ε a b c π = tableValue ε a b c P - ε.1 * ∑ i, ∑ j, P i j * InformationTheory.klFun (π i j / P i j) := by
    rw [tableValue_optimalTable ε ha hb ha1 hb1 c, ← sum_table_mul_add p1 p2 w.1 w.2, tableValue]
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, p1, h1]
    ring
  have k0 : ∀ i j, 0 ≤ P i j * InformationTheory.klFun (π i j / P i j) := fun i j =>
    mul_nonneg (hP0 i j).le (InformationTheory.klFun_nonneg (div_nonneg (p0 i j) (hP0 i j).le))
  have hK : 0 ≤ ∑ i, ∑ j, P i j * InformationTheory.klFun (π i j / P i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => k0 i j
  refine ⟨by rw [e4]; linarith [mul_nonneg hε.le hK], fun h => ?_⟩
  have h3 : ∑ i, ∑ j, P i j * InformationTheory.klFun (π i j / P i j) = 0 := by
    have : ε.1 * ∑ i, ∑ j, P i j * InformationTheory.klFun (π i j / P i j) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hε.ne'
  funext i j
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => k0 i j).1 h3 i (Finset.mem_univ i)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => k0 i j).1 h4 j (Finset.mem_univ j)
  have h6 := (InformationTheory.klFun_eq_zero_iff (div_nonneg (p0 i j) (hP0 i j).le)).1
    ((mul_eq_zero.1 h5).resolve_left (hP0 i j).ne')
  exact (div_eq_one_iff_eq (hP0 i j).ne').1 h6

/-- the optimal table exists and is unique -/
theorem existsUnique_optimalTable : ∃! π, IsTable a b π ∧ ∀ π', IsTable a b π' → tableValue ε a b c π' ≤ tableValue ε a b c π :=
  ⟨optimalTable ε a b c, ⟨isTable_optimalTable ε ha hb ha1 hb1 c, fun _ h => (tableValue_le_optimalTable ε ha hb ha1 hb1 c h).1⟩,
    fun _ h => (tableValue_le_optimalTable ε ha hb ha1 hb1 c h.1).2
      (le_antisymm (tableValue_le_optimalTable ε ha hb ha1 hb1 c h.1).1 (h.2 _ (isTable_optimalTable ε ha hb ha1 hb1 c)))⟩

omit c in
/-- the optimal table and its value are real analytic functions of the matrix -/
theorem contDiff_optimalTable : (∀ i j, ContDiff ℝ ω fun c => optimalTable ε a b c i j) ∧
    ContDiff ℝ ω fun c => tableValue ε a b c (optimalTable ε a b c) := by
  have hp := contDiff_potential ε ha hb ha1 hb1
  refine ⟨fun i j => ?_, ?_⟩
  · exact contDiff_const.mul ((contDiff_gibbsTable ε i j).comp (contDiff_id.prodMk hp))
  · rw [funext fun c => tableValue_optimalTable ε ha hb ha1 hb1 c]
    exact (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_pi.1 (contDiff_fst.comp hp) i)).add
      (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pi.1 (contDiff_snd.comp hp) j))

end

end SGF

module
public import SinkhornGradientFlow.Empirical.WeightedPoints
public import SinkhornGradientFlow.Defs.Particles

/-!
# The two-site self plan on the line (equation `ratio`, line 3529)

A fraction `w` of the mass sits at `(1-w)R` and the rest at `-wR`; `w = 1/N` gives one particle
separated from `N-1` coincident ones.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Real
open scoped NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Line

/-- the two weights -/
def siteW (w : ℝ) : Fin 2 → ℝ := ![w, 1 - w]

/-- the two sites, upper first -/
def sitePos (w R : ℝ) : Fin 2 → ℝ := ![(1 - w) * R, -(w * R)]

lemma inner_real (a b : ℝ) : ⟪a, b⟫ = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- the optimal self table of the two sites -/
def selfTable (ε : Coeff) (w R : ℝ) : Fin 2 → Fin 2 → ℝ :=
  optimalTable ε (siteW w) (siteW w) fun i j => ⟪sitePos w R i, sitePos w R j⟫

/-- `s(R)`, the probability in the self plan of the upper site given the upper site -/
def selfProb (ε : Coeff) (w R : ℝ) : ℝ := selfTable ε w R 0 0 / w

variable {ε : Coeff} {w R : ℝ}

lemma siteW_pos (hw : 0 < w) (hw1 : w < 1) : ∀ i, 0 < siteW w i := by
  intro i; fin_cases i
  · exact hw
  · exact sub_pos.2 hw1

lemma sum_siteW (w : ℝ) : ∑ i, siteW w i = 1 := by
  simp [siteW, Fin.sum_univ_two]

/-- the table of the marginals, with the upper site listed first -/
lemma selfTable_eq (hw : 0 < w) (hw1 : w < 1) :
    selfTable ε w R 0 0 = w * selfProb ε w R ∧
    selfTable ε w R 0 1 = w * (1 - selfProb ε w R) ∧
    selfTable ε w R 1 0 = w * (1 - selfProb ε w R) ∧
    selfTable ε w R 1 1 = 1 - 2 * w + w * selfProb ε w R := by
  have h := isTable_optimalTable ε (siteW_pos hw hw1) (siteW_pos hw hw1) (sum_siteW w) (sum_siteW w)
    fun i j => ⟪sitePos w R i, sitePos w R j⟫
  obtain ⟨-, hr, hc⟩ := h
  have r0 := hr 0
  have r1 := hr 1
  have c0 := hc 0
  simp only [Fin.sum_univ_two] at r0 r1 c0
  change selfTable ε w R 0 0 + selfTable ε w R 0 1 = w at r0
  change selfTable ε w R 1 0 + selfTable ε w R 1 1 = 1 - w at r1
  change selfTable ε w R 0 0 + selfTable ε w R 1 0 = w at c0
  have e : w * selfProb ε w R = selfTable ε w R 0 0 := by
    rw [selfProb, mul_div_cancel₀ _ hw.ne']
  have e' : w * (1 - selfProb ε w R) = w - selfTable ε w R 0 0 := by rw [mul_sub, mul_one, e]
  exact ⟨e.symm, by linarith, by linarith, by linarith⟩

lemma selfProb_mem (hw : 0 < w) (hw1 : w < 1) : selfProb ε w R ∈ Ioo (0 : ℝ) 1 := by
  have p : ∀ i j, 0 < selfTable ε w R i j := fun i j =>
    optimalTable_pos ε (siteW_pos hw hw1) (siteW_pos hw hw1) _ i j
  obtain ⟨h0, h1, -, -⟩ := selfTable_eq (ε := ε) (R := R) hw hw1
  have a := h0 ▸ p 0 0
  have b := h1 ▸ p 0 1
  have h2 := pos_of_mul_pos_right a hw.le
  have h3 := pos_of_mul_pos_right b hw.le
  exact ⟨h2, by linarith⟩

/-- the ratio of the products on the two diagonals: equation `ratio` -/
lemma selfProb_ratio (hw : 0 < w) (hw1 : w < 1) :
    selfProb ε w R * (1 - 2 * w + w * selfProb ε w R) / (w * (1 - selfProb ε w R) ^ 2)
      = exp (R ^ 2 / ε.1) := by
  obtain ⟨h0, h1, h2, h3⟩ := selfTable_eq (ε := ε) (R := R) hw hw1
  have hs := selfProb_mem (ε := ε) (R := R) hw hw1
  have key : selfTable ε w R 0 0 * selfTable ε w R 1 1
      = exp (R ^ 2 / ε.1) * (selfTable ε w R 0 1 * selfTable ε w R 1 0) := by
    simp only [selfTable, optimalTable, gibbsTable]
    have e : ∀ x y z u v : ℝ, x * y * exp z * (u * v * exp (z * 0)) = x * y * u * v * exp z := by
      intro x y z u v; rw [mul_zero, exp_zero]; ring
    set p := potential ε (siteW w) (siteW w) fun i j => ⟪sitePos w R i, sitePos w R j⟫
    have h4 : exp ((⟪sitePos w R 0, sitePos w R 0⟫ - p.1 0 - p.2 0) / ε.1)
          * exp ((⟪sitePos w R 1, sitePos w R 1⟫ - p.1 1 - p.2 1) / ε.1)
        = exp (R ^ 2 / ε.1) * (exp ((⟪sitePos w R 0, sitePos w R 1⟫ - p.1 0 - p.2 1) / ε.1)
          * exp ((⟪sitePos w R 1, sitePos w R 0⟫ - p.1 1 - p.2 0) / ε.1)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      simp only [inner_real, sitePos, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    linear_combination (siteW w 0 * siteW w 0 * (siteW w 1 * siteW w 1)) * h4
  rw [h0, h1, h2, h3] at key
  have h5 : (0 : ℝ) < 1 - selfProb ε w R := by linarith [hs.2]
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ hw.ne'
  linear_combination key

/-- two atoms with weights `w, 1-w` -/
def IsTwoSite (q : PTwo ℝ) (w R : ℝ) : Prop := q.meas = weightedPoints (siteW w) (sitePos w R)

/-- the self plan of the two sites is the optimal table -/
lemma optimalPlan_twoSite (hw : 0 < w) (hw1 : w < 1) {q : PTwo ℝ} (hq : IsTwoSite q w R) :
    optimalPlan ε q q = weightedPoints (fun z : Fin 2 × Fin 2 => selfTable ε w R z.1 z.2)
      fun z => (sitePos w R z.1, sitePos w R z.2) :=
  optimalPlan_eq_weightedPoints (siteW_pos hw hw1) (siteW_pos hw hw1) (sum_siteW w) (sum_siteW w) hq hq

/-! ### the configuration of `N` particles -/

/-- one particle at `(1-1/N)R`, the other `N-1` at `-R/N` -/
def config (N : ℕ) [NeZero N] (R : ℝ) : Fin N → ℝ := fun i =>
  if i = 0 then (1 - (N : ℝ)⁻¹) * R else -((N : ℝ)⁻¹ * R)

lemma isTwoSite_config (N : ℕ) [NeZero N] (hN : 2 ≤ N) (R : ℝ) :
    IsTwoSite (empirical (config N R)) (N : ℝ)⁻¹ R := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [IsTwoSite, empirical_eq_weightedPoints, weightedPoints, weightedPoints, Fin.sum_univ_succ,
    Fin.sum_univ_two]
  congr 1
  have h : ∀ i : Fin n, config (n + 1) R i.succ = -((((n + 1 : ℕ) : ℝ))⁻¹ * R) := fun i => by
    simp [config, Fin.succ_ne_zero]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ENNReal, smul_smul]
  have e : (n : ENNReal) * ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ = ENNReal.ofReal (siteW (((n + 1 : ℕ) : ℝ))⁻¹ 1) := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [siteW, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    field_simp
    ring
  rw [e]
  rfl

lemma inv_nat_mem {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ)⁻¹ ∧ (N : ℝ)⁻¹ < 1 := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- **Equation `ratio` (line 3529).**  For `N` particles on the line with one at `(1-w)R` and the
others at `-wR`, `w = 1/N`, the self plan is the table `[[ws, w(1-s)], [w(1-s), 1-2w+ws]]` with
`s ∈ (0,1)`, upper site first, and `s(1-2w+ws)/(w(1-s)²) = e^{R²/ε}`. -/
theorem two_site_self_plan (ε : Coeff) (N : ℕ) [NeZero N] (hN : 2 ≤ N) (R : ℝ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∀ w : ℝ, w = (N : ℝ)⁻¹ →
      optimalPlan ε (empirical (config N R)) (empirical (config N R))
        = weightedPoints (fun z : Fin 2 × Fin 2 =>
            !![w * s, w * (1 - s); w * (1 - s), 1 - 2 * w + w * s] z.1 z.2)
          (fun z => (sitePos w R z.1, sitePos w R z.2)) ∧
      s * (1 - 2 * w + w * s) / (w * (1 - s) ^ 2) = exp (R ^ 2 / ε.1) := by
  obtain ⟨hw, hw1⟩ := inv_nat_mem hN
  refine ⟨selfProb ε (N : ℝ)⁻¹ R, selfProb_mem hw hw1, fun w h => ?_⟩
  subst h
  refine ⟨?_, selfProb_ratio hw hw1⟩
  rw [optimalPlan_twoSite hw hw1 (isTwoSite_config N hN R)]
  obtain ⟨h0, h1, h2, h3⟩ := selfTable_eq (ε := ε) (R := R) hw hw1
  congr 1
  funext z
  obtain ⟨i, j⟩ := z
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end SGF.Line

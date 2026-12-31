module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.TailLevels
import SinkhornGradientFlow.Flow.SampleExcess
import SinkhornGradientFlow.Flow.SampleMean

/-! # Chebyshev's inequality on a grid of levels

Manuscript, lines 12333–12340: the errors of the empirical mass and of the empirical excess at finitely many levels far out. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

/-- the two errors at one level -/
theorem level_errors {U : ℝ → ℝ} {p P : PTwo ℝ} {τ : ℝ} (h : IsRankTarget U p) (hτ : 0 < τ) (hP : IsRescaled τ p P) {Ω : Type} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Z : ℕ → Ω → ℝ} (hZ : ∀ j, HasLaw (Z j) P.meas Pr) (hi : iIndepFun Z Pr) (M : ℕ) [NeZero M] {z : ℝ} (hz : 14 ≤ τ * z) :
    Pr {w | P.meas.real (Ici z) / 4 < |(empirical fun j : Fin M => Z j w).meas.real (Ici z) - P.meas.real (Ici z)| ∨
        P.meas.real (Ici z) / 4 < |∫ t, τ * max (t - z) 0 ∂(empirical fun j : Fin M => Z j w).meas - ∫ t, τ * max (t - z) 0 ∂P.meas|} ≤
      ENNReal.ofReal ((16 + 512 * Real.exp 5) * (1 / (M * P.meas.real (Ici z)))) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have Q0 : 0 < P.meas.real (Ici z) := by rw [rescaled_real_Ici hτ hP]; exact target_real_Ici_pos h _
  set Q := P.meas.real (Ici z) with hQ
  have ind (μ : Measure ℝ) : ∫ t, (Ici z).indicator (fun _ => (1 : ℝ)) t ∂μ = μ.real (Ici z) := by
    rw [integral_indicator measurableSet_Ici]; simp
  have m1 : MemLp ((Ici z).indicator fun _ : ℝ => (1 : ℝ)) 2 P.meas := (memLp_const (1 : ℝ)).indicator measurableSet_Ici.nullMeasurableSet
  have c1 := sample_chebyshev hZ hi (f := (Ici z).indicator fun _ => (1 : ℝ)) (measurable_const.indicator measurableSet_Ici) m1 M (t := Q / 4) (by positivity)
  have m2 : MemLp (fun t : ℝ => τ * max (t - z) 0) 2 P.meas := by
    refine MemLp.const_mul ?_ τ
    refine (P.memLp_id.sub (memLp_const z)).mono (by fun_prop) (ae_of_all _ fun t => ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have c2 := sample_chebyshev hZ hi (f := fun t => τ * max (t - z) 0) (by fun_prop) m2 M (t := Q / 4) (by positivity)
  simp only [ind] at c1
  have s1 : ∫ t, (Ici z).indicator (fun _ => (1 : ℝ)) t ^ 2 ∂P.meas = Q := by
    rw [hQ, ← ind P.meas]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ici z <;> simp [ht]
  have s2 : ∫ t, (τ * max (t - z) 0) ^ 2 ∂P.meas ≤ 32 * Real.exp 5 * Q := by
    rw [rescaled_excess hτ hP, hQ, rescaled_real_Ici hτ hP]
    refine (target_excess h (Or.inr rfl) hz).trans ?_
    have : (τ * z) ^ (-((2 : ℕ) : ℤ)) ≤ 1 := by
      rw [zpow_neg]; exact inv_le_one_of_one_le₀ (by norm_cast; nlinarith)
    have q := target_real_Ici_pos h (τ * z)
    calc _ ≤ 32 * Real.exp 5 * 1 * p.meas.real (Ici (τ * z)) := by gcongr
      _ = _ := by ring
  rw [s1] at c1
  refine (measure_mono fun w hw => ?_).trans ((measure_union_le _ _).trans ((add_le_add c1 (c2.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right s2 (by positivity))))).trans ?_))
  · rcases hw with hw | hw
    · exact Or.inl (show Q / 4 ≤ _ from hw.le)
    · exact Or.inr (show Q / 4 ≤ _ from hw.le)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp; ring

theorem grid_errors : ∃ C z₀ : ℝ, 0 < z₀ ∧ ∀ ξ₀ : ℝ, 0 < ξ₀ → ξ₀ ≤ 1 → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ M₀ : ℕ, ∀ (U : ℝ → ℝ) (p P : PTwo ℝ)
    (τ : ℝ), IsRankTarget U p → 0 < τ → IsRescaled τ p P → ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω)
      [IsProbabilityMeasure Pr] (Z : ℕ → Ω → ℝ), (∀ j, HasLaw (Z j) P.meas Pr) → iIndepFun Z Pr → ∀ (M : ℕ) [NeZero M],
      ∀ G : Finset ℝ, (∀ z ∈ G, z₀ ≤ τ * z) →
        Pr {w | ∃ z ∈ G, P.meas.real (Ici z) / 4 < |(empirical fun j : Fin M => Z j w).meas.real (Ici z) - P.meas.real (Ici z)| ∨
            P.meas.real (Ici z) / 4 < |∫ t, τ * max (t - z) 0 ∂(empirical fun j : Fin M => Z j w).meas -
              ∫ t, τ * max (t - z) 0 ∂P.meas|} ≤ ENNReal.ofReal (C * ∑ z ∈ G, 1 / (M * P.meas.real (Ici z))) ∧
        ∀ bM A : ℝ, M₀ ≤ M → P.meas.real (Ici bM) = 1 / M → (∀ z ∈ G, z ≤ (1 - ξ₀ / 2) * bM) → (G.card : ℝ) ≤ A * (τ * bM) ^ 3 →
          ∑ z ∈ G, 1 / (M * P.meas.real (Ici z)) ≤ A * (τ * bM) ^ 3 * (M : ℝ) ^ (-c₁) := by
  obtain ⟨_, _, _, _, _, _, H⟩ := tail_levels
  refine ⟨16 + 512 * Real.exp 5, 14, by norm_num, fun ξ₀ h0 h1 => ?_⟩
  obtain ⟨c₁, hc₁, M₀, H⟩ := H ξ₀ h0 h1
  refine ⟨c₁, hc₁, M₀, fun U p P τ h hτ hP Ω _ Pr _ Z hZ hi M _ G hG => ⟨?_, fun bM A hM hb hGb hcard => ?_⟩⟩
  · have e : {w | ∃ z ∈ G, P.meas.real (Ici z) / 4 < |(empirical fun j : Fin M => Z j w).meas.real (Ici z) - P.meas.real (Ici z)| ∨
        P.meas.real (Ici z) / 4 < |∫ t, τ * max (t - z) 0 ∂(empirical fun j : Fin M => Z j w).meas - ∫ t, τ * max (t - z) 0 ∂P.meas|} =
      ⋃ z ∈ G, {w | P.meas.real (Ici z) / 4 < |(empirical fun j : Fin M => Z j w).meas.real (Ici z) - P.meas.real (Ici z)| ∨
        P.meas.real (Ici z) / 4 < |∫ t, τ * max (t - z) 0 ∂(empirical fun j : Fin M => Z j w).meas - ∫ t, τ * max (t - z) 0 ∂P.meas|} := by
      ext w; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [e, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun z _ => by positivity]
    exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z hz => level_errors h hτ hP hZ hi M (hG z hz))
  · obtain ⟨-, -, g, -⟩ := H U p P τ h hτ hP M hM bM hb
    have M0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have k : ∀ z ∈ G, 1 / (M * P.meas.real (Ici z)) ≤ (M : ℝ) ^ (-c₁) := fun z hz => by
      have a1 : P.meas.real (Ici ((1 - ξ₀ / 2) * bM)) ≤ P.meas.real (Ici z) := measureReal_mono (Ici_subset_Ici.2 (hGb z hz))
      have a2 : (M : ℝ) ^ c₁ ≤ M * P.meas.real (Ici z) := g.trans (by gcongr)
      rw [Real.rpow_neg M0.le, one_div]
      gcongr
    calc _ ≤ ∑ z ∈ G, (M : ℝ) ^ (-c₁) := Finset.sum_le_sum k
      _ = G.card * (M : ℝ) ^ (-c₁) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr

end SGF.IterationText

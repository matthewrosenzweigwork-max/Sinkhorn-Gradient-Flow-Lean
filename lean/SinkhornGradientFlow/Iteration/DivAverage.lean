module
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Iteration.CommonMoment
public import SinkhornGradientFlow.Iteration.IterMap
public import SinkhornGradientFlow.Iteration.LogDet
import SinkhornGradientFlow.Iteration.Volume
import SinkhornGradientFlow.Iteration.Discard

/-! # Averaged divergence along the iteration

Manuscript, Section 7.2, lines 9018–9078: (ng:det) and (ng:divavg), for at most `exp(b/h)` steps and, under a hypothesis on
the retained positions, for every number of steps. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- there is a set of initial positions with `P(Eᶜ) ≤ C exp(-2c/h)` on which `X_j ∈ B_R` for every `j < n` -/
@[expose] def HasRetained (ε : Coeff) {d : ℕ} (p γ : PTwo (E d)) (h δ C c : ℝ) (n : ℕ) : Prop :=
  ∃ S : Set (E d), MeasurableSet S ∧ (∀ x ∈ S, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ δ / √h) ∧
    γ.meas.real Sᶜ ≤ C * Real.exp (-(2 * c / h))

/-- l. 9018–9026, the general case -/
theorem hasRetained_of_le (d : ℕ) (ε : Coeff) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 < δ → ∀ n : ℕ,
      (n : ℝ) ≤ Real.exp (a * δ ^ 2 / 2 / h) → HasRetained ε p γ h δ C (a * δ ^ 2 / 4) n := by
  obtain ⟨a, C, ha, hC, H⟩ := discard_bound d ε
  refine ⟨a, C, ha, hC, fun γ p U hγ hp h δ h0 h1 hδ n hn => ?_⟩
  have hm (j : ℕ) : Measurable (iterMap ε p h γ j) := (measurePreserving_iterMap ε p h γ j).measurable
  have e1 : a * δ ^ 2 / 2 / h = a * δ ^ 2 / (2 * h) := by field_simp
  refine ⟨{x | ∃ j < n, δ / √h ≤ ‖iterMap ε p h γ j x‖}ᶜ, MeasurableSet.compl ?_, fun x hx j hj => ?_, ?_⟩
  · have e : {x | ∃ j < n, δ / √h ≤ ‖iterMap ε p h γ j x‖} =
        ⋃ j ∈ Finset.range n, iterMap ε p h γ j ⁻¹' {x | δ / √h ≤ ‖x‖} := by ext x; simp
    rw [e]
    exact Finset.measurableSet_biUnion _ fun j _ => hm j (measurableSet_le measurable_const measurable_norm)
  · by_contra h3
    exact hx ⟨j, hj, (not_le.1 h3).le⟩
  · rw [compl_compl]
    refine ((H γ p U hγ hp h δ h0 h1 hδ n).2 (by rwa [← e1])).trans (le_of_eq ?_)
    congr 3
    field_simp
    norm_num

/-- **(ng:det)** and **(ng:divavg)**, l. 9065–9077. `C` is independent of `δ` -/
theorem divergence_average_of_retained (d : ℕ) (ε : Coeff) {C₁ : ℝ} (hC₁ : 0 < C₁) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (c : ℝ) (n : ℕ), HasRetained ε p γ h δ C₁ c n →
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        C + C * n * h * Real.exp (-c / h) + h ^ 2 * ∑ j ∈ Finset.range n, ∫ x in Metric.closedBall 0 (δ / √h),
          hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x) ∂(iterate ε p (fun _ => h) γ j).meas ∧
      (1 ≤ n → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤ C * (1 / (n * h) + h + Real.exp (-c / h))) := by
  obtain ⟨C2, η, h2, h3, h4, H⟩ := sum_divergence_le_of_retained d ε
  obtain ⟨a, M, ha, HM⟩ := common_gaussian_moment d ε
  obtain ⟨C3, h5, H3⟩ := exists_divergence_bound (E d) ε ha M
  set K := C2 * (√C₁ + 1) + C3 with hK
  have hs := Real.sqrt_nonneg C₁
  have hK2 : C2 ≤ K := by nlinarith
  have hK3 : C2 * √C₁ ≤ K := by nlinarith
  have hK4 : C3 ≤ K := by nlinarith
  refine ⟨K, η, by positivity, h3, h4, fun γ p U hγ hp h δ h0 hh hδ hδ1 c n ⟨S, hS, hSR, hSc⟩ => ?_⟩
  obtain ⟨m1, m2, -⟩ := HM p U hp
  have key := H γ p U hγ hp h δ h0 hh hδ hδ1 n S hS hSR
  have e : √(γ.meas.real Sᶜ) ≤ √C₁ * Real.exp (-c / h) := by
    refine (Real.sqrt_le_sqrt hSc).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hC₁.le, show Real.exp (-(2 * c / h)) = Real.exp (-c / h) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring, Real.sqrt_sq (Real.exp_pos _).le]
  have key2 : C2 + C2 * n * h * √(γ.meas.real Sᶜ) ≤ K + K * n * h * Real.exp (-c / h) := by
    have : C2 * n * h * √(γ.meas.real Sᶜ) ≤ C2 * n * h * (√C₁ * Real.exp (-c / h)) := by gcongr
    have : C2 * √C₁ * (n * h * Real.exp (-c / h)) ≤ K * (n * h * Real.exp (-c / h)) := by gcongr
    linarith
  have hb (j : ℕ) : ∫ x in Metric.closedBall 0 (δ / √h), hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x)
      ∂(iterate ε p (fun _ => h) γ j).meas ≤ K := by
    have h6 := H3 _ (m2 γ hγ (fun _ => h) (fun _ => ⟨h0.le, hh.trans h4⟩) j) p m1
    exact ((setIntegral_le_integral h6.2.2.2.1 (ae_of_all _ fun _ => hsSq_nonneg _)).trans h6.2.2.2.2).trans hK4
  refine ⟨key.trans (by linarith), fun hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h7 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => hb j
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h7
  have h8 := key.trans (add_le_add key2 (mul_le_mul_of_nonneg_left h7 (sq_nonneg h)))
  rw [← mul_le_mul_iff_of_pos_left (show 0 < (n : ℝ) * h by positivity)]
  calc _ = h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas := by field_simp
    _ ≤ _ := h8
    _ = _ := by field_simp; ring

/-- **(ng:det)** and **(ng:divavg)** for at most `exp(b₀/h)` steps, `b₀ = aδ²/2`, `c_δ = aδ²/4` -/
theorem divergence_average (d : ℕ) (ε : Coeff) : ∃ a C η : ℝ, 0 < a ∧ 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ n : ℕ, (n : ℝ) ≤ Real.exp (a * δ ^ 2 / 2 / h) →
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        C + C * n * h * Real.exp (-(a * δ ^ 2 / 4) / h) + h ^ 2 * ∑ j ∈ Finset.range n,
          ∫ x in Metric.closedBall 0 (δ / √h), hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x)
            ∂(iterate ε p (fun _ => h) γ j).meas ∧
      (1 ≤ n → (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤ C * (1 / (n * h) + h + Real.exp (-(a * δ ^ 2 / 4) / h))) := by
  obtain ⟨a, C₁, ha, h1, H1⟩ := hasRetained_of_le d ε
  obtain ⟨C, η, h2, h3, h4, H2⟩ := divergence_average_of_retained d ε h1
  exact ⟨a, C, η, ha, h2, h3, h4, fun γ p U hγ hp h δ h0 hh hδ hδ1 n hn =>
    H2 γ p U hγ hp h δ h0 hh hδ hδ1 _ n (H1 γ p U hγ hp h δ h0 (hh.trans h4) hδ n hn)⟩

end SGF

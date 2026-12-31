module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Iteration.IterMap
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Tail
import SinkhornGradientFlow.Iteration.VolumeSum
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # Restriction of the initial measure

Manuscript, Section 7.2, lines 8936–8965: the bound of `h DV_j` on the ball of radius `δ/√h` and (ng:discard). The last
theorem is (ng:det) for a given set of retained positions. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

theorem _root_.Real.sq_div_sqrt {h : ℝ} (h0 : 0 < h) (δ : ℝ) : (δ / √h) ^ 2 = δ ^ 2 / h := by
  rw [div_pow, Real.sq_sqrt h0.le]

/-- the standard Gaussian has a density at most one -/
theorem rnDeriv_stdGaussian_le (d : ℕ) : stdGaussian (E d) ≪ volume ∧
    ∀ᵐ x ∂stdGaussian (E d), (stdGaussian (E d)).rnDeriv volume x ≤ 1 := by
  have h1 := Probability.map_smul_stdGaussian_eq_withDensity_norm (E d) (c := 1) one_ne_zero
  have e : (stdGaussian (E d)).map (fun x => (1 : ℝ) • x) = stdGaussian (E d) := by simp
  rw [e] at h1
  have hm : Measurable fun x : E d => ENNReal.ofReal ((2 * Real.pi * 1 ^ 2) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (2 * 1 ^ 2))) := by fun_prop
  have hle (x : E d) : ENNReal.ofReal ((2 * Real.pi * 1 ^ 2) ^ (-(Module.finrank ℝ (E d) : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (2 * 1 ^ 2))) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    refine mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos ?_ ?_) (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    · linarith [Real.pi_gt_three]
    · have : (0 : ℝ) ≤ Module.finrank ℝ (E d) := by positivity
      linarith
    · have : 0 ≤ ‖x‖ ^ 2 := by positivity
      linarith
  have hac : stdGaussian (E d) ≪ volume := h1 ▸ withDensity_absolutelyContinuous _ _
  refine ⟨hac, hac.ae_le ?_⟩
  have h2 := Measure.rnDeriv_withDensity (volume : Measure (E d)) hm
  rw [← h1] at h2
  filter_upwards [h2] with x hx
  rw [hx]
  exact hle x

/-- **(ng:discard)**, l. 8958 -/
theorem discard_bound (d : ℕ) (ε : Coeff) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 < δ → ∀ n : ℕ,
      γ.meas.real {x | ∃ j < n, δ / √h ≤ ‖iterMap ε p h γ j x‖} ≤ C * n * Real.exp (-(a * (δ / √h) ^ 2)) ∧
      ((n : ℝ) ≤ Real.exp (a * δ ^ 2 / (2 * h)) →
        γ.meas.real {x | ∃ j < n, δ / √h ≤ ‖iterMap ε p h γ j x‖} ≤ C * Real.exp (-(a * δ ^ 2 / (2 * h)))) := by
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  refine ⟨a, M + 1, ha, by positivity, fun γ p U hγ hp h δ h0 h1 hδ n => ?_⟩
  have hQ := (H p U hp).2.1 γ hγ (fun _ => h) fun _ => ⟨h0.le, h1⟩
  have hR : 0 ≤ δ / √h := by positivity
  have hS : MeasurableSet {x : E d | δ / √h ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have key : γ.meas.real {x | ∃ j < n, δ / √h ≤ ‖iterMap ε p h γ j x‖} ≤
      (M + 1) * n * Real.exp (-(a * (δ / √h) ^ 2)) := by
    have e : {x | ∃ j < n, δ / √h ≤ ‖iterMap ε p h γ j x‖} =
        ⋃ j ∈ Finset.range n, iterMap ε p h γ j ⁻¹' {x | δ / √h ≤ ‖x‖} := by ext x; simp
    rw [e]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range n, (M : ℝ) * Real.exp (-(a * (δ / √h) ^ 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [measureReal_def, (measurePreserving_iterMap ε p h γ j).measure_preimage hS.nullMeasurableSet]
          exact measureReal_tail_le ha (hQ j) hR
      _ = n * (M * Real.exp (-(a * (δ / √h) ^ 2))) := by simp
      _ ≤ _ := by
          have : 0 ≤ (n : ℝ) * Real.exp (-(a * (δ / √h) ^ 2)) := by positivity
          linarith
  refine ⟨key, fun hn => key.trans ?_⟩
  calc _ ≤ (M + 1) * Real.exp (a * δ ^ 2 / (2 * h)) * Real.exp (-(a * (δ / √h) ^ 2)) := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, Real.sq_div_sqrt h0]
      congr 2
      field_simp
      ring

/-- l. 8936–8942 -/
theorem exists_small_derivative (d : ℕ) (ε : Coeff) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (γ p : PTwo (E d)) (U : E d → ℝ),
    γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (j : ℕ) (x : E d),
      ‖x‖ ≤ δ / √h → h * ‖fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x‖ ≤ 1 / 2 := by
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨C, hC, H2⟩ := velocity_growth (E d) ε ha M
  have hη : 1 / (4 * (C + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨1 / (4 * (C + 1)), by positivity, hη, fun γ p U hγ hp h δ h0 h1 hδ hδ1 j x hx => ?_⟩
  obtain ⟨m1, m2, -⟩ := H p U hp
  have hQ := m2 γ hγ (fun _ => h) (fun _ => ⟨h0.le, h1.trans hη⟩) j
  have h3 := (H2 _ hQ p m1 x).2
  have h4 : ‖x‖ ^ 2 ≤ δ ^ 2 / h := by rw [← Real.sq_div_sqrt h0]; gcongr
  have h5 : h * ‖x‖ ^ 2 ≤ δ ^ 2 := by rw [le_div_iff₀ h0] at h4; linarith
  calc _ ≤ h * (C * (1 + ‖x‖ ^ 2)) := by gcongr; linarith [norm_nonneg (fderiv ℝ (condMean ε (iterate ε p (fun _ => h) γ j) (iterate ε p (fun _ => h) γ j)) x)]
    _ = C * (h + h * ‖x‖ ^ 2) := by ring
    _ ≤ (C + 1) * (1 / (4 * (C + 1)) + 1 / (4 * (C + 1))) := by gcongr; exacts [by linarith, h5.trans hδ1]
    _ = 1 / 2 := by field_simp; norm_num

/-- **(ng:det)**, l. 9065, for a given set of retained positions. The constant does not depend on `δ` -/
theorem sum_divergence_le_of_retained (d : ℕ) (ε : Coeff) : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ), γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U →
      ∀ h δ : ℝ, 0 < h → h ≤ η → 0 < δ → δ ^ 2 ≤ η → ∀ (n : ℕ) (S : Set (E d)), MeasurableSet S →
      (∀ x ∈ S, ∀ j < n, ‖iterMap ε p h γ j x‖ ≤ δ / √h) →
      h * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (iterate ε p (fun _ => h) γ j) p) x
          ∂(iterate ε p (fun _ => h) γ j).meas ≤
        C + C * n * h * √(γ.meas.real Sᶜ) + h ^ 2 * ∑ j ∈ Finset.range n, ∫ x in Metric.closedBall 0 (δ / √h),
          hsSq (fderiv ℝ (velocity ε (iterate ε p (fun _ => h) γ j) p) x) ∂(iterate ε p (fun _ => h) γ j).meas := by
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨η, h1, h2, H1⟩ := exists_small_derivative d ε
  obtain ⟨C, hC, H2⟩ := sum_divergence_le (E d) ε ha M
  refine ⟨C, η, hC, h1, h2, fun γ p U hγ hp h δ h0 hh hδ hδ1 n S hS hSR => ?_⟩
  obtain ⟨m1, m2, -⟩ := H p U hp
  obtain ⟨g1, g2⟩ := rnDeriv_stdGaussian_le d
  exact H2 p γ m1 (hγ ▸ g1) (by rw [hγ]; exact g2) h (δ / √h) n h0.le (m2 γ hγ (fun _ => h) fun _ => ⟨h0.le, hh.trans h2⟩)
    (fun j _ x hx => H1 γ p U hγ hp h δ h0 hh hδ hδ1 j x hx) S hS hSR

end SGF

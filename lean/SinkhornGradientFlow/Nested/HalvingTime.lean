module
public import SinkhornGradientFlow.Nested.OscDistance
public import SinkhornGradientFlow.Flow.LowerRate
public import SinkhornGradientFlow.Flow.GaussianEntropy

/-! # Statements of the introduction and Section 2

l. 634–643 of the manuscript: for the oscillating laws of wavelength `l` the distance to the Gaussian target is of order `l`, the divergence is
exponentially small in `1/l²`, and the distance is not halved before a time exponentially large in `1/l²`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

/-- **l. 634–643**: initial densities at distance of order `l` from the standard Gaussian whose divergence is exponentially small in `1/l²`, so that the time needed to halve
the initial error is exponentially large in `1/l²` -/
theorem halving_time (d : ℕ) [NeZero d] (ε : Coeff) {γ : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d)) : ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 0 < κ ∧
    ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ q₀ : PTwo (E d), q₀.meas ≪ volume ∧ c * l ≤ dist q₀ γ ∧ dist q₀ γ ≤ C * l ∧
      sinkhornDiv ε q₀ γ ≤ C * Real.exp (-κ / l ^ 2) ∧
      ∀ q, IsFlow (fun _ => ε) γ q → q 0 = q₀ → ∀ t, 0 ≤ t → t ≤ c * Real.exp (c / l ^ 2) → dist q₀ γ / 2 ≤ dist (q t) γ := by
  have hγ' : γ.meas = multivariateGaussian 0 1 := by rw [hγ, multivariateGaussian_zero_one]
  obtain ⟨C, hC, k, hk, -, hS⟩ := exists_sinkhornDiv_oscLaw_le ε hγ'
  set c := min (1 / 24) (min (k / 2) (k / (4608 * C))) with hc
  have hc0 : 0 < c := by positivity
  have c1 : c ≤ 1 / 24 := min_le_left _ _
  have c2 : c ≤ k / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : c ≤ k / (4608 * C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, C + 12, k, hc0, by positivity, hk, fun l hl hl1 => ?_⟩
  have hn : 1 ≤ 1 / l := (one_le_div hl).2 hl1
  obtain ⟨q₀, hq₀⟩ := exists_oscLaw hγ' (a := 1 / 4) (by norm_num) le_rfl (1 / l) (0 : Fin d)
  have d1 : l / 24 ≤ dist q₀ γ := (le_dist_oscLaw hγ' (by norm_num) le_rfl hn hq₀).trans' (le_of_eq (by field_simp; norm_num))
  have d2 : dist q₀ γ ≤ 3 * l := (OscText.dist_oscLaw_le hγ (by norm_num) le_rfl hn 0 hq₀).trans_eq (by field_simp)
  have d3 : sinkhornDiv ε q₀ γ ≤ C * Real.exp (-k / l ^ 2) :=
    (hS (1 / 4) (1 / l) 0 q₀ (by norm_num) le_rfl hq₀).trans_eq (by congr 2; field_simp)
  refine ⟨q₀, ?_, ?_, ?_, ?_, fun q hq h0 t ht htT => ?_⟩
  · rw [hq₀]; exact (withDensity_absolutelyContinuous _ _).trans (gaussian_absolutelyContinuous Matrix.PosDef.one hγ')
  · exact (mul_le_mul_of_nonneg_right c1 hl.le).trans (d1.trans_eq' (by ring))
  · exact d2.trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
  · exact d3.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have h3 := hq.dist_sq_le ht
  rw [h0] at h3
  have hy : 0 < k / 2 / l ^ 2 := by positivity
  have h4 : dist (q t) q₀ ^ 2 ≤ (l / 48) ^ 2 := by
    calc dist (q t) q₀ ^ 2 ≤ t * sinkhornDiv ε q₀ γ := h3.1.trans h3.2
      _ ≤ c * Real.exp (c / l ^ 2) * (C * Real.exp (-k / l ^ 2)) := mul_le_mul htT d3 (sinkhornDiv_nonneg _ _ _) (by positivity)
      _ = c * C * Real.exp (c / l ^ 2 + -k / l ^ 2) := by rw [Real.exp_add]; ring
      _ ≤ c * C * Real.exp (-(k / 2 / l ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : c / l ^ 2 ≤ k / 2 / l ^ 2 := by gcongr
        have e : -k / l ^ 2 = -(k / 2 / l ^ 2) - k / 2 / l ^ 2 := by ring
        linarith
      _ ≤ c * C * (k / 2 / l ^ 2)⁻¹ := by
        rw [Real.exp_neg]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hy (by linarith [Real.add_one_le_exp (k / 2 / l ^ 2)])) (by positivity)
      _ ≤ k / (4608 * C) * C * (k / 2 / l ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp; norm_num
  have h5 : dist (q t) q₀ ≤ l / 48 := (abs_le_of_sq_le_sq' h4 (by positivity)).2
  linarith [dist_triangle_left q₀ γ (q t)]

end SGF

module
public import SinkhornGradientFlow.Background.FactorPair

/-! # The two optimal plans of an atomic factor and a factor with a Gaussian moment

Row N135, l. 6157–6173 of the manuscript: the self and the cross plan of the laws `s`, `p` of (eq:density-inverse), their densities with respect to
the products of the marginals, and the linear growth of the logarithm of the sum in the second density. With `σ = atomic c x`, `G = lap ε σ`,
`F = lap ε β`, `Z_σ = facZ ε c x` and `s_i = c_i G(x_i)/Z_σ`; `optimalPlan` contains the marginals and the optimality. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {n : ℕ}
  {c : Fin n → ℝ} {x : Fin n → V} {β : Measure V} [NeZero β] {b : ℝ} {ε : Coeff} [Nonempty (Fin n)] {s p : PTwo V}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [NeZero β] [Nonempty (Fin n)] in
/-- integrals over the atomic factor -/
theorem lintegral_atomic {f : V → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f y ∂(atomic c x) = ∑ i, ENNReal.ofReal (c i) * f (x i) := by
  rw [atomic, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ => by rw [lintegral_smul_measure, lintegral_dirac' _ hf, smul_eq_mul]

omit [NeZero β] in
/-- **l. 6166–6167**: the density of the self plan -/
theorem selfPlan_density (hc : ∀ i, 0 < c i)
    (hs : s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i)) :
    optimalPlan ε s s = (s.meas.prod s.meas).withDensity fun z => ENNReal.ofReal
      (facZ ε c x * Real.exp (⟪z.1, z.2⟫ / ε.1) / (lap ε (atomic c x) z.1 * lap ε (atomic c x) z.2)) := by
  have hε := ε.2
  have := atomic_ne_zero (x := x) hc
  have hG := fun z => lap_atomic_pos (ε := ε) (x := x) hc z
  have hZ := facZ_pos (ε := ε) (x := x) hc
  have hGm := measurable_lap (ε := ε) one_pos (integrable_atomic (c := c) (x := x) fun y => Real.exp (1 * ‖y‖ ^ 2))
  have es := hs.trans (withDensity_atomic (hGm.div_const (facZ ε c x)) hc).symm
  have h := isDualPair_of_factors hGm hGm hGm hG hG hG hZ (fun z => integrable_atomic _) (fun z => (laplace_smul_one ε _ z).symm)
    (fun y => integrable_atomic _) (fun y => by
      rw [integral_atomic hc, lap_atomic ε hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_self (hG _).ne', one_mul, real_inner_comm]) es es
  rw [h.optimalPlan_eq]
  congr 1 with z
  have h1 : (⟪z.1, z.2⟫ - ε.1 * Real.log (lap ε (atomic c x) z.1) - ε.1 * Real.log (lap ε (atomic c x) z.2 / facZ ε c x)) / ε.1 =
      ⟪z.1, z.2⟫ / ε.1 - Real.log (lap ε (atomic c x) z.1) - Real.log (lap ε (atomic c x) z.2 / facZ ε c x) := by field_simp
  rw [h1, Real.exp_sub, Real.exp_sub, Real.exp_log (hG _), Real.exp_log (div_pos (hG _) hZ)]
  have := (hG z.1).ne'; have := (hG z.2).ne'
  congr 1; field_simp

/-- **l. 6168–6170**: the density of the cross plan -/
theorem crossPlan_density (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β)
    (hs : s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i))
    (hp : p.meas = β.withDensity fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) :
    optimalPlan ε s p = (s.meas.prod p.meas).withDensity fun z => ENNReal.ofReal (Real.exp (⟪z.1, z.2⟫ / ε.1) /
      (lap ε β z.1 * ∑ j, c j * (lap ε (atomic c x) (x j) / facZ ε c x) * Real.exp (⟪x j, z.2⟫ / ε.1) / lap ε β (x j))) := by
  have hε := ε.2
  have := atomic_ne_zero (x := x) hc
  have hF := fun z => lap_pos (ε := ε) hb hβ z
  have hG := fun z => lap_atomic_pos (ε := ε) (x := x) hc z
  have hZ := facZ_pos (ε := ε) (x := x) hc
  have hH := facH_pos (ε := ε) (x := x) hc hb hβ
  have hGm := measurable_lap (ε := ε) one_pos (integrable_atomic (c := c) (x := x) fun y => Real.exp (1 * ‖y‖ ^ 2))
  have es := hs.trans (withDensity_atomic (hGm.div_const (facZ ε c x)) hc).symm
  have h := isDualPair_of_factors (measurable_lap hb hβ) hGm measurable_facH hF hG hH hZ
    (fun z => by simpa using integrable_exp_div (ε := ε) hb hβ z 0) (fun z => (laplace_smul_one ε β z).symm) (fun y => integrable_atomic _)
    (fun y => integral_atomic hc _) es hp
  rw [h.optimalPlan_eq]
  congr 1 with z
  have h1 : (⟪z.1, z.2⟫ - ε.1 * Real.log (lap ε β z.1) - ε.1 * Real.log (facH ε β c x z.2 / facZ ε c x)) / ε.1 =
      ⟪z.1, z.2⟫ / ε.1 - Real.log (lap ε β z.1) - Real.log (facH ε β c x z.2 / facZ ε c x) := by field_simp
  have h2 : ∑ j, c j * (lap ε (atomic c x) (x j) / facZ ε c x) * Real.exp (⟪x j, z.2⟫ / ε.1) / lap ε β (x j) = facH ε β c x z.2 / facZ ε c x := by
    rw [facH, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, Real.exp_sub, Real.exp_sub, Real.exp_log (hF _), Real.exp_log (div_pos (hH _) hZ), div_div]

omit [NeZero β] in
/-- **l. 6158–6159**: the self plan `Z_σ⁻¹ e^{x·y/ε} σ(dx) σ(dy)` -/
theorem selfPlan_eq (hc : ∀ i, 0 < c i)
    (hs : s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i)) :
    optimalPlan ε s s = ((atomic c x).prod (atomic c x)).withDensity fun z => ENNReal.ofReal ((facZ ε c x)⁻¹ * Real.exp (⟪z.1, z.2⟫ / ε.1)) := by
  have := atomic_ne_zero (x := x) hc
  have hG := fun z => lap_atomic_pos (ε := ε) (x := x) hc z
  have hZ := facZ_pos (ε := ε) (x := x) hc
  have hGm := measurable_lap (ε := ε) one_pos (integrable_atomic (c := c) (x := x) fun y => Real.exp (1 * ‖y‖ ^ 2))
  have es := hs.trans (withDensity_atomic (hGm.div_const (facZ ε c x)) hc).symm
  rw [selfPlan_density hc hs, es, prod_withDensity (by fun_prop) (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1 with z
  have h1 := (hG z.1).ne'; have h2 := (hG z.2).ne'; have h3 := hZ.ne'
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_pos (hG _) hZ).le, ← ENNReal.ofReal_mul (mul_pos (div_pos (hG _) hZ) (div_pos (hG _) hZ)).le]
  congr 1; field_simp

/-- **l. 6160–6162**: the cross plan `∑_i (s_i / F(x_i)) δ_{x_i}(dx) e^{x_i·y/ε} β(dy)` -/
theorem crossPlan_eq (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β)
    (hs : s.meas = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x)) • Measure.dirac (x i))
    (hp : p.meas = β.withDensity fun y => ENNReal.ofReal (facH ε β c x y / facZ ε c x)) :
    optimalPlan ε s p = ∑ i, ENNReal.ofReal (c i * (lap ε (atomic c x) (x i) / facZ ε c x) / lap ε β (x i)) •
      (Measure.dirac (x i)).prod (β.withDensity fun y => ENNReal.ofReal (Real.exp (⟪x i, y⟫ / ε.1))) := by
  have := isFiniteMeasure_of_gaussian hb hβ
  have := atomic_ne_zero (x := x) hc
  have hF := fun z => lap_pos (ε := ε) hb hβ z
  have hG := fun z => lap_atomic_pos (ε := ε) (x := x) hc z
  have hZ := facZ_pos (ε := ε) (x := x) hc
  have hH := facH_pos (ε := ε) (x := x) hc hb hβ
  have hHm := measurable_facH (ε := ε) (β := β) (c := c) (x := x)
  have hFm := measurable_lap (ε := ε) hb hβ
  have hGm := measurable_lap (ε := ε) one_pos (integrable_atomic (c := c) (x := x) fun y => Real.exp (1 * ‖y‖ ^ 2))
  have es := hs.trans (withDensity_atomic (hGm.div_const (facZ ε c x)) hc).symm
  have h2 : ∀ y, ∑ j, c j * (lap ε (atomic c x) (x j) / facZ ε c x) * Real.exp (⟪x j, y⟫ / ε.1) / lap ε β (x j) = facH ε β c x y / facZ ε c x := fun y => by
    rw [facH, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have e : optimalPlan ε s p = ((atomic c x).prod β).withDensity fun z =>
      ENNReal.ofReal (lap ε (atomic c x) z.1 / facZ ε c x / lap ε β z.1 * Real.exp (⟪z.1, z.2⟫ / ε.1)) := by
    rw [crossPlan_density hc hb hβ hs hp]
    simp_rw [h2]
    rw [es, hp, prod_withDensity (by fun_prop) (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    congr 1 with z
    have h1 := (hG z.1).ne'; have h2 := (hH z.2).ne'; have h3 := hZ.ne'; have h4 := (hF z.1).ne'
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_pos (hG _) hZ).le, ← ENNReal.ofReal_mul (mul_pos (div_pos (hG _) hZ) (div_pos (hH _) hZ)).le]
    congr 1; field_simp
  rw [e]
  ext A hA
  have hm : Measurable fun z : V × V => ENNReal.ofReal (lap ε (atomic c x) z.1 / facZ ε c x / lap ε β z.1 * Real.exp (⟪z.1, z.2⟫ / ε.1)) := by fun_prop
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_prod _ (hm.indicator hA).aemeasurable,
    lintegral_atomic (hm.indicator hA).lintegral_prod_right', sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : MeasurableSet (Prod.mk (x i) ⁻¹' A) := measurable_prodMk_left hA
  rw [Measure.dirac_prod, smul_apply,
    Measure.map_apply measurable_prodMk_left hA, withDensity_apply _ hi, ← lintegral_indicator hi, smul_eq_mul,
    mul_div_assoc, ENNReal.ofReal_mul (hc i).le, mul_assoc, ← lintegral_const_mul _ ((by fun_prop : Measurable fun y =>
      ENNReal.ofReal (Real.exp (⟪x i, y⟫ / ε.1))).indicator hi)]
  congr 1
  refine lintegral_congr fun y => ?_
  by_cases hy : (x i, y) ∈ A
  · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Prod.mk (x i) ⁻¹' A from hy), ENNReal.ofReal_mul (div_pos (div_pos (hG _) hZ) (hF _)).le]
  · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ Prod.mk (x i) ⁻¹' A from hy), mul_zero]

/-- **l. 6171**: the logarithm of the sum grows at most linearly -/
theorem abs_log_sum_le (hc : ∀ i, 0 < c i) (hb : 0 < b) (hβ : Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) β) :
    ∃ C : ℝ, ∀ y, |Real.log (∑ j, c j * (lap ε (atomic c x) (x j) / facZ ε c x) * Real.exp (⟪x j, y⟫ / ε.1) / lap ε β (x j))| ≤ C * (1 + ‖y‖) := by
  have hε := ε.2
  have hF := fun z => lap_pos (ε := ε) hb hβ z
  have hG := fun z => lap_atomic_pos (ε := ε) (x := x) hc z
  have hZ := facZ_pos (ε := ε) (x := x) hc
  set k : Fin n → ℝ := fun j => c j * (lap ε (atomic c x) (x j) / facZ ε c x) / lap ε β (x j) with hk
  have hk0 : ∀ j, 0 < k j := fun j => div_pos (mul_pos (hc j) (div_pos (hG _) hZ)) (hF _)
  set R := (∑ j, ‖x j‖) / ε.1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hK : 0 < ∑ j, k j := Finset.sum_pos (fun j _ => hk0 j) Finset.univ_nonempty
  have hin : ∀ j y, |⟪x j, y⟫ / ε.1| ≤ R * ‖y‖ := fun j y => by
    rw [abs_div, abs_of_pos hε, hR, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) hε.le
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => ‖x j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)
  refine ⟨|Real.log (∑ j, k j)| + R, fun y => ?_⟩
  have e : ∑ j, c j * (lap ε (atomic c x) (x j) / facZ ε c x) * Real.exp (⟪x j, y⟫ / ε.1) / lap ε β (x j) = ∑ j, k j * Real.exp (⟪x j, y⟫ / ε.1) :=
    Finset.sum_congr rfl fun j _ => by rw [hk]; ring
  have h1 : (∑ j, k j) * Real.exp (-(R * ‖y‖)) ≤ ∑ j, k j * Real.exp (⟪x j, y⟫ / ε.1) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hin j y)).1) (hk0 j).le
  have h2 : ∑ j, k j * Real.exp (⟪x j, y⟫ / ε.1) ≤ (∑ j, k j) * Real.exp (R * ‖y‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (abs_le.1 (hin j y)).2) (hk0 j).le
  have h3 := Real.log_le_log (mul_pos hK (Real.exp_pos _)) h1
  have h4 := Real.log_le_log ((mul_pos hK (Real.exp_pos _)).trans_le h1) h2
  rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp] at h3 h4
  have h5 := neg_abs_le (Real.log (∑ j, k j)); have h6 := le_abs_self (Real.log (∑ j, k j))
  have h7 := mul_nonneg (abs_nonneg (Real.log (∑ j, k j))) (norm_nonneg y)
  rw [e, abs_le]
  constructor <;> nlinarith
end SGF

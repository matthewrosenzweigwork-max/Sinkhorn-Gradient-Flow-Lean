module
public import SinkhornGradientFlow.GaussianTarget.Midpoint
public import SinkhornGradientFlow.GaussianTarget.Reference
import SinkhornGradientFlow.Plans.OptimalPlanSpec

/-! # The bridge between the two variables of the self plan

(midscale), (bridge) and (mass-b) of the manuscript (lines 3898-3901 and 4092-4150): with the Gaussian transition
`R(x,·) = N(Γ^{1/2} x, Σ(I - Γ))`, `R² = P`, the measure `r(x,z) r(z,x') b_q(dx) γ(dz) b_q(dx')` is the law of
`(X, M, X')`, and `b_q` has mass at most one. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} {q : PTwo (E d)} {f : E d → ℝ}

/-- (midscale): `M_i = 2 √ρ_i Z_i / (1 + ρ_i)` -/
def midScale (ρ : Fin d → ℝ) (z : E d) : E d := scalePoint (fun i => 2 * √(ρ i) / (1 + ρ i)) z

@[fun_prop]
theorem measurable_midScale (ρ : Fin d → ℝ) : Measurable (midScale ρ) := by unfold midScale scalePoint; fun_prop

/-- `M` as a function on the space of `((X, X'), G)` -/
def midM (ε : Coeff) (ρ : Fin d → ℝ) (w : (E d × E d) × E d) : E d := midScale ρ (smoothMidpoint ε w)

@[fun_prop]
theorem measurable_midM (ε : Coeff) (ρ : Fin d → ℝ) : Measurable (midM ε ρ) := by unfold midM; fun_prop

/-- the density `r(x,z)` of `R(x,·) = N(Γ^{1/2} x, Σ(I - Γ))` with respect to `γ` -/
def halfDensity (β ρ : Fin d → ℝ) (x z : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussRowDensity β (fun i => √(ρ i)) x z)

@[fun_prop]
theorem measurable_halfDensity (β ρ : Fin d → ℝ) : Measurable fun p : E d × E d => halfDensity β ρ p.1 p.2 := by
  unfold halfDensity; fun_prop

theorem halfDensity_comm (x z : E d) : halfDensity β ρ x z = halfDensity β ρ z x := by
  rw [halfDensity, gaussRowDensity_comm, halfDensity]

theorem sq_sqrt_lt_one (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (i : Fin d) : √(ρ i) ^ 2 < 1 := by
  rw [Real.sq_sqrt (hρ i).pos.le]; exact (hρ i).lt_one

/-- `R(x,·)` has the density `r(x,·)` -/
theorem halfRow_eq (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x : E d) :
    multivariateGaussian (scalePoint (fun i => √(ρ i)) x) (Matrix.diagonal fun i => β i * (1 - ρ i)) =
      (multivariateGaussian 0 (Matrix.diagonal β)).withDensity fun z => halfDensity β ρ x z := by
  have h := gaussRow_eq_withDensity (fun i => (hρ i).var_pos) (sq_sqrt_lt_one hρ) x
  simp only [Real.sq_sqrt (hρ _).pos.le] at h
  exact h

/-- **`R² = P` at the level of densities**, for every `x`, `x'` -/
theorem lintegral_halfDensity_mul (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x x' : E d) :
    ∫⁻ z, halfDensity β ρ x z * halfDensity β ρ z x' ∂multivariateGaussian 0 (Matrix.diagonal β) =
      ENNReal.ofReal (Real.exp ((⟪x, x'⟫ - gaussPot ε ρ x - gaussPot ε ρ x') / ε.1)) := by
  have h := lintegral_gaussRowDensity_mul (fun i => (hρ i).var_pos) (sq_sqrt_lt_one hρ) (sq_sqrt_lt_one hρ) x x'
  simp only [Real.mul_self_sqrt (hρ _).pos.le] at h
  rw [← gaussRowDensity_eq_exp hρ]
  exact h

/-- on one axis: the product of the two densities is the density of `P` times the density of the law of `M_i`
given `X_i`, `X'_i` -/
theorem lineExponent_bridge {b r x x' z : ℝ} (hb : 0 < b) (h0 : 0 < r) (h1 : r < 1) :
    lineExponent b (√r) x z + lineExponent b (√r) z x' =
      lineExponent b r x x' + lineExponent b (√(2 * r / (1 + r))) (√(2 * r / (1 + r)) * (x + x') / (2 * √r)) z := by
  have hs : √r ^ 2 = r := Real.sq_sqrt h0.le
  have hs0 : 0 < √r := Real.sqrt_pos.2 h0
  have ht : √(2 * r / (1 + r)) ^ 2 = 2 * r / (1 + r) := Real.sq_sqrt (by positivity)
  have e1 : 1 - 2 * r / (1 + r) = (1 - r) / (1 + r) := by field_simp; ring
  have h2 : 0 < 1 - r := by linarith
  have hlog : Real.log (1 - r ^ 2) + Real.log ((1 - r) / (1 + r)) = 2 * Real.log (1 - r) := by
    rw [← Real.log_mul (by nlinarith) (by positivity), show (1 - r ^ 2) * ((1 - r) / (1 + r)) = (1 - r) ^ 2 by
      field_simp; ring, Real.log_pow]
    norm_num
  have h3 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  unfold lineExponent
  set t := √(2 * r / (1 + r))
  have q1 : 2 * t * (t * (x + x') / (2 * √r)) * z = 2 * √r * (x + x') * z / (1 + r) := by
    have : 2 * t * (t * (x + x') / (2 * √r)) * z = t ^ 2 * (x + x') * z / √r := by field_simp
    rw [this, ht]
    field_simp
    rw [hs]; ring
  have q2 : t ^ 2 * (t * (x + x') / (2 * √r)) ^ 2 = r * (x + x') ^ 2 / (1 + r) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, hs, ht]
    field_simp
  rw [q1, q2, hs, ht, e1]
  have q3 : (2 * √r * x * z - r * x ^ 2 - r * z ^ 2) / (2 * b * (1 - r)) +
      (2 * √r * z * x' - r * z ^ 2 - r * x' ^ 2) / (2 * b * (1 - r)) =
      (2 * r * x * x' - r ^ 2 * x ^ 2 - r ^ 2 * x' ^ 2) / (2 * b * (1 - r ^ 2)) +
        (2 * √r * (x + x') * z / (1 + r) - r * (x + x') ^ 2 / (1 + r) ^ 2 - 2 * r / (1 + r) * z ^ 2) /
          (2 * b * ((1 - r) / (1 + r))) := by
    rw [h3]
    field_simp
    ring
  linear_combination q3 + hlog / 2

/-- the conditional mean of `M` given `X = x`, `X' = x'` -/
def bridgeMean (ρ : Fin d → ℝ) (x x' : E d) : E d := WithLp.toLp 2 fun i => √(ρ i) * (x i + x' i) / (1 + ρ i)

/-- the product of the two densities is the density of `P` times a Gaussian law -/
theorem withDensity_bridge (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x x' : E d) {F : E d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, halfDensity β ρ x z * halfDensity β ρ z x' * F z ∂multivariateGaussian 0 (Matrix.diagonal β) =
      ENNReal.ofReal (Real.exp ((⟪x, x'⟫ - gaussPot ε ρ x - gaussPot ε ρ x') / ε.1)) *
        ∫⁻ z, F z ∂multivariateGaussian (bridgeMean ρ x x')
          (Matrix.diagonal fun i => ε.1 * ρ i / (1 + ρ i) ^ 2) := by
  have hε := ε.2
  set t : Fin d → ℝ := fun i => √(2 * ρ i / (1 + ρ i)) with ht
  set u : E d := WithLp.toLp 2 fun i => t i * (x i + x' i) / (2 * √(ρ i)) with hu
  have hp (i) := (hρ i).pos
  have ht2 (i) : t i ^ 2 = 2 * ρ i / (1 + ρ i) := Real.sq_sqrt (by have := hp i; positivity)
  have ht1 (i) : t i ^ 2 < 1 := by
    rw [ht2, div_lt_one (by linarith [hp i])]; linarith [(hρ i).lt_one]
  have e1 (z : E d) : halfDensity β ρ x z * halfDensity β ρ z x' = ENNReal.ofReal (gaussRowDensity β ρ x x') *
      ENNReal.ofReal (gaussRowDensity β t u z) := by
    rw [halfDensity, halfDensity, ← ENNReal.ofReal_mul (gaussRowDensity_pos _ _ _ _).le,
      ← ENNReal.ofReal_mul (gaussRowDensity_pos _ _ _ _).le]
    simp only [gaussRowDensity, ← Real.exp_add, ← Finset.sum_add_distrib]
    congr 2
    exact Finset.sum_congr rfl fun i _ => lineExponent_bridge (hρ i).var_pos (hp i) (hρ i).lt_one
  have e2 : multivariateGaussian (bridgeMean ρ x x') (Matrix.diagonal fun i => ε.1 * ρ i / (1 + ρ i) ^ 2) =
      (multivariateGaussian 0 (Matrix.diagonal β)).withDensity fun z => ENNReal.ofReal (gaussRowDensity β t u z) := by
    rw [← gaussRow_eq_withDensity (fun i => (hρ i).var_pos) ht1]
    congr 2
    · ext i
      have h1 : 0 < √(ρ i) := Real.sqrt_pos.2 (hp i)
      have h2 : √(ρ i) ^ 2 = ρ i := Real.sq_sqrt (hp i).le
      have h3 := hp i
      change √(ρ i) * (x i + x' i) / (1 + ρ i) = t i * (t i * (x i + x' i) / (2 * √(ρ i)))
      have : t i * (t i * (x i + x' i) / (2 * √(ρ i))) = t i ^ 2 * (x i + x' i) / (2 * √(ρ i)) := by ring
      rw [this, ht2]
      field_simp
      rw [h2]; ring
    · funext i
      have h3 := hp i
      rw [ht2]
      have h4 := (hρ i).eq
      field_simp
      linarith
  have hr (s : Fin d → ℝ) (y : E d) : Measurable fun z => ENNReal.ofReal (gaussRowDensity β s y z) :=
    ((measurable_gaussRowDensity β s).comp measurable_prodMk_left).ennreal_ofReal
  rw [e2, lintegral_withDensity_eq_lintegral_mul _ (hr t u) hF, ← gaussRowDensity_eq_exp hρ,
    ← lintegral_const_mul _ ((hr t u).mul hF)]
  refine lintegral_congr fun z => ?_
  rw [e1, Pi.mul_apply, mul_assoc]

/-- the law of `M` given `X = x`, `X' = x'` -/
theorem map_midM (hρ : ∀ i, IsCorrelation ε (β i) (ρ i)) (x x' : E d) :
    (stdGaussian (E d)).map (fun g => midM ε ρ ((x, x'), g)) =
      multivariateGaussian (bridgeMean ρ x x') (Matrix.diagonal fun i => ε.1 * ρ i / (1 + ρ i) ^ 2) := by
  have hε := ε.2
  have hp (i) := (hρ i).pos
  have h0 : stdGaussian (E d) = multivariateGaussian 0 (Matrix.diagonal fun _ => 1) := by
    rw [Matrix.diagonal_one, multivariateGaussian_zero_one]
  rw [h0, multivariateGaussian_diagonal_eq _ fun _ => one_pos,
    multivariateGaussian_diagonal_eq _ fun i => by have := hp i; positivity, Measure.map_map (by fun_prop) (by fun_prop)]
  set c : Fin d → ℝ := fun i => √ε.1 * √(ρ i) / (1 + ρ i) with hc
  have h1 : (fun g => midM ε ρ ((x, x'), g)) ∘ (WithLp.toLp 2 : (Fin d → ℝ) → E d) =
      WithLp.toLp 2 ∘ fun g i => bridgeMean ρ x x' i + c i * g i := by
    funext g
    ext i
    simp only [Function.comp_apply, midM, midScale, scalePoint, smoothMidpoint, bridgeMean, hc, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul]
    ring
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  have h2 (i) : (gaussianReal ((0 : E d) i) (1 : ℝ).toNNReal).map (fun g => bridgeMean ρ x x' i + c i * g) =
      gaussianReal (bridgeMean ρ x x' i) (ε.1 * ρ i / (1 + ρ i) ^ 2).toNNReal := by
    have h3 : (fun g => bridgeMean ρ x x' i + c i * g) = (bridgeMean ρ x x' i + ·) ∘ (c i * ·) := rfl
    rw [h3, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · simp
    · apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (by have := hp i; positivity)]
      simp only [Real.toNNReal_one, mul_one, NNReal.coe_mk, hc]
      rw [div_pow, mul_pow, Real.sq_sqrt hε.le, Real.sq_sqrt (hp i).le]
  rw [← funext h2]
  exact Measure.pi_map_pi (f := fun i g => bridgeMean ρ x x' i + c i * g) fun i => by fun_prop

/-- `b_q(dx) = e^{(f_γ(x) - f_q(x))/ε} q(dx)` -/
def bridgeWeight (ε : Coeff) (ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) : Measure (E d) :=
  q.meas.withDensity fun x => ENNReal.ofReal (Real.exp ((gaussPot ε ρ x - f x) / ε.1))

instance : SigmaFinite (bridgeWeight ε ρ q f) := by unfold bridgeWeight; infer_instance

/-- `h(z) = ∫ r(z,x) db_q(x)`, which may be infinite at this stage -/
def bridgeMass (ε : Coeff) (β ρ : Fin d → ℝ) (q : PTwo (E d)) (f : E d → ℝ) (z : E d) : ℝ≥0∞ :=
  ∫⁻ x, halfDensity β ρ z x ∂bridgeWeight ε ρ q f

@[fun_prop]
theorem measurable_bridgeMass : Measurable (bridgeMass ε β ρ q f) :=
  Measurable.lintegral_prod_right' (f := fun p : E d × E d => halfDensity β ρ p.1 p.2) (by fun_prop)

/-- the self plan has the density (gausskernel) with respect to `b_q ⊗ b_q` -/
theorem IsDualPair.lintegral_optimalPlan_bridge (h : IsDualPair ε q q f f) {F : E d × E d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ z, F z ∂optimalPlan ε q q = ∫⁻ x, ∫⁻ x', ENNReal.ofReal
      (Real.exp ((⟪x, x'⟫ - gaussPot ε ρ x - gaussPot ε ρ x') / ε.1)) * F (x, x')
        ∂bridgeWeight ε ρ q f ∂bridgeWeight ε ρ q f := by
  have hf := h.measurable_left
  have hg : Measurable (gaussPot ε ρ : E d → ℝ) := measurable_gaussPot
  have h1 := h.measurable_density.ennreal_ofReal
  have hG : Measurable fun z : E d × E d => ENNReal.ofReal
      (Real.exp ((⟪z.1, z.2⟫ - gaussPot ε ρ z.1 - gaussPot ε ρ z.2) / ε.1)) * F z := by fun_prop
  rw [h.optimalPlan_eq, lintegral_withDensity_eq_lintegral_mul _ h1 hF, lintegral_prod _ (h1.mul hF).aemeasurable,
    bridgeWeight, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  have hG' : Measurable fun x' => ENNReal.ofReal
      (Real.exp ((⟪x, x'⟫ - gaussPot ε ρ x - gaussPot ε ρ x') / ε.1)) * F (x, x') := by fun_prop
  rw [Pi.mul_apply, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hG',
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x' => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add, ← Real.exp_add]
  congr 3; ring

/-- **(bridge)**: `r(x,z) r(z,x') b_q(dx) γ(dz) b_q(dx')` is the law of `(X, M, X')`, for integrals -/
theorem IsDualPair.lintegral_bridge (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) {F : E d × E d × E d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (w.1.1, midM ε ρ w, w.1.2) ∂midSpace ε q =
      ∫⁻ z, ∫⁻ x, ∫⁻ x', halfDensity β ρ x z * halfDensity β ρ z x' * F (x, z, x')
        ∂bridgeWeight ε ρ q f ∂bridgeWeight ε ρ q f ∂γ.meas := by
  rw [midSpace, lintegral_prod _ (by fun_prop)]
  have h1 (y : E d × E d) : ∫⁻ g, F (y.1, midM ε ρ (y, g), y.2) ∂stdGaussian (E d) =
      ∫⁻ z, F (y.1, z, y.2) ∂multivariateGaussian (bridgeMean ρ y.1 y.2)
          (Matrix.diagonal fun i => ε.1 * ρ i / (1 + ρ i) ^ 2) := by
    rw [← map_midM hρ, lintegral_map (by fun_prop) (by fun_prop)]
  have hm : Measurable fun y : E d × E d => ∫⁻ g, F (y.1, midM ε ρ (y, g), y.2) ∂stdGaussian (E d) :=
    Measurable.lintegral_prod_right' (f := fun p : (E d × E d) × E d => F (p.1.1, midM ε ρ p, p.1.2)) (by fun_prop)
  rw [h.lintegral_optimalPlan_bridge (ρ := ρ) hm]
  have h2 (x x' : E d) : ENNReal.ofReal (Real.exp ((⟪x, x'⟫ - gaussPot ε ρ x - gaussPot ε ρ x') / ε.1)) *
      ∫⁻ g, F (x, midM ε ρ ((x, x'), g), x') ∂stdGaussian (E d) =
      ∫⁻ z, halfDensity β ρ x z * halfDensity β ρ z x' * F (x, z, x') ∂γ.meas := by
    rw [hγ, withDensity_bridge hρ x x' (F := fun z => F (x, z, x')) (by fun_prop)]
    congr 1
    exact h1 (x, x')
  simp only [h2]
  have h3 (x : E d) : ∫⁻ x', (∫⁻ z, halfDensity β ρ x z * halfDensity β ρ z x' * F (x, z, x') ∂γ.meas)
      ∂bridgeWeight ε ρ q f = ∫⁻ z, ∫⁻ x', halfDensity β ρ x z * halfDensity β ρ z x' * F (x, z, x')
        ∂bridgeWeight ε ρ q f ∂γ.meas :=
    lintegral_lintegral_swap (f := fun x' z => halfDensity β ρ x z * halfDensity β ρ z x' * F (x, z, x'))
      (Measurable.aemeasurable (by unfold Function.uncurry halfDensity; fun_prop))
  simp only [h3]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact Measurable.lintegral_prod_right' (f := fun p : (E d × E d) × E d =>
    halfDensity β ρ p.1.1 p.1.2 * halfDensity β ρ p.1.2 p.2 * F (p.1.1, p.1.2, p.2))
    (by unfold halfDensity; fun_prop)

/-- **(bridge)** as an equality of measures -/
theorem IsDualPair.map_bridge (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    (midSpace ε q).map (fun w => (w.1.1, midM ε ρ w, w.1.2)) =
      ((bridgeWeight ε ρ q f).prod (γ.meas.prod (bridgeWeight ε ρ q f))).withDensity fun p =>
        halfDensity β ρ p.1 p.2.1 * halfDensity β ρ p.2.1 p.2.2 := by
  have hr : Measurable fun p : E d × E d × E d => halfDensity β ρ p.1 p.2.1 * halfDensity β ρ p.2.1 p.2.2 := by
    unfold halfDensity; fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hr hF, h.lintegral_bridge hρ hγ hF,
    lintegral_prod _ (hr.mul hF).aemeasurable]
  have h1 (x : E d) : ∫⁻ y, ((fun p : E d × E d × E d => halfDensity β ρ p.1 p.2.1 * halfDensity β ρ p.2.1 p.2.2) * F)
      (x, y) ∂γ.meas.prod (bridgeWeight ε ρ q f) = ∫⁻ z, ∫⁻ x', halfDensity β ρ x z * halfDensity β ρ z x' *
        F (x, z, x') ∂bridgeWeight ε ρ q f ∂γ.meas :=
    lintegral_prod _ ((hr.mul hF).comp measurable_prodMk_left).aemeasurable
  simp only [h1]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact Measurable.lintegral_prod_right' (f := fun p : (E d × E d) × E d =>
    halfDensity β ρ p.1.2 p.1.1 * halfDensity β ρ p.1.1 p.2 * F (p.1.2, p.1.1, p.2))
    (by unfold halfDensity; fun_prop)

/-- the law of `(M, X)`: `r(z,x) h(z) γ(dz) b_q(dx)` -/
theorem IsDualPair.lintegral_bridge_pair (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) {F : E d × E d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F (midM ε ρ w, w.1.1) ∂midSpace ε q = ∫⁻ z, bridgeMass ε β ρ q f z *
      ∫⁻ x, halfDensity β ρ z x * F (z, x) ∂bridgeWeight ε ρ q f ∂γ.meas := by
  rw [h.lintegral_bridge hρ hγ (F := fun p => F (p.2.1, p.1)) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  have hr : Measurable fun x => halfDensity β ρ z x := by unfold halfDensity; fun_prop
  have e (x x' : E d) : halfDensity β ρ x z * halfDensity β ρ z x' * F (z, x) =
      halfDensity β ρ z x * F (z, x) * halfDensity β ρ z x' := by rw [halfDensity_comm x z]; ring
  simp only [e]
  simp_rw [lintegral_const_mul _ hr]
  rw [lintegral_mul_const _ (by fun_prop), mul_comm]
  rfl

/-- the law of `M` is `h² γ` -/
theorem IsDualPair.map_midM_eq (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    (midSpace ε q).map (midM ε ρ) = γ.meas.withDensity fun z => bridgeMass ε β ρ q f z ^ 2 := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF,
    h.lintegral_bridge_pair hρ hγ (F := fun p => F p.1) (by fun_prop)]
  refine lintegral_congr fun z => ?_
  have hr : Measurable fun x => halfDensity β ρ z x := by unfold halfDensity; fun_prop
  simp only
  rw [lintegral_mul_const _ hr, Pi.mul_apply, sq, mul_assoc]
  rfl

/-- `∫ h² dγ = 1` -/
theorem IsDualPair.lintegral_bridgeMass_sq (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    ∫⁻ z, bridgeMass ε β ρ q f z ^ 2 ∂γ.meas = 1 := by
  have h1 := congrArg (fun μ : Measure (E d) => μ univ) (h.map_midM_eq hρ hγ)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  exact h1.symm

/-- **(mass-b)**: `b_q(ℝ^d) = ∫ h dγ ≤ 1` -/
theorem IsDualPair.bridgeWeight_univ_le (h : IsDualPair ε q q f f) (hρ : ∀ i, IsCorrelation ε (β i) (ρ i))
    (hγ : γ.meas = multivariateGaussian 0 (Matrix.diagonal β)) :
    bridgeWeight ε ρ q f univ = ∫⁻ z, bridgeMass ε β ρ q f z ∂γ.meas ∧ bridgeWeight ε ρ q f univ ≤ 1 := by
  have h1 : bridgeWeight ε ρ q f univ = ∫⁻ z, bridgeMass ε β ρ q f z ∂γ.meas := by
    unfold bridgeMass
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry halfDensity; fun_prop))]
    have (x : E d) : ∫⁻ z, halfDensity β ρ z x ∂γ.meas = 1 := by
      simp only [halfDensity_comm _ x]
      rw [hγ, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← halfRow_eq hρ, measure_univ]
    simp only [this, lintegral_one]
  refine ⟨h1, ?_⟩
  have h2 : 2 * ∫⁻ z, bridgeMass ε β ρ q f z ∂γ.meas ≤ 2 := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine (lintegral_mono (g := fun z => 1 + bridgeMass ε β ρ q f z ^ 2) fun z => ?_).trans_eq ?_
    · change 2 * bridgeMass ε β ρ q f z ≤ 1 + bridgeMass ε β ρ q f z ^ 2
      rcases eq_or_ne (bridgeMass ε β ρ q f z) ⊤ with ht | ht
      · simp [ht]
      · lift bridgeMass ε β ρ q f z to ℝ≥0 using ht with a
        have h5 : 2 * a ≤ 1 + a ^ 2 := by
          rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - 1)]
        exact_mod_cast h5
    · rw [lintegral_add_left measurable_const, h.lintegral_bridgeMass_sq hρ hγ, lintegral_one, measure_univ]
      norm_num
  rw [h1]
  have h3 : 2 * ∫⁻ z, bridgeMass ε β ρ q f z ∂γ.meas ≤ 2 * 1 := by simpa using h2
  calc ∫⁻ z, bridgeMass ε β ρ q f z ∂γ.meas = 2⁻¹ * (2 * ∫⁻ z, bridgeMass ε β ρ q f z ∂γ.meas) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2⁻¹ * (2 * 1) := by gcongr
    _ = 1 := by rw [mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

end SGF

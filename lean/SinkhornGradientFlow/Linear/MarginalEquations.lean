module
public import SinkhornGradientFlow.Linear.Operators
public import SinkhornGradientFlow.Linear.Construction

/-! # The two marginal equations (l. 5434–5450)

For displacements `H`, `J` of the two marginals the projection of `D = (H(X)·Y + X·J(Y))/ε` onto the functions with both conditional means
zero is `D - a(X) - b(Y)`, where `a`, `b` are given by the solution of `w₁ + P w₂ = f_H`, `w₂ + P w₁ = f_J`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {m L : ℝ} {U : V → ℝ}

/-- `w₁ + P w₂ = F₁`, `w₂ + P w₁ = F₂` is solvable for data of mean zero -/
theorem exists_marginal_solution (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {F₁ F₂ : V → ℝ} (h₁ : MemLp F₁ 2 p.meas) (h₂ : MemLp F₂ 2 p.meas)
    (k₁ : ∫ x, F₁ x ∂p.meas = 0) (k₂ : ∫ x, F₂ x ∂p.meas = 0) :
    ∃ w₁ w₂ : V → ℝ, MemLp w₁ 2 p.meas ∧ MemLp w₂ 2 p.meas ∧ ∫ x, w₁ x ∂p.meas = 0 ∧ ∫ x, w₂ x ∂p.meas = 0 ∧
      (∀ᵐ x ∂p.meas, w₁ x + avg ε p w₂ x = F₁ x) ∧ ∀ᵐ x ∂p.meas, w₂ x + avg ε p w₁ x = F₂ x := by
  have hε := ε.2
  obtain ⟨P, hP, -, -, -, hPi, hP0, hP1, -⟩ := exists_conditionalExpectation (ε := ε) hm hmL hp (isDualPair_selfPot ε p)
  have hPa : ∀ u, P u =ᵐ[p.meas] avg ε p u := fun u => by rw [← rowAverage_eq_avg (isDualPair_selfPot ε p)]; exact hP u
  set P₀ := P ∘L cen p with hP₀
  have hP₀n : ‖P₀‖ < 1 := by
    refine (P₀.opNorm_le_bound (by positivity) fun u => ?_).trans_lt hP1
    exact (hP0 _ (integral_cen u)).trans (mul_le_mul_of_nonneg_left (norm_cen_le u) (by positivity))
  obtain ⟨T, hT, -⟩ := exists_inverse_one_sub_sq hP₀n
  have h0 : ∀ u, ∫ x, u x ∂p.meas = 0 → P₀ u = P u := fun u hu => by rw [hP₀, ContinuousLinearMap.comp_apply, cen_of_integral_eq_zero hu]
  have hi₀ : ∀ u, ∫ x, P₀ u x ∂p.meas = 0 := fun u => (hPi _).trans (integral_cen u)
  have j₁ : ∫ x, h₁.toLp F₁ x ∂p.meas = 0 := (integral_congr_ae h₁.coeFn_toLp).trans k₁
  have j₂ : ∫ x, h₂.toLp F₂ x ∂p.meas = 0 := (integral_congr_ae h₂.coeFn_toLp).trans k₂
  set r := h₁.toLp F₁ - P (h₂.toLp F₂) with hr
  have hr0 : ∫ x, r x ∂p.meas = 0 := by rw [← inner_oneL, hr, inner_sub_right, inner_oneL, inner_oneL, hPi, j₁, j₂, sub_zero]
  set w := T r with hw
  have e0 : w - P₀ (P₀ w) = r := hT r
  have hw0 : ∫ x, w x ∂p.meas = 0 := by
    rw [← inner_oneL, sub_eq_iff_eq_add.1 e0, inner_add_right, inner_oneL, inner_oneL, hr0, hi₀, add_zero]
  rw [h0 _ (hi₀ w), h0 _ hw0] at e0
  set v := h₂.toLp F₂ - P w with hv
  have hv0 : ∫ x, v x ∂p.meas = 0 := by rw [← inner_oneL, hv, inner_sub_right, inner_oneL, inner_oneL, hPi, j₂, hw0, sub_zero]
  have e1 : w + P v = h₁.toLp F₁ := by
    have e3 : w + P v = (w - P (P w)) + P (h₂.toLp F₂) := by rw [hv, map_sub]; abel
    rw [e3, e0, hr]; abel
  have e2 : v + P w = h₂.toLp F₂ := by rw [hv]; abel
  refine ⟨w, v, Lp.memLp w, Lp.memLp v, hw0, hv0, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add w (P v), hPa v, h₁.coeFn_toLp] with x x1 x2 x3
    rw [← x3, ← e1, x1, Pi.add_apply, x2]
  · filter_upwards [Lp.coeFn_add v (P w), hPa w, h₂.coeFn_toLp] with x x1 x2 x3
    rw [← x3, ← e2, x1, Pi.add_apply, x2]

/-- the function `b(Y)` of the text -/
def sideTerm (ε : Coeff) (p : PTwo V) (U : V → ℝ) (J : V → V) (w : V → ℝ) (y : V) : ℝ :=
  score U J y + (ε.1)⁻¹ * ⟪condMean ε p p y, J y⟫ - w y

/-- `𝖯 D = D - a(X) - b(Y)` -/
def centredPart (ε : Coeff) (p : PTwo V) (U : V → ℝ) (H J : V → V) (w₁ w₂ : V → ℝ) (z : V × V) : ℝ :=
  (ε.1)⁻¹ * (⟪H z.1, z.2⟫ + ⟪z.1, J z.2⟫) - sideTerm ε p U H w₁ z.1 - sideTerm ε p U J w₂ z.2

theorem centredPart_swap (H J : V → V) (w₁ w₂ : V → ℝ) (x y : V) : centredPart ε p U H J w₁ w₂ (x, y) = centredPart ε p U J H w₂ w₁ (y, x) := by
  simp only [centredPart]
  rw [real_inner_comm (H x), real_inner_comm x]; ring

section
variable {H J : V → V} {w w₁ w₂ : V → ℝ}

theorem memLp_inner_mean (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) : MemLp (fun y => ⟪condMean ε p p y, J y⟫) 2 p.meas := by
  have cB := continuous_selfMean ε p
  have cJ := hJ.continuous
  exact Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro hJc fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_right])

theorem memLp_sideTerm (hU : IsPotential m L p U) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (hw : MemLp w 2 p.meas) :
    MemLp (sideTerm ε p U J w) 2 p.meas :=
  ((memLp_score hU hJ hJc).add ((memLp_inner_mean hJ hJc).const_mul _)).sub hw

theorem integrable_kern_smul (cJ : Continuous J) (hJc : HasCompactSupport J) (x : V) : Integrable (fun y => kern ε p x y * ⟪x, J y⟫) p.meas := by
  have ck := continuous_kern_right ε p x
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro hJc fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_right, mul_zero])

/-- `P b = ε⁻¹ x · P J - P w` -/
theorem avg_sideTerm (hG : HasGaussianMoment p.meas) (hU : IsPotential m L p U) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J) (hw : MemLp w 2 p.meas) (x : V) :
    avg ε p (sideTerm ε p U J w) x = (ε.1)⁻¹ * ∫ y, kern ε p x y * ⟪x, J y⟫ ∂p.meas - avg ε p w x := by
  have cJ := hJ.continuous
  have i1 := integrable_kern_mul (ε := ε) hG (memLp_score hU hJ hJc) x
  have i2 := integrable_kern_mul (ε := ε) hG ((memLp_inner_mean (ε := ε) (p := p) hJ hJc).const_mul (ε.1)⁻¹) x
  have i3 := integrable_kern_mul (ε := ε) hG hw x
  have i4 := integrable_kern_smul (ε := ε) (p := p) cJ hJc x
  have e1 : ∀ y, kern ε p x y * sideTerm ε p U J w y =
      (kern ε p x y * score U J y + kern ε p x y * ((ε.1)⁻¹ * ⟪condMean ε p p y, J y⟫)) - kern ε p x y * w y := fun y => by rw [sideTerm]; ring
  have i12 : Integrable (fun y => kern ε p x y * score U J y + kern ε p x y * ((ε.1)⁻¹ * ⟪condMean ε p p y, J y⟫)) p.meas := i1.add i2
  rw [avg, integral_congr_ae (ae_of_all _ e1), integral_sub i12 i3, integral_add i1 i2]
  have e2 := avg_score (ε := ε) hU hJ hJc x
  rw [avg] at e2
  have e3 : ∀ y, kern ε p x y * ((ε.1)⁻¹ * ⟪condMean ε p p y, J y⟫) = (ε.1)⁻¹ * (kern ε p x y * ⟪x, J y⟫ - kern ε p x y * ⟪J y, x - condMean ε p p y⟫) := fun y => by
    rw [inner_sub_right, real_inner_comm x, real_inner_comm (condMean ε p p y)]; ring
  have i5 : Integrable (fun y => kern ε p x y * ⟪J y, x - condMean ε p p y⟫) p.meas := by
    have ck := continuous_kern_right ε p x
    have cB := continuous_selfMean ε p
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro hJc fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_left, mul_zero])
  rw [e2, integral_congr_ae (ae_of_all _ e3), integral_const_mul, integral_sub i4 i5, avg]
  ring

theorem memLp_inner_id (h : V) : MemLp (fun y => ⟪h, y⟫) 2 p.meas := p.memLp_id.const_inner h

theorem integral_kern_inner (x h : V) : ∫ y, kern ε p x y * ⟪h, y⟫ ∂p.meas = ⟪h, condMean ε p p x⟫ := by
  rw [← integral_kern_smul_id, ← integral_inner (integrable_kern_smul_id ε p x)]
  exact integral_congr_ae (ae_of_all _ fun y => (real_inner_smul_right _ _ _).symm)

theorem integrable_kern_centredPart (hG : HasGaussianMoment p.meas) (hU : IsPotential m L p U) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J)
    (hw₂ : MemLp w₂ 2 p.meas) (x : V) : Integrable (fun y => kern ε p x y * centredPart ε p U H J w₁ w₂ (x, y)) p.meas ∧
    ∫ y, kern ε p x y * centredPart ε p U H J w₁ w₂ (x, y) ∂p.meas = w₁ x + avg ε p w₂ x - score U H x := by
  have i1 := (integrable_kern_mul (ε := ε) hG (memLp_inner_id (p := p) (H x)) x).const_mul (ε.1)⁻¹
  have i2 := (integrable_kern_smul (ε := ε) (p := p) hJ.continuous hJc x).const_mul (ε.1)⁻¹
  have i3 := (integrable_kern ε p x).mul_const (sideTerm ε p U H w₁ x)
  have i4 := integrable_kern_mul (ε := ε) hG (memLp_sideTerm (ε := ε) hU hJ hJc hw₂) x
  have i12 : Integrable (fun y => (ε.1)⁻¹ * (kern ε p x y * ⟪H x, y⟫) + (ε.1)⁻¹ * (kern ε p x y * ⟪x, J y⟫)) p.meas := i1.add i2
  have i34 : Integrable (fun y => kern ε p x y * sideTerm ε p U H w₁ x + kern ε p x y * sideTerm ε p U J w₂ y) p.meas := i3.add i4
  have e1 : ∀ y, kern ε p x y * centredPart ε p U H J w₁ w₂ (x, y) =
      ((ε.1)⁻¹ * (kern ε p x y * ⟪H x, y⟫) + (ε.1)⁻¹ * (kern ε p x y * ⟪x, J y⟫)) -
        (kern ε p x y * sideTerm ε p U H w₁ x + kern ε p x y * sideTerm ε p U J w₂ y) := fun y => by rw [centredPart]; ring
  refine ⟨(i12.sub i34).congr (ae_of_all _ fun y => (e1 y).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ e1), integral_sub i12 i34, integral_add i1 i2, integral_add i3 i4, integral_const_mul, integral_const_mul,
    integral_mul_const, integral_kern, integral_kern_inner]
  have e2 := avg_sideTerm (ε := ε) hG hU hJ hJc hw₂ x
  rw [avg] at e2
  rw [e2, sideTerm, real_inner_comm (H x)]
  ring

/-- both conditional means of `𝖯 D` vanish -/
theorem centredPart_centred (hG : HasGaussianMoment p.meas) (hU : IsPotential m L p U) (hJ : ContDiff ℝ ∞ J) (hJc : HasCompactSupport J)
    (hw₂ : MemLp w₂ 2 p.meas) (e : ∀ᵐ x ∂p.meas, w₁ x + avg ε p w₂ x = score U H x) :
    ∀ᵐ x ∂p.meas, ∫ y, kern ε p x y * centredPart ε p U H J w₁ w₂ (x, y) ∂p.meas = 0 := by
  filter_upwards [e] with x hx
  rw [(integrable_kern_centredPart hG hU hJ hJc hw₂ x).2, hx, sub_self]

end
end SGF.Lin

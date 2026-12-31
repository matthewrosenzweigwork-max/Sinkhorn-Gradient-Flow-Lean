module
public import SinkhornGradientFlow.Line.GaussianLine
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The mass constraint of the cross plan of the two-site example (lines 3540-3544)

The probability of the upper site given `Y` is `ℓ(Y) = σ(α + RY/ε)`.  The constraint `E ℓ(Y) = w`
determines `α` uniquely and smoothly in `R`, and `b = E ℓ² / w`.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF Real Polynomial
open scoped NNReal ContDiff
noncomputable section
namespace SGF.Line

variable (ε : Coeff)

/-- `ℓ(y) = 1/(1 + e^{-α - Ry/ε})` -/
def ell (α R y : ℝ) : ℝ := (1 + exp (-α - R * y / ε.1))⁻¹

lemma ell_eq (α R y : ℝ) : ell ε α R y = sigmoid (α + R / ε.1 * y) := by
  rw [ell, sigmoid_def]
  congr 3
  ring

lemma J_zero (P : ℝ[X]) (α t : ℝ) : J ε 0 P (α, t) = ∫ y, P.eval (sigmoid (α + t * y)) ∂gam ε := by
  simp only [J, pow_zero, one_mul]

lemma J_one (P : ℝ[X]) (α t : ℝ) : J ε 1 P (α, t) = ∫ y, y * P.eval (sigmoid (α + t * y)) ∂gam ε := by
  simp only [J, pow_one]

/-- the derivative in `α` of the mass is positive -/
lemma J_Dq_X_pos (p : ℝ × ℝ) : 0 < J ε 0 (Dq X) p := by
  have h : ∀ y : ℝ, 0 < y ^ 0 * (Dq X).eval (sigmoid (p.1 + p.2 * y)) := by
    intro y
    have h1 := sigmoid_pos (p.1 + p.2 * y)
    have h2 := sub_pos.2 (sigmoid_lt_one (p.1 + p.2 * y))
    simpa [Dq] using mul_pos h1 h2
  rw [J, integral_pos_iff_support_of_nonneg (fun y => (h y).le) (integrable_integrand ε 0 _ p)]
  have : Function.support (fun y : ℝ => y ^ 0 * (Dq X).eval (sigmoid (p.1 + p.2 * y))) = univ :=
    eq_univ_of_forall fun y => (h y).ne'
  rw [this, measure_univ]
  exact one_pos

lemma hasDerivAt_mass (α t : ℝ) :
    HasDerivAt (fun a => J ε 0 X (a, t)) (J ε 0 (Dq X) (α, t)) α := by
  have h := (hasFDerivAt_J ε 0 X (α, t)).comp_hasDerivAt α
    ((hasDerivAt_id α).prodMk (hasDerivAt_const α t))
  refine h.congr_deriv ?_
  simp [J']

lemma strictMono_mass (t : ℝ) : StrictMono fun a => J ε 0 X (a, t) :=
  strictMono_of_deriv_pos fun a => by
    rw [(hasDerivAt_mass ε a t).deriv]
    exact J_Dq_X_pos ε (a, t)

lemma tendsto_mass (t : ℝ) {F : Filter ℝ} [F.IsCountablyGenerated] {c : ℝ}
    (h : Tendsto sigmoid F (𝓝 c)) (hF : ∀ y : ℝ, Tendsto (fun a => a + t * y) F F) :
    Tendsto (fun a => J ε 0 X (a, t)) F (𝓝 c) := by
  have h1 : Tendsto (fun a => ∫ y, sigmoid (a + t * y) ∂gam ε) F (𝓝 (∫ _ : ℝ, c ∂gam ε)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun a => (continuous_sigmoid.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun a => Eventually.of_forall fun y => ?_) (integrable_const 1)
      (Eventually.of_forall fun y => h.comp (hF y))
    rw [Real.norm_eq_abs, abs_of_pos (sigmoid_pos _)]
    exact sigmoid_le_one _
  simp only [integral_const, probReal_univ, one_smul] at h1
  refine h1.congr fun a => ?_
  rw [J_zero]
  simp

/-- the constraint `E ℓ = w` has exactly one solution `α` -/
lemma existsUnique_shift {w : ℝ} (hw : 0 < w) (hw1 : w < 1) (t : ℝ) :
    ∃! α, J ε 0 X (α, t) = w := by
  have h1 := tendsto_mass ε t tendsto_sigmoid_atTop
    fun y => tendsto_atTop_add_const_right _ _ tendsto_id
  have h0 := tendsto_mass ε t tendsto_sigmoid_atBot
    fun y => tendsto_atBot_add_const_right _ _ tendsto_id
  obtain ⟨a, ha⟩ := (h0.eventually_lt_const hw).exists
  obtain ⟨b, hb⟩ := (h1.eventually_const_lt hw1).exists
  have hc : Continuous fun a => J ε 0 X (a, t) :=
    continuous_iff_continuousAt.2 fun a => (hasDerivAt_mass ε a t).continuousAt
  have hab : a ≤ b := ((strictMono_mass ε t).lt_iff_lt.1 (ha.trans hb)).le
  obtain ⟨α, -, hα⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨α, hα, fun β hβ => (strictMono_mass ε t).injective (hβ.trans hα.symm)⟩

/-- `α(R)` -/
def crossShift (w R : ℝ) : ℝ := Function.invFun (fun a => J ε 0 X (a, R / ε.1)) w

variable {w : ℝ}

lemma crossShift_spec (hw : 0 < w) (hw1 : w < 1) (R : ℝ) :
    J ε 0 X (crossShift ε w R, R / ε.1) = w :=
  Function.invFun_eq (f := fun a => J ε 0 X (a, R / ε.1)) (existsUnique_shift ε hw hw1 _).exists

lemma crossShift_unique (hw : 0 < w) (hw1 : w < 1) {R α : ℝ} (h : J ε 0 X (α, R / ε.1) = w) :
    α = crossShift ε w R :=
  (strictMono_mass ε _).injective (h.trans (crossShift_spec ε hw hw1 R).symm)

/-- `α` is smooth in `R` -/
lemma contDiff_crossShift (hw : 0 < w) (hw1 : w < 1) : ContDiff ℝ ∞ (crossShift ε w) := by
  refine contDiff_iff_contDiffAt.2 fun R0 => ?_
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => (J ε 0 X (p.1, p.2 / ε.1), p.2) with hΦ
  set p0 : ℝ × ℝ := (crossShift ε w R0, R0) with hp0
  set A := J ε 0 (Dq X) (p0.1, p0.2 / ε.1) with hA
  set B := J ε 1 (Dq X) (p0.1, p0.2 / ε.1) / ε.1 with hB
  have hA0 : A ≠ 0 := (J_Dq_X_pos ε _).ne'
  set fwd : ℝ × ℝ →L[ℝ] ℝ × ℝ := (A • ContinuousLinearMap.fst ℝ ℝ ℝ
    + B • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hfwd
  set bwd : ℝ × ℝ →L[ℝ] ℝ × ℝ := (A⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
    - (A⁻¹ * B) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hbwd
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun p => by
      refine Prod.ext ?_ rfl
      simp only [hfwd, hbwd, ContinuousLinearMap.prod_apply, _root_.sub_apply,
        _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp
      ring)
    (fun p => by
      refine Prod.ext ?_ rfl
      simp only [hfwd, hbwd, ContinuousLinearMap.prod_apply, _root_.sub_apply,
        _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      field_simp
      ring) with he
  have hsm : ContDiff ℝ ∞ Φ := by
    refine ContDiff.prodMk ?_ contDiff_snd
    exact (contDiff_J ε 0 X).comp (contDiff_fst.prodMk (contDiff_snd.div_const _))
  have hd : HasFDerivAt Φ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) p0 := by
    have hm : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2 / ε.1))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε.1⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p0 := by
      refine hasFDerivAt_fst.prodMk ?_
      simp only [div_eq_inv_mul]
      exact hasFDerivAt_snd.const_mul _
    have h1 := (hasFDerivAt_J ε 0 X (p0.1, p0.2 / ε.1)).comp p0 hm
    refine (h1.prodMk hasFDerivAt_snd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => Prod.ext ?_ rfl
    change J' ε 0 X (p0.1, p0.2 / ε.1) (p.1, ε.1⁻¹ * p.2) = A * p.1 + B * p.2
    simp only [J', _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, zero_add, hA, hB]
    ring
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hstr := hsm.contDiffAt.hasStrictFDerivAt' hd hn
  have hinv := hsm.contDiffAt.to_localInverse hd hn
  have hR : ∀ᶠ z in 𝓝 (Φ p0), Φ (hsm.contDiffAt.localInverse hd hn z) = z :=
    hstr.eventually_right_inverse
  have hΦ0 : Φ p0 = (w, R0) := by
    simp only [hΦ, hp0, crossShift_spec ε hw hw1]
  have hpath : ContDiff ℝ ∞ fun R : ℝ => ((w, R) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
  have h2 : ContDiffAt ℝ ∞ (fun R => (hsm.contDiffAt.localInverse hd hn (w, R)).1) R0 := by
    rw [hΦ0] at hinv
    exact contDiffAt_fst.comp R0 (hinv.comp R0 hpath.contDiffAt)
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ R in 𝓝 R0, Φ (hsm.contDiffAt.localInverse hd hn (w, R)) = (w, R) := by
    rw [hΦ0] at hR
    exact hpath.continuous.continuousAt.eventually hR
  filter_upwards [h3] with R h
  have h4 := congrArg Prod.snd h
  have h5 := congrArg Prod.fst h
  simp only [hΦ] at h4 h5
  rw [h4] at h5
  exact (crossShift_unique ε hw hw1 h5).symm

/-- `b = E ℓ² / w` -/
def crossB (w R : ℝ) : ℝ := J ε 0 (X ^ 2) (crossShift ε w R, R / ε.1) / w

lemma crossB_eq (w R : ℝ) :
    crossB ε w R = (∫ y, ell ε (crossShift ε w R) R y ^ 2 ∂gam ε) / w := by
  simp only [crossB, J_zero, eval_pow, eval_X, ell_eq]

end SGF.Line

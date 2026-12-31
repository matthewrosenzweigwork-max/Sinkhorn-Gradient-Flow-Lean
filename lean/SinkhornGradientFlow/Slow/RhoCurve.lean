module

public import SinkhornGradientFlow.Slow.Defs
import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Proposition C.11: the scalar equation `ρ' = κ(2-ρ)(1-ρ²)` (l. 18112–18122 and 18171–18173) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

/-- the solution of a scalar linear equation -/
theorem linear_scalar {z a : ℝ → ℝ} (hz : ∀ u ≥ 0, HasDerivAt z (a u * z u) u) (ha : ContinuousOn a (Ici 0)) {u : ℝ} (hu : 0 ≤ u) :
    z u = z 0 * Real.exp (∫ s in (0 : ℝ)..u, a s) := by
  set b : ℝ → ℝ := fun s => a (max s 0) with hb
  have cb : Continuous b := ha.comp_continuous (by fun_prop) fun s => le_max_right _ _
  have dA : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, b r) (b s) s := fun s => (cb.integral_hasStrictDerivAt 0 s).hasDerivAt
  have d : ∀ s ≥ 0, HasDerivAt (fun s => z s * Real.exp (-∫ r in (0 : ℝ)..s, b r)) 0 s := fun s hs => by
    refine ((hz s hs).fun_mul (dA s).fun_neg.exp).congr_deriv ?_
    have : b s = a s := by simp only [hb, max_eq_left hs]
    rw [this]; ring
  have c := constant_of_has_deriv_right_zero (fun s hs => (d s hs.1).continuousAt.continuousWithinAt) (fun s hs => (d s hs.1).hasDerivWithinAt) u ⟨hu, le_rfl⟩
  have e : ∫ r in (0 : ℝ)..u, b r = ∫ r in (0 : ℝ)..u, a r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hu] at hr
    simp only [hb, max_eq_left hr.1]
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, e] at c
  rw [← c, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

theorem kappa_pos (D : Data J e e') : 0 < D.kappa := div_pos (pow_pos D.pair.eta_pos 4) (by positivity)

theorem exists_rho (D : Data J e e') : ∃ ρ, D.IsRho ρ := by
  have k0 := D.kappa_pos
  set c : ℝ → ℝ := fun x => max 0 (min x 1) with hc
  have c01 : ∀ x, c x ∈ Icc (0 : ℝ) 1 := fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have cc : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → c x = x := fun hx => by simp only [hc, min_eq_left hx.2, max_eq_right hx.1]
  set f : ℝ → ℝ := fun x => D.kappa * (2 - c x) * (1 - c x ^ 2) with hf
  have hL : LipschitzWith (10 * D.kappa).toNNReal f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    have h1 : |c x - c y| ≤ |x - y| := by
      refine (abs_max_sub_max_le_max 0 (min x 1) 0 (min y 1)).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      refine (abs_min_sub_min_le_max x 1 y 1).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    have hx := c01 x
    have hy := c01 y
    have e : f x - f y = D.kappa * (c x - c y) * (-1 - 2 * (c x + c y) + (c x ^ 2 + c x * c y + c y ^ 2)) := by simp only [hf]; ring
    have h2 : |-1 - 2 * (c x + c y) + (c x ^ 2 + c x * c y + c y ^ 2)| ≤ 10 := by
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2]
    rw [e, abs_mul, abs_mul, abs_of_pos k0]
    calc D.kappa * |c x - c y| * _ ≤ D.kappa * |x - y| * 10 := mul_le_mul (mul_le_mul_of_nonneg_left h1 k0.le) h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  set fl := flowOfLipschitz f hL with hfl
  have d : ∀ x u, HasDerivAt (fun s => fl s x) (f (fl u x)) u := fun x u => hasDerivAt_flowOfLipschitz hL x u
  have f0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (mul_nonneg k0.le (by linarith [(c01 x).2])) (by nlinarith [(c01 x).1, (c01 x).2])
  have mono : Monotone fun s => fl s 0 := monotone_of_deriv_nonneg (fun u => (d 0 u).differentiableAt) fun u => by rw [(d 0 u).deriv]; exact f0 _
  have z0 : fl 0 0 = 0 := fl.map_zero_apply 0
  have one : ∀ t, fl t 1 = 1 := (forall_flowOfLipschitz_eq_self_iff hL 1).2 (by simp only [hf, cc (x := 1) ⟨zero_le_one, le_rfl⟩]; ring)
  have lt1 : ∀ u ≥ 0, fl u 0 ≤ 1 := fun u hu => by
    by_contra h
    push Not at h
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc hu (fun s _ => (d 0 s).continuousAt.continuousWithinAt) (show (1 : ℝ) ∈ Icc (fl 0 0) (fl u 0) from ⟨z0.trans_le zero_le_one, h.le⟩)
    have h2 := congrArg (fl (-r)) hr
    rw [one, ← fl.map_add, neg_add_cancel, z0] at h2
    exact zero_ne_one h2
  refine ⟨fun s => fl s 0, z0, fun u hu => (d 0 u).congr_deriv ?_⟩
  have := cc ⟨z0.symm.trans_le (mono hu), lt1 u hu⟩
  simp only [hf, this]

theorem IsRho.bounds {ρ : ℝ → ℝ} (h : D.IsRho ρ) {u : ℝ} (hu : 0 ≤ u) : ρ u ∈ Ico (0 : ℝ) 1 ∧ 1 - ρ u ≤ Real.exp (-D.kappa * u) := by
  have k0 := D.kappa_pos
  have cρ : ContinuousOn ρ (Ici 0) := fun s hs => (h.2 s hs).continuousAt.continuousWithinAt
  have d1 : ∀ s ≥ 0, HasDerivAt (fun s => 1 - ρ s) (-(D.kappa * (2 - ρ s) * (1 + ρ s)) * (1 - ρ s)) s := fun s hs =>
    ((h.2 s hs).const_sub 1).congr_deriv (by ring)
  have d2 : ∀ s ≥ 0, HasDerivAt (fun s => 1 + ρ s) (D.kappa * (2 - ρ s) * (1 - ρ s) * (1 + ρ s)) s := fun s hs =>
    ((h.2 s hs).const_add 1).congr_deriv (by ring)
  have e1 : ∀ s ≥ 0, 1 - ρ s = Real.exp (∫ r in (0 : ℝ)..s, -(D.kappa * (2 - ρ r) * (1 + ρ r))) := fun s hs => by
    have := linear_scalar (a := fun s => -(D.kappa * (2 - ρ s) * (1 + ρ s))) d1 (by fun_prop) hs
    rwa [h.1, sub_zero, one_mul] at this
  have e2 : ∀ s ≥ 0, 1 + ρ s = Real.exp (∫ r in (0 : ℝ)..s, D.kappa * (2 - ρ r) * (1 - ρ r)) := fun s hs => by
    have := linear_scalar (a := fun s => D.kappa * (2 - ρ s) * (1 - ρ s)) d2 (by fun_prop) hs
    rwa [h.1, add_zero, one_mul] at this
  have p1 : ∀ s ≥ 0, 0 < 1 - ρ s := fun s hs => (e1 s hs).symm ▸ Real.exp_pos _
  have p2 : ∀ s ≥ 0, 0 < 1 + ρ s := fun s hs => (e2 s hs).symm ▸ Real.exp_pos _
  have r0 : ∀ s ≥ 0, 0 ≤ ρ s := fun s hs => by
    have h1 : Real.exp (∫ r in (0 : ℝ)..s, -(D.kappa * (2 - ρ r) * (1 + ρ r))) ≤ 1 := by
      rw [Real.exp_le_one_iff, intervalIntegral.integral_neg, neg_nonpos]
      exact intervalIntegral.integral_nonneg hs fun r hr => mul_nonneg (mul_nonneg k0.le (by linarith [p1 r hr.1])) (p2 r hr.1).le
    rw [← e1 s hs] at h1
    linarith
  refine ⟨⟨r0 u hu, by linarith [p1 u hu]⟩, ?_⟩
  rw [e1 u hu, Real.exp_le_exp]
  have ic : IntervalIntegrable (fun r => -(D.kappa * (2 - ρ r) * (1 + ρ r))) volume 0 u := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hu]
    have := cρ.mono (fun r hr => hr.1 : Icc 0 u ⊆ Ici 0)
    fun_prop
  calc _ ≤ ∫ _ in (0 : ℝ)..u, -D.kappa := by
        refine intervalIntegral.integral_mono_on hu ic (by simp) fun r hr => ?_
        have a1 := r0 r hr.1
        have a2 := p1 r hr.1
        have : 1 ≤ (2 - ρ r) * (1 + ρ r) := by nlinarith
        nlinarith
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

variable (D) in
/-- **l. 18112–18122 and 18171–18173, (ng:eq:rho)**, second part: the scalar equation; `Y_{ρ(s)}` and `Y^L` follow the field -/
theorem rho_curve : 0 < D.kappa ∧ (∃ ρ, D.IsRho ρ) ∧ ∀ ρ, D.IsRho ρ → ∀ u ≥ 0, ρ u ∈ Ico (0 : ℝ) 1 ∧
    1 - ρ u ≤ Real.exp (-D.kappa * u) ∧ ∀ w : D.Lb,
      HasDerivAt (fun u => D.Y (ρ u) w) (D.kappa * (2 - ρ u) * (D.F w - ρ u * D.Y (ρ u) w)) u ∧
      ∀ L, HasDerivAt (fun u => D.YL L (ρ u) w) (D.kappa * (2 - ρ u) * (D.F w - ρ u * D.YL L (ρ u) w)) u := by
  refine ⟨D.kappa_pos, D.exists_rho, fun ρ h u hu => ?_⟩
  obtain ⟨h1, h2⟩ := h.bounds hu
  have p : 0 < 1 - ρ u ^ 2 := by nlinarith [h1.1, h1.2]
  have q : 0 < √(1 - ρ u ^ 2) := Real.sqrt_pos.2 p
  have key : ∀ F g : ℝ, HasDerivAt (fun u => ρ u * F + √(1 - ρ u ^ 2) * g) (D.kappa * (2 - ρ u) * (F - ρ u * (ρ u * F + √(1 - ρ u ^ 2) * g))) u := fun F g => by
    have d1 := h.2 u hu
    have d2 := ((d1.fun_pow 2).const_sub 1).sqrt p.ne'
    refine ((d1.mul_const F).fun_add (d2.mul_const g)).congr_deriv ?_
    have q2 : √(1 - ρ u ^ 2) ^ 2 = 1 - ρ u ^ 2 := Real.sq_sqrt p.le
    have alg : ∀ x r κ : ℝ, 0 < x → x ^ 2 = 1 - r ^ 2 → κ * (2 - r) * (1 - r ^ 2) * F + -(((2 : ℕ) : ℝ) * r ^ (2 - 1) * (κ * (2 - r) * (1 - r ^ 2))) / (2 * x) * g = κ * (2 - r) * (F - r * (r * F + x * g)) := fun x r κ hx hr => by
      rw [← hr]
      have e : -(((2 : ℕ) : ℝ) * r ^ (2 - 1) * (κ * (2 - r) * x ^ 2)) / (2 * x) * g = -(r * κ * (2 - r) * x * g) := by
        push_cast
        field_simp
      rw [e]
      linear_combination (κ * (2 - r) * F) * hr
    exact alg _ _ _ q q2
  exact ⟨h1, h2, fun w => ⟨key _ _, fun L => key _ _⟩⟩

end SGF.SlowText.Data

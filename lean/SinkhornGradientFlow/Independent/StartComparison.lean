module

public import SinkhornGradientFlow.Independent.StartTextDefs
public import SinkhornGradientFlow.Flow.Characteristic
public import SinkhornGradientFlow.Flow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # The comparison with an approximate curve (lines 16952 to 16965, and lines 18400 to 18405) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **l. 16952–16965**, and **l. 18400–18405** with the same constant `1/0.91`: comparison of a scaled characteristic curve
with an approximate one, `Y' = Y₁`, whose residual is at most `R` -/
theorem approx_comparison {m : ℝ} (hm : 0 < m) {ε : Coeff} {p : PTwo V} (hp : IsStronglyLogConcave m p)
    {X Y Y₁ : ℝ → Lp V 2 P} {R : ℝ → ℝ} {r T : ℝ} (hX : IsScaledCurve ε p X r T) (hY₁ : IntervalIntegrable Y₁ volume r T)
    (hY : ∀ τ ∈ Icc r T, Y τ = Y r + ∫ s in r..τ, Y₁ s) (hR : IntervalIntegrable R volume r T)
    (hRY : ∀ᵐ s, s ∈ Icc r T → ‖Y₁ s - ε.1 • drift ε p (Y s)‖ ≤ R s) :
    ∀ τ ∈ Icc r T, ‖X τ - Y τ‖ ≤ Real.exp (m⁻¹ * (τ - r)) * ‖X r - Y r‖ +
      ∫ s in r..τ, Real.exp (m⁻¹ * (τ - s)) * R s := by
  intro τ hτ
  have rτ : r ≤ τ := hτ.1
  set k := m⁻¹ with hk
  -- the difference and its derivative
  set D : ℝ → Lp V 2 P := fun s => X s - Y s with hD
  have sub : Icc r τ ⊆ Icc r T := Icc_subset_Icc_right hτ.2
  have uI : uIcc r τ = Icc r τ := uIcc_of_le rτ
  have rT : r ≤ T := rτ.trans hτ.2
  have uT : uIcc r τ ⊆ uIcc r T := by rw [uI, uIcc_of_le rT]; exact sub
  have cX : ContinuousOn X (Icc r τ) := fun s hs => ((hX s (sub hs)).continuousWithinAt).mono sub
  have cX' : ContinuousOn (fun s => ε.1 • drift ε p (X s)) (Icc r τ) :=
    by
      have c : ContinuousOn (fun s => drift ε p (X s)) (Icc r τ) := (continuous_drift ε p).comp_continuousOn cX
      exact c.const_smul (ε.1 : ℝ)
  have iY : IntervalIntegrable Y₁ volume r τ := hY₁.mono_set uT
  -- the difference is a primitive
  set H : ℝ → Lp V 2 P := fun s => ε.1 • drift ε p (X s) - Y₁ s with hH
  have iX : IntervalIntegrable (fun s => ε.1 • drift ε p (X s)) volume r τ :=
    (uI ▸ cX').intervalIntegrable
  have iH : IntervalIntegrable H volume r τ := iX.sub iY
  have sub_int : ∀ {F : ℝ → Lp V 2 P}, IntervalIntegrable F volume r τ → ∀ a ∈ Icc r τ, IntervalIntegrable F volume r a :=
    fun h a ha => h.mono_set (by rw [uI, uIcc_of_le ha.1]; exact Icc_subset_Icc_right ha.2)
  have prim : ∀ a ∈ Icc r τ, D a = D r + ∫ s in r..a, H s := by
    intro a ha
    have x : ∫ s in r..a, ε.1 • drift ε p (X s) = X a - X r := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1 (cX.mono (Icc_subset_Icc_right ha.2))
        (fun s hs => ?_) (sub_int iX a ha)
      exact (hX s (sub ⟨hs.1.le, hs.2.le.trans ha.2⟩)).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le (ha.2.trans hτ.2)))
    have e : ∫ s in r..a, H s = (X a - X r) - ∫ s in r..a, Y₁ s := by
      rw [← x]
      exact intervalIntegral.integral_sub (sub_int iX a ha) (sub_int iY a ha)
    rw [e, hD]
    change X a - Y a = X r - Y r + (X a - X r - ∫ s in r..a, Y₁ s)
    rw [hY a (sub ha)]
    abel
  have acD : AbsolutelyContinuousOnInterval D r τ := by
    set G : ℝ → ℝ := fun a => ∫ s in r..a, ‖H s‖ with hG
    have acG : AbsolutelyContinuousOnInterval G r τ :=
      iH.norm.absolutelyContinuousOnInterval_intervalIntegral (c := r) left_mem_uIcc
    have le : ∀ a ∈ Icc r τ, ∀ b ∈ Icc r τ, dist (D a) (D b) ≤ dist (G a) (G b) := by
      intro a ha b hb
      have eD : D b - D a = ∫ s in a..b, H s := by
        rw [prim a ha, prim b hb, add_sub_add_left_eq_sub,
          intervalIntegral.integral_interval_sub_left (sub_int iH b hb) (sub_int iH a ha)]
      have eG : G b - G a = ∫ s in a..b, ‖H s‖ :=
        intervalIntegral.integral_interval_sub_left (sub_int iH b hb).norm (sub_int iH a ha).norm
      rw [dist_comm, dist_eq_norm, dist_comm (G a), Real.dist_eq, eD, eG]
      exact intervalIntegral.norm_integral_le_abs_integral_norm
    refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ acG
    rw [eventually_inf_principal]
    refine .of_forall fun E hE => Finset.sum_le_sum fun i hi => ?_
    exact le _ (uI ▸ (hE.1 i hi).1) _ (uI ▸ (hE.1 i hi).2)
  have iR : IntervalIntegrable R volume r τ := hR.mono_set uT
  have iE : IntervalIntegrable (fun s => Real.exp (-(k * (s - r))) * R s) volume r τ :=
    iR.continuousOn_mul (by fun_prop : Continuous fun s => Real.exp (-(k * (s - r)))).continuousOn
  -- the bound for every regularisation
  have main : ∀ δ > (0 : ℝ), ‖D τ‖ ≤ Real.exp (k * (τ - r)) * (‖D r‖ + δ)
      + ∫ s in r..τ, Real.exp (k * (τ - s)) * R s := by
    intro δ δ0
    set φ : ℝ → ℝ := fun s => √(‖D s‖ ^ 2 + δ ^ 2) with hφ
    have φ0 : ∀ s, 0 < φ s := fun s => Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (pow_two_nonneg _) (pow_pos δ0 2))
    have nφ : ∀ s, ‖D s‖ ≤ φ s := fun s =>
      (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (pow_two_nonneg _)))
    have acφ : AbsolutelyContinuousOnInterval φ r τ := by
      have L : LipschitzWith 1 fun z : Lp V 2 P => √(‖z‖ ^ 2 + δ ^ 2) := by
        refine LipschitzWith.of_dist_le_mul fun a b => ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        refine le_trans ?_ (abs_norm_sub_norm_le a b)
        set x := ‖a‖ with hx
        set y := ‖b‖ with hy
        have x0 : 0 ≤ x := norm_nonneg _
        have y0 : 0 ≤ y := norm_nonneg _
        set u := √(x ^ 2 + δ ^ 2) with hu
        set w := √(y ^ 2 + δ ^ 2) with hw
        have u2 : u ^ 2 = x ^ 2 + δ ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have w2 : w ^ 2 = y ^ 2 + δ ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have xu : x ≤ u := (Real.sqrt_sq x0).symm.le.trans
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
        have yw : y ≤ w := (Real.sqrt_sq y0).symm.le.trans
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
        have uw : 0 < u + w := add_pos_of_pos_of_nonneg (Real.sqrt_pos.2
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos δ0 2))) (Real.sqrt_nonneg _)
        have key : |u - w| * (u + w) ≤ |x - y| * (u + w) := by
          have e : (u - w) * (u + w) = (x - y) * (x + y) := by linear_combination u2 - w2
          have h := congrArg abs e
          rw [abs_mul, abs_mul, abs_of_pos uw, abs_of_nonneg (add_nonneg x0 y0)] at h
          rw [h]
          exact mul_le_mul_of_nonneg_left (add_le_add xu yw) (abs_nonneg _)
        exact le_of_mul_le_mul_right key uw
      exact L.comp_absolutelyContinuousOnInterval acD
    set W : ℝ → ℝ := fun s => Real.exp (-(k * (s - r))) with hW
    have acW : AbsolutelyContinuousOnInterval W r τ := by
      have c : ContDiff ℝ 1 W := by
        rw [hW]
        fun_prop
      obtain ⟨K, hK⟩ := c.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc r τ) isCompact_uIcc
      exact hK.absolutelyContinuousOnInterval
    have acI := iE.absolutelyContinuousOnInterval_intervalIntegral (c := r) left_mem_uIcc
    set g : ℝ → ℝ := fun s => W s * φ s - ∫ t in r..s, W t * R t with hg
    have acg : AbsolutelyContinuousOnInterval g r τ := (acW.fun_mul acφ).sub acI
    have dg : ∀ᵐ s, s ∈ Ioc r τ → deriv g s ≤ 0 := by
      have a1 := iY.ae_hasDerivAt_integral
      have a2 := iE.ae_hasDerivAt_integral
      have a3 : ∀ᵐ s : ℝ, s ≠ τ := by simp [ae_iff, measure_singleton]
      filter_upwards [a1, a2, a3, hRY] with s h1 h2 h3 h4 hs
      have sm : s ∈ Ioo r τ := ⟨hs.1, lt_of_le_of_ne hs.2 h3⟩
      have su : s ∈ uIcc r τ := by
        rw [uI]
        exact Ioo_subset_Icc_self sm
      have sT : s ∈ Icc r T := sub (Ioo_subset_Icc_self sm)
      have dX : HasDerivAt X (ε.1 • drift ε p (X s)) s :=
        (hX s sT).hasDerivAt (Icc_mem_nhds sm.1 (sm.2.trans_le hτ.2))
      have dY : HasDerivAt Y (Y₁ s) s := by
        have d := (h1 su r left_mem_uIcc).const_add (Y r)
        refine d.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds sm.1 sm.2] with t ht
        exact hY t (sub (Ioo_subset_Icc_self ht))
      have dD : HasDerivAt D (ε.1 • drift ε p (X s) - Y₁ s) s := dX.sub dY
      have dφ := ((dD.norm_sq.add_const (δ ^ 2)).sqrt
        (add_pos_of_nonneg_of_pos (pow_two_nonneg _) (pow_pos δ0 2)).ne')
      have dW : HasDerivAt W (W s * -k) s := by
        have d := ((((hasDerivAt_id s).sub_const r).const_mul k).neg).exp
        refine d.congr_deriv ?_
        simp [hW]
      have dI := h2 su r left_mem_uIcc
      have d := (dW.mul dφ).sub dI
      rw [show g = fun s => W s * φ s - ∫ t in r..s, W t * R t from rfl]
      refine le_of_eq_of_le d.deriv ?_
      have W0 : 0 < W s := Real.exp_pos _
      -- the one-sided bound and the residual
      have res : ‖Y₁ s - ε.1 • drift ε p (Y s)‖ ≤ R s := h4 sT
      have one := inner_sub_drift_sub_le ε hm hp (X s) (Y s)
      have mono : ⟪D s, ε.1 • drift ε p (X s) - ε.1 • drift ε p (Y s)⟫ ≤ k * ‖D s‖ ^ 2 := by
        rw [← smul_sub, real_inner_smul_right]
        refine (mul_le_mul_of_nonneg_left one ε.2.le).trans_eq ?_
        rw [hk, mul_inv, ← mul_assoc, ← mul_assoc, mul_comm ε.1, mul_assoc m⁻¹, mul_inv_cancel₀ ε.2.ne', mul_one]
      have err : ⟪D s, ε.1 • drift ε p (Y s) - Y₁ s⟫ ≤ ‖D s‖ * R s := by
        refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rwa [norm_sub_rev]
      have total : ⟪D s, ε.1 • drift ε p (X s) - Y₁ s⟫ ≤ k * ‖D s‖ ^ 2 + ‖D s‖ * R s := by
        have e : ε.1 • drift ε p (X s) - Y₁ s = (ε.1 • drift ε p (X s) - ε.1 • drift ε p (Y s))
            + (ε.1 • drift ε p (Y s) - Y₁ s) := by abel
        rw [e, inner_add_right]
        exact add_le_add mono err
      have R0 : 0 ≤ R s := (norm_nonneg _).trans res
      have k0 : 0 ≤ k := inv_nonneg.2 hm.le
      have key : 2 * ⟪D s, ε.1 • drift ε p (X s) - Y₁ s⟫ / (2 * √(‖D s‖ ^ 2 + δ ^ 2)) ≤ k * φ s + R s := by
        change 2 * _ / (2 * φ s) ≤ _
        rw [mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ (φ0 s)]
        refine total.trans ?_
        have n := nφ s
        have n2 := pow_le_pow_left₀ (norm_nonneg _) n 2
        have h1' := mul_le_mul_of_nonneg_left n2 k0
        have h2' := mul_le_mul_of_nonneg_right n R0
        nlinarith only [h1', h2']
      have fin := mul_le_mul_of_nonneg_left key W0.le
      change W s * -k * φ s + W s * (2 * ⟪D s, ε.1 • drift ε p (X s) - Y₁ s⟫ / (2 * √(‖D s‖ ^ 2 + δ ^ 2)))
        - W s * R s ≤ 0
      nlinarith only [fin]
    have mono : g τ ≤ g r := by
      have e := acg.integral_deriv_eq_sub
      have le : ∫ s in r..τ, deriv g s ≤ 0 := by
        rw [intervalIntegral.integral_of_le rτ]
        exact setIntegral_nonpos_of_ae_restrict ((ae_restrict_iff' measurableSet_Ioc).2 dg)
      linarith
    have gr : g r = φ r := by
      simp [hg, hW]
    rw [gr] at mono
    change W τ * φ τ - (∫ t in r..τ, W t * R t) ≤ φ r at mono
    have W0 : 0 < W τ := Real.exp_pos _
    have inv : Real.exp (k * (τ - r)) * W τ = 1 := by
      rw [hW]
      change Real.exp (k * (τ - r)) * Real.exp (-(k * (τ - r))) = 1
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1' := mul_le_mul_of_nonneg_left mono (Real.exp_pos (k * (τ - r))).le
    rw [mul_sub, ← mul_assoc, inv, one_mul, ← intervalIntegral.integral_const_mul] at h1'
    have e : ∫ s in r..τ, Real.exp (k * (τ - r)) * (W s * R s) = ∫ s in r..τ, Real.exp (k * (τ - s)) * R s := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      change Real.exp (k * (τ - r)) * (Real.exp (-(k * (s - r))) * R s) = Real.exp (k * (τ - s)) * R s
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [e] at h1'
    have pr : φ r ≤ ‖D r‖ + δ := by
      refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (add_nonneg (norm_nonneg _) δ0.le)).le
      nlinarith only [mul_nonneg (norm_nonneg (D r)) δ0.le]
    have h2' := mul_le_mul_of_nonneg_left pr (Real.exp_pos (k * (τ - r))).le
    linarith [nφ τ]
  refine le_of_forall_pos_le_add fun η η0 => ?_
  have E0 := Real.exp_pos (k * (τ - r))
  refine (main (η / Real.exp (k * (τ - r))) (div_pos η0 E0)).trans_eq ?_
  rw [mul_add, mul_div_cancel₀ _ E0.ne']
  change _ = Real.exp (k * (τ - r)) * ‖D r‖ + _ + η
  ring

end SGF.StartText

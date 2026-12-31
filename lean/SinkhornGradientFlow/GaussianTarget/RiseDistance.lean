module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Flow.Characteristic
import SinkhornGradientFlow.Flow.Realize
import SinkhornGradientFlow.Foundation.WassersteinDistance

/-! # The initial derivative of the distance along a flow on the line

Remark 4.2 (`rise`) of the manuscript (line 4218), first display. The initial law is the image of the target under
an increasing map `S` whose inverse `T` is Lipschitz. The derivative is found by comparison of `W_2^2` with the
labelled distance to the fixed variable `T(X_0)`, by means of the primitive of `T`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Asymptotics
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF

section primitive
variable {T : ℝ → ℝ} {K : ℝ≥0}

/-- the primitive of an increasing continuous function lies above its tangents -/
theorem tangent_le_primitive (hT : Monotone T) (hc : Continuous T) (x x' : ℝ) :
    (∫ s in (0 : ℝ)..x, T s) + T x * (x' - x) ≤ ∫ s in (0 : ℝ)..x', T s := by
  have hi (a b : ℝ) : IntervalIntegrable T volume a b := hc.intervalIntegrable a b
  have h1 : (∫ s in (0 : ℝ)..x', T s) - ∫ s in (0 : ℝ)..x, T s = ∫ s in x..x', T s :=
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have h2 : T x * (x' - x) ≤ ∫ s in x..x', T s := by
    rcases le_total x x' with h | h
    · have := intervalIntegral.integral_mono_on (f := fun _ => T x) h intervalIntegrable_const (hi _ _)
        fun s hs => hT hs.1
      simpa [mul_comm] using this
    · have := intervalIntegral.integral_mono_on (g := fun _ => T x) h (hi _ _) intervalIntegrable_const
        fun s hs => hT hs.2
      rw [intervalIntegral.integral_symm]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
  linarith

theorem primitive_le_tangent (hT : Monotone T) (hK : LipschitzWith K T) (x x' : ℝ) :
    ∫ s in (0 : ℝ)..x', T s ≤ (∫ s in (0 : ℝ)..x, T s) + T x * (x' - x) + K * (x' - x) ^ 2 := by
  have h1 := tangent_le_primitive hT hK.continuous x' x
  have h2 : (T x' - T x) * (x' - x) ≤ K * (x' - x) ^ 2 := by
    refine (le_abs_self _).trans ?_
    have h3 := hK.dist_le_mul x' x
    rw [Real.dist_eq, Real.dist_eq] at h3
    rw [abs_mul, ← sq_abs (x' - x), sq, ← mul_assoc]
    gcongr
  linarith

end primitive

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S T : ℝ → ℝ} {K : ℝ≥0} {γ : PTwo ℝ}

theorem memLp_two_of_abs_le {μ : Measure ℝ} [IsFiniteMeasure μ] {T : ℝ → ℝ} (hK : LipschitzWith K T)
    (hμ : MemLp (fun x : ℝ => x) 2 μ) : MemLp T 2 μ := by
  have h1 : MemLp (fun x : ℝ => ‖T 0‖ + K * ‖x‖) 2 μ := (memLp_const _).add (hμ.norm.const_mul _)
  refine h1.mono hK.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h2 := hK.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  linarith [abs_sub_abs_le_abs_sub (T x) (T 0)]

/-- the primitive of a Lipschitz function is integrable under a law of finite second moment -/
theorem integrable_primitive {μ : Measure ℝ} [IsFiniteMeasure μ] (hT : Monotone T) (hK : LipschitzWith K T)
    (hμ : MemLp (fun x : ℝ => x) 2 μ) : Integrable (fun x => ∫ s in (0 : ℝ)..x, T s) μ := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) μ := hμ.integrable_sq
  have h1 : Integrable (fun x : ℝ => ‖T 0 * x‖ + K * x ^ 2) μ :=
    (((hμ.integrable (by norm_num)).const_mul _).norm).add (hsq.const_mul _)
  refine h1.mono' (intervalIntegral.continuous_primitive (fun a b => hK.continuous.intervalIntegrable a b)
    0).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h2 := tangent_le_primitive hT hK.continuous 0 x
  have h3 := primitive_le_tangent hT hK 0 x
  simp only [intervalIntegral.integral_same, sub_zero, zero_add] at h2 h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have h4 : 0 ≤ (K : ℝ) * x ^ 2 := by positivity
  exact ⟨by linarith [neg_abs_le (T 0 * x)], by linarith [le_abs_self (T 0 * x)]⟩

theorem norm_sub_sq_eq_integral (A B : Lp ℝ 2 P) : ‖A - B‖ ^ 2 = ∫ w, (A w - B w) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub A B] with w hw
  rw [hw, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]

/-- the labelled distance to `T(X_0)` is optimal up to a quadratic error -/
theorem norm_sub_sq_le_dist_sq (hS : Measurable S) (hT : Monotone T) (hK : LipschitzWith K T)
    (hTS : ∀ y, T (S y) = y) {X X₀ Y : Lp ℝ 2 P} (hY : lawOf Y = γ) (hX₀ : X₀ =ᵐ[P] fun w => S (Y w)) :
    ‖X - Y‖ ^ 2 - 2 * K * ‖X - X₀‖ ^ 2 ≤ dist (lawOf X) γ ^ 2 := by
  set ψ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, T s with hψ
  have hψc : Continuous ψ := intervalIntegral.continuous_primitive (fun a b => hK.continuous.intervalIntegrable a b) 0
  obtain ⟨π, hπ, h⟩ := (dist_sq_isLeast (lawOf X) γ).1
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have mX := measurePreserving_lawOf X
  have mY : MeasurePreserving Y P γ.meas := hY ▸ measurePreserving_lawOf Y
  have p1 : MeasurePreserving Prod.fst π (lawOf X).meas := hπ.measurePreserving_fst
  have p2 : MeasurePreserving Prod.snd π γ.meas := hπ.measurePreserving_snd
  have hint : Integrable (fun z : ℝ × ℝ => (z.1 - z.2) ^ 2) π :=
    (((lawOf X).memLp_id.comp_measurePreserving p1).sub (γ.memLp_id.comp_measurePreserving p2)).integrable_sq
  have hd : dist (lawOf X) γ ^ 2 = ∫ z, (z.1 - z.2) ^ 2 ∂π := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _) (by fun_prop)]
    rw [← ENNReal.toReal_ofReal (sq_nonneg (dist (lawOf X) γ)), h]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  -- the two one-variable functions
  set u : ℝ → ℝ := fun x => x ^ 2 - 2 * ψ x with hu
  set v : ℝ → ℝ := fun y => y ^ 2 + 2 * ψ (S y) - 2 * (y * S y) with hv
  have hum : Measurable u := by fun_prop
  have hvm : Measurable v := by have := hψc.measurable.comp hS; fun_prop
  have iu : Integrable u (lawOf X).meas :=
    ((lawOf X).memLp_id.integrable_sq).sub ((integrable_primitive hT hK (lawOf X).memLp_id).const_mul 2)
  have hYL : MemLp Y 2 P := Lp.memLp Y
  have hXL : MemLp X 2 P := Lp.memLp X
  have hX0L : MemLp X₀ 2 P := Lp.memLp X₀
  have ivP : Integrable (fun w => v (Y w)) P := by
    have h1 : Integrable (fun w => ψ (X₀ w)) P :=
      (measurePreserving_lawOf X₀).integrable_comp hψc.aestronglyMeasurable |>.2
        (integrable_primitive hT hK (lawOf X₀).memLp_id)
    refine ((hYL.integrable_sq.add (h1.const_mul 2)).sub ((hYL.integrable_mul hX0L).const_mul 2)).congr ?_
    filter_upwards [hX₀] with w hw
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hv, hw]
  have iv : Integrable v γ.meas := (mY.integrable_comp hvm.aestronglyMeasurable).1 ivP
  have iuP : Integrable (fun w => u (X w)) P := (mX.integrable_comp hum.aestronglyMeasurable).2 iu
  have h1 : ∫ z, (u z.1 + v z.2) ∂π ≤ ∫ z, (z.1 - z.2) ^ 2 ∂π := by
    refine integral_mono (((p1.integrable_comp hum.aestronglyMeasurable).2 iu).add
      ((p2.integrable_comp hvm.aestronglyMeasurable).2 iv)) hint fun z => ?_
    have := tangent_le_primitive hT hK.continuous (S z.2) z.1
    rw [hTS] at this
    simp only [hu, hv, hψ]
    nlinarith
  have h2 : ∫ z, (u z.1 + v z.2) ∂π = ∫ w, (u (X w) + v (Y w)) ∂P := by
    have a1 : ∫ z, u z.1 ∂π = ∫ w, u (X w) ∂P := by
      rw [← integral_map (φ := Prod.fst) (by fun_prop) hum.aestronglyMeasurable, p1.map_eq, ← mX.map_eq,
        integral_map mX.measurable.aemeasurable hum.aestronglyMeasurable]
    have a2 : ∫ z, v z.2 ∂π = ∫ w, v (Y w) ∂P := by
      rw [← integral_map (φ := Prod.snd) (by fun_prop) hvm.aestronglyMeasurable, p2.map_eq, ← mY.map_eq,
        integral_map mY.measurable.aemeasurable hvm.aestronglyMeasurable]
    have a3 : Integrable (fun z : ℝ × ℝ => u z.1) π := (p1.integrable_comp hum.aestronglyMeasurable).2 iu
    have a4 : Integrable (fun z : ℝ × ℝ => v z.2) π := (p2.integrable_comp hvm.aestronglyMeasurable).2 iv
    rw [integral_add a3 a4, integral_add iuP ivP, a1, a2]
  have hn (A B : Lp ℝ 2 P) := norm_sub_sq_eq_integral A B
  have b1 : Integrable (fun w => (X w - Y w) ^ 2) P := (hXL.sub hYL).integrable_sq
  have b2 : Integrable (fun w => 2 * (K : ℝ) * (X w - X₀ w) ^ 2) P := (hXL.sub hX0L).integrable_sq.const_mul _
  rw [hd, hn, hn, ← integral_const_mul, ← integral_sub b1 b2]
  refine le_trans ?_ (h2 ▸ h1)
  refine integral_mono_ae (b1.sub b2) (iuP.add ivP) ?_
  filter_upwards [hX₀] with w hw
  have h3 := primitive_le_tangent hT hK (S (Y w)) (X w)
  rw [hTS] at h3
  simp only [Pi.sub_apply, hu, hv, hψ, hw]
  nlinarith

/-- **the first display of Remark 4.2**, in label form -/
theorem hasDerivWithinAt_dist_sq {ε : Coeff} {X : ℝ → Lp ℝ 2 P} (h : IsCharacteristicCurve (fun _ => ε) γ X)
    (hS : Measurable S) (hT : Monotone T) (hK : LipschitzWith K T) (hTS : ∀ y, T (S y) = y)
    {Y : Lp ℝ 2 P} (hY : lawOf Y = γ) (hX₀ : X 0 =ᵐ[P] fun w => S (Y w)) :
    HasDerivWithinAt (fun t => dist (lawOf (X t)) γ ^ 2 / 2) ⟪X 0 - Y, drift ε γ (X 0)⟫ (Ici 0) 0 := by
  have hX := h.hasDerivWithinAt continuous_const le_rfl
  have h1 : HasDerivWithinAt (fun t => ‖X t - Y‖ ^ 2 / 2) ⟪X 0 - Y, drift ε γ (X 0)⟫ (Ici 0) 0 := by
    have := (hX.sub_const Y).norm_sq.div_const 2
    convert this using 1
    ring
  have h2 : HasDerivWithinAt (fun t => dist (lawOf (X t)) γ ^ 2 / 2 - ‖X t - Y‖ ^ 2 / 2) 0 (Ici 0) 0 := by
    have hb (t : ℝ) : |dist (lawOf (X t)) γ ^ 2 / 2 - ‖X t - Y‖ ^ 2 / 2| ≤ K * ‖X t - X 0‖ ^ 2 := by
      have h3 := norm_sub_sq_le_dist_sq (X := X t) hS hT hK hTS hY hX₀
      have h4 := dist_lawOf_le (X t) Y
      rw [hY] at h4
      have h5 : dist (lawOf (X t)) γ ^ 2 ≤ ‖X t - Y‖ ^ 2 := by gcongr
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg K.2 (sq_nonneg ‖X t - X 0‖)]
    have h0 : dist (lawOf (X 0)) γ ^ 2 / 2 - ‖X 0 - Y‖ ^ 2 / 2 = 0 := by
      have := hb 0
      rw [sub_self, norm_zero] at this
      exact abs_nonpos_iff.1 (this.trans (by norm_num))
    rw [hasDerivWithinAt_iff_isLittleO]
    simp only [h0, sub_zero, smul_zero]
    have h6 : (fun t => X t - X 0) =O[𝓝[Ici 0] 0] fun t : ℝ => t := by
      simpa using hX.hasFDerivWithinAt.isBigO_sub
    have h7 : (fun t => dist (lawOf (X t)) γ ^ 2 / 2 - ‖X t - Y‖ ^ 2 / 2) =O[𝓝[Ici 0] 0]
        fun t : ℝ => t ^ 2 := by
      refine IsBigO.trans (IsBigO.of_bound K (Eventually.of_forall fun t => ?_)) (h6.norm_left.pow 2)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X t - X 0‖)]
      exact hb t
    exact h7.trans_isLittleO ((isLittleO_pow_id one_lt_two).mono nhdsWithin_le_nhds)
  refine ((h1.add h2).congr_deriv (add_zero _)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) ?_
  all_goals simp only [Pi.add_apply]; ring

end SGF

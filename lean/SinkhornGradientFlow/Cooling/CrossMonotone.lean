module
public import SinkhornGradientFlow.Nested.LabelPlans

/-! # The monotonicity of the cross conditional means with fourth moments (l. 10536–10550) -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.CoolStart
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `(a - b) log (a/b) ≥ 2 (a - b)² / (a + b)` in exponential variables -/
theorem two_mul_sq_exp_sub_le (x y : ℝ) :
    2 * (Real.exp x - Real.exp y) ^ 2 ≤ (Real.exp x - Real.exp y) * (x - y) * (Real.exp x + Real.exp y) := by
  wlog hxy : y ≤ x generalizing x y
  · have := this y x (le_of_not_ge hxy)
    linarith [this]
  have hy := Real.exp_pos y
  set r := Real.exp (x - y) - 1 with hr
  have hr0 : 0 ≤ r := by linarith [Real.add_one_le_exp (x - y)]
  have hx : Real.exp x = Real.exp y * (1 + r) := by rw [hr, add_sub_cancel, ← Real.exp_add]; congr 1; ring
  have h := Real.le_log_one_add_of_nonneg hr0
  have h2 : Real.log (1 + r) = x - y := by rw [hr, add_sub_cancel, Real.log_exp]
  rw [h2, div_le_iff₀ (by linarith)] at h
  rw [hx]
  have h3 : 0 ≤ Real.exp y ^ 2 * r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h h3]

/-- the pointwise form of the weighted Cauchy–Schwarz inequality -/
theorem mul_abs_exp_sub_le (x y : ℝ) {k μ : ℝ} (hμ : 0 < μ) :
    k * |Real.exp x - Real.exp y| ≤
      μ * (k ^ 2 * (Real.exp x + Real.exp y)) / 2 + (Real.exp x - Real.exp y) * (x - y) / (4 * μ) := by
  have h := two_mul_sq_exp_sub_le x y
  have hs : 0 < Real.exp x + Real.exp y := by positivity
  set d := Real.exp x - Real.exp y
  set s := Real.exp x + Real.exp y
  set m := d * (x - y)
  have h1 : 2 * d ^ 2 / s ≤ m := (div_le_iff₀ hs).2 h
  have h2 : k * |d| ≤ μ * (k ^ 2 * s) / 2 + d ^ 2 / s / (2 * μ) := by
    have e : μ * (k ^ 2 * s) / 2 + d ^ 2 / s / (2 * μ) - k * |d| = (μ * k * s - |d|) ^ 2 / (2 * μ * s) := by
      rw [← sq_abs d]; field_simp; ring
    have : 0 ≤ (μ * k * s - |d|) ^ 2 / (2 * μ * s) := by positivity
    linarith
  have h3 : d ^ 2 / s / (2 * μ) ≤ m / (4 * μ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * (d ^ 2 / s) ≤ m := by rw [← mul_div_assoc]; exact h1
    nlinarith
  linarith

/-- optimising a family of bounds -/
theorem sq_le_of_forall_mul_add_div {D A B : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ μ : ℝ, 0 < μ → D ≤ μ * A + B / μ) :
    D ^ 2 ≤ 4 * A * B := by
  have h1 : ∀ x : ℝ, 0 ≤ A * (x * x) + (-D) * x + B := fun x => by
    rcases le_or_gt x 0 with hx | hx
    · nlinarith [mul_nonneg hA (mul_self_nonneg x), mul_nonneg hD (neg_nonneg.2 hx)]
    · have h2 := mul_le_mul_of_nonneg_right (h x hx) hx.le
      have h3 : (x * A + B / x) * x = A * (x * x) + B := by field_simp
      rw [h3] at h2
      linarith
  have := discrim_le_zero h1
  rw [discrim] at this
  linarith

/-- all moments of a measure with a Gaussian moment -/
theorem _root_.SGF.HasGaussianMoment.memLp_id {p : PTwo V} (hp : HasGaussianMoment p.meas) (n : ℕ) : MemLp (fun y : V => y) (2 * n : ℕ) p.meas := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, Nat.cast_zero]
    exact memLp_zero_iff.2 ⟨by fun_prop, measure_lt_top _ _⟩
  obtain ⟨b, hb, h⟩ := hp
  refine (integrable_norm_rpow_iff (by fun_prop) (by simp; omega) (ENNReal.natCast_ne_top _)).1 ?_
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  refine (h.const_mul ((n.factorial : ℝ) / b ^ n)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := Real.pow_div_factorial_le_exp (b * ‖y‖ ^ 2) (by positivity) n
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h1
  calc ‖y‖ ^ (2 * n) * b ^ n = (b * ‖y‖ ^ 2) ^ n := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ _ := by linarith

/-- **l. 10536–10550**: the monotonicity of the cross conditional means with the bound by fourth moments. The two plans on labels have the position `y` as second label -/
theorem cross_monotone_bound (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (X Z : Lp V 2 P) (hH : MemLp (X - Z : Lp V 2 P) 4 P) {f g f' g' : V → ℝ}
    (h : IsDualPair ε (lawOf X) p f g) (h' : IsDualPair ε (lawOf Z) p f' g') :
    let D : ℝ := ⟪X - Z, condMeanLp ε p X - condMeanLp ε p Z⟫
    let PX : Measure (Ω × V) := expPlan P p.meas (labelExp ε f g X id)
    let PZ : Measure (Ω × V) := expPlan P p.meas (labelExp ε f' g' Z id)
    let F : Ω × V → ℝ := fun z => ‖(X - Z : Lp V 2 P) z.1‖ ^ 2 * ‖z.2‖ ^ 2
    D = ε.1 * ((InformationTheory.klDiv PX PZ).toReal + (InformationTheory.klDiv PZ PX).toReal) ∧ 0 ≤ D ∧ Integrable F PX ∧ Integrable F PZ ∧
      D ^ 2 ≤ D / (2 * ε.1) * (∫ z, F z ∂PX + ∫ z, F z ∂PZ) := by
  intro D PX PZ F
  have hε := ε.2
  have hX := measurePreserving_lawOf X
  have hZ := measurePreserving_lawOf Z
  have hid := MeasurePreserving.id p.meas
  set s := labelExp ε f g X (id : V → V) with hs
  set s' := labelExp ε f' g' Z (id : V → V) with hs'
  have ms : Measurable s := h.measurable_label hX.measurable measurable_id
  have ms' : Measurable s' := h'.measurable_label hZ.measurable measurable_id
  have c : IsCoupling PX P p.meas := h.isCoupling_label hX hid
  have c' : IsCoupling PZ P p.meas := h'.isCoupling_label hZ hid
  have : IsProbabilityMeasure PX := c.isProbabilityMeasure
  have : IsProbabilityMeasure PZ := c'.isProbabilityMeasure
  set H : Lp V 2 P := X - Z with hHd
  obtain ⟨i1, e1⟩ := inner_condMeanLp_eq X H h
  obtain ⟨i2, e2⟩ := inner_condMeanLp_eq Z H h'
  have hDe : D = ∫ z, ⟪H z.1, z.2⟫ ∂PX - ∫ z, ⟪H z.1, z.2⟫ ∂PZ := by
    change ⟪H, condMeanLp ε p X - condMeanLp ε p Z⟫ = _
    rw [inner_sub_right, ← e1, ← e2]
  -- the entropies
  obtain ⟨t1, t2, e3⟩ := label_transfer_klDiv h h' hX hid hZ hid
  have hae : ∀ᵐ w ∂P, H w = X w - Z w := Lp.coeFn_sub X Z
  have hin (π : Measure (Ω × V)) (hc : IsCoupling π P p.meas) :
      ∫ z, (⟪Z z.1, id z.2⟫ - ⟪X z.1, id z.2⟫) ∂π = - ∫ z, ⟪H z.1, z.2⟫ ∂π := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hc.measurePreserving_fst.quasiMeasurePreserving.ae hae] with z hz
    rw [hz, inner_sub_left, id]; ring
  have hD1 : D = ε.1 * ((InformationTheory.klDiv PX PZ).toReal + (InformationTheory.klDiv PZ PX).toReal) := by
    have := (hin PZ c').symm
    have h2 := (hin PX c).symm
    rw [hDe]
    linarith
  have hD0 : 0 ≤ D := by rw [hD1]; positivity
  -- fourth moments
  have hF (π : Measure (Ω × V)) (hc : IsCoupling π P p.meas) : Integrable F π := by
    have h1 : Integrable (fun w => ‖H w‖ ^ 4) P := by simpa using hH.integrable_norm_pow (p := 4) (by norm_num)
    have h2 : Integrable (fun y : V => ‖y‖ ^ 4) p.meas := by
      have := hp.memLp_id 2
      simpa using this.integrable_norm_pow (by norm_num)
    refine ((hc.integrable_comp_fst h1).add (hc.integrable_comp_snd h2)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((((Lp.stronglyMeasurable H).measurable.comp measurable_fst).norm.pow_const 2).mul
        ((measurable_snd.norm).pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖H z.1‖ ^ 2 - ‖z.2‖ ^ 2), sq_nonneg (‖H z.1‖ ^ 2 + ‖z.2‖ ^ 2)]
  refine ⟨hD1, hD0, hF PX c, hF PZ c', ?_⟩
  -- the bound for every weight
  obtain ⟨j, j', e4⟩ := h.label_transfer h' hX hid hZ hid (k := fun z => ⟪X z.1, id z.2⟫ / ε.1 - ⟪Z z.1, id z.2⟫ / ε.1) (fun _ => rfl)
    (((integral_inner_expPlan ms c (Lp.memLp X) measurable_id p.memLp_id).1.div_const _).sub
      ((integral_inner_expPlan ms c (Lp.memLp Z) measurable_id p.memLp_id).1.div_const _))
    (((integral_inner_expPlan ms' c' (Lp.memLp X) measurable_id p.memLp_id).1.div_const _).sub
      ((integral_inner_expPlan ms' c' (Lp.memLp Z) measurable_id p.memLp_id).1.div_const _))
  have e5 : ∫ z, (s z - s' z) ∂PX - ∫ z, (s z - s' z) ∂PZ = D / ε.1 := by
    refine e4.trans ?_
    have r (m : Measure (Ω × V)) : ∫ z, (⟪X z.1, id z.2⟫ / ε.1 - ⟪Z z.1, id z.2⟫ / ε.1) ∂m =
        -(∫ z, (⟪Z z.1, id z.2⟫ - ⟪X z.1, id z.2⟫) ∂m) / ε.1 := by
      rw [← integral_neg, ← integral_div]; congr 1; funext z; ring
    rw [r, r, hin PX c, hin PZ c', hDe]; ring
  set I := ∫ z, F z ∂PX + ∫ z, F z ∂PZ with hI
  have hF0 (z : Ω × V) : 0 ≤ F z := by positivity
  have hI0 : 0 ≤ I := add_nonneg (integral_nonneg hF0) (integral_nonneg hF0)
  have key : ∀ μ : ℝ, 0 < μ → D ≤ μ * (I / 2) + D / (4 * ε.1) / μ := by
    intro μ hμ
    have k1 := (integrable_expPlan_iff ms).1 i1
    have k2 := (integrable_expPlan_iff ms').1 i2
    have l1 := (integrable_expPlan_iff ms).1 (hF PX c)
    have l2 := (integrable_expPlan_iff ms').1 (hF PZ c')
    have m1 := (integrable_expPlan_iff ms).1 j
    have m2 := (integrable_expPlan_iff ms').1 j'
    have hi : Integrable (fun z => (μ / 2) * (Real.exp (s z) * F z + Real.exp (s' z) * F z) +
        (1 / (4 * μ)) * (Real.exp (s z) * (s z - s' z) - Real.exp (s' z) * (s z - s' z))) (P.prod p.meas) :=
      ((l1.add l2).const_mul _).add ((m1.sub m2).const_mul _)
    have n1 : ∫ z, (Real.exp (s z) * F z + Real.exp (s' z) * F z) ∂(P.prod p.meas) = I := by
      rw [integral_add l1 l2, ← integral_expPlan ms, ← integral_expPlan ms']
    have n2 : ∫ z, (Real.exp (s z) * (s z - s' z) - Real.exp (s' z) * (s z - s' z)) ∂(P.prod p.meas) = D / ε.1 := by
      rw [integral_sub m1 m2, ← integral_expPlan ms, ← integral_expPlan ms', e5]
    calc D = ∫ z, (Real.exp (s z) * ⟪H z.1, z.2⟫ - Real.exp (s' z) * ⟪H z.1, z.2⟫) ∂(P.prod p.meas) := by
          rw [hDe, integral_sub k1 k2, integral_expPlan ms, integral_expPlan ms']
      _ ≤ ∫ z, ((μ / 2) * (Real.exp (s z) * F z + Real.exp (s' z) * F z) +
        (1 / (4 * μ)) * (Real.exp (s z) * (s z - s' z) - Real.exp (s' z) * (s z - s' z))) ∂(P.prod p.meas) := by
          refine integral_mono (k1.sub k2) hi fun z => ?_
          have h1 := mul_abs_exp_sub_le (s z) (s' z) (k := ‖H z.1‖ * ‖z.2‖) hμ
          have h2 : Real.exp (s z) * ⟪H z.1, z.2⟫ - Real.exp (s' z) * ⟪H z.1, z.2⟫ ≤ ‖H z.1‖ * ‖z.2‖ * |Real.exp (s z) - Real.exp (s' z)| := by
            rw [← sub_mul, mul_comm (‖H z.1‖ * ‖z.2‖)]
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            gcongr
            exact abs_real_inner_le_norm _ _
          refine h2.trans (h1.trans_eq ?_)
          simp only [F]; ring
      _ = μ * (I / 2) + D / (4 * ε.1) / μ := by
          refine (integral_add ((l1.add l2).const_mul (μ / 2)) ((m1.sub m2).const_mul (1 / (4 * μ)))).trans ?_
          rw [integral_const_mul, integral_const_mul]
          refine (congr_arg₂ (fun a b => μ / 2 * a + 1 / (4 * μ) * b) n1 n2).trans ?_
          field_simp
  have := sq_le_of_forall_mul_add_div hD0 (by positivity : 0 ≤ I / 2) (by positivity : 0 ≤ D / (4 * ε.1)) key
  refine this.trans_eq ?_
  field_simp

end SGF.CoolStart

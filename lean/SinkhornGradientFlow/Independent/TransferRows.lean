module

public import SinkhornGradientFlow.Independent.TransferCompare
public import SinkhornGradientFlow.Independent.Dilation
public import SinkhornGradientFlow.Plans.SelfPlan
public import SinkhornGradientFlow.Flow.Realize
public import SinkhornGradientFlow.DefsB.Rest4

/-! # Lemma `ng:lem:transfer-rows` (lines 15378 to 15510) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

open SGF.Transfer SGF.Dil

/-- the second moment of a square-integrable variable -/
lemma Transfer.integral_sq_Lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (F : Lp V 2 μ) :
    ∫ w, ‖F w‖ ^ 2 ∂μ = ‖F‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq F, L2.inner_def]
  exact integral_congr_ae (.of_forall fun w => (real_inner_self_eq_norm_sq _).symm)

/-- the dilation of a square-integrable variable preserves the laws -/
lemma Transfer.scaled_label {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : ℝ} {F : Ω → V} (mF : Measurable F)
    {r r' : PTwo V} (hF : MeasurePreserving F μ r.meas) (h : r'.meas = r.meas.map fun x => l • x) :
    MeasurePreserving (fun w => l • F w) μ r'.meas := by
  refine ⟨mF.const_smul l, ?_⟩
  rw [h, ← hF.map_eq, Measure.map_map (measurable_smul_l l) mF]
  rfl

/-- the plan of the self problem on the labels has the exponential moment (eq:subgauss) -/
lemma Transfer.self_expMoment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {q : PTwo V}
    {f g : V → ℝ} (h : IsDualPair one q q f g) {X : Ω → V} (mX : Measurable X) (pX : MeasurePreserving X P q.meas)
    {c : ℝ} (c0 : 0 < c) (c4 : c ≤ 1 / 4) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖X z.2 - (1 : ℝ) • X z.1‖ ^ 2)) ∂(expPlan P P (labelExp one f g X X))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2)) := by
  have : IsProbabilityMeasure q.meas := (q : ProbabilityMeasure V).2
  have hf := h.measurable_left
  have hg := h.measurable_right
  set F : V × V → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (c * ‖z.1 - z.2‖ ^ 2)) with hF
  have mF : Measurable F := by
    rw [hF]
    fun_prop
  set D : V × V → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f z.1 - g z.2) / one.1)) with hD
  have mD : Measurable D := h.measurable_density.ennreal_ofReal
  have me : Measurable (labelExp one f g X X) := h.measurable_label mX mX
  have e1 : ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖X z.2 - (1 : ℝ) • X z.1‖ ^ 2))
      ∂(expPlan P P (labelExp one f g X X)) = ∫⁻ z, (D * F) z ∂(q.meas.prod q.meas) := by
    have pp : MeasurePreserving (Prod.map X X) (P.prod P) (q.meas.prod q.meas) := pX.prod pX
    rw [← pp.lintegral_comp (mD.mul mF)]
    unfold expPlan
    have m2 : Measurable fun z : Ω × Ω => ENNReal.ofReal (Real.exp (c * ‖X z.2 - (1 : ℝ) • X z.1‖ ^ 2)) :=
      ((((mX.comp measurable_snd).sub ((mX.comp measurable_fst).const_smul (1 : ℝ))).norm.pow_const 2).const_mul
        c).exp.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ me.exp.ennreal_ofReal m2]
    refine lintegral_congr fun z => ?_
    change ENNReal.ofReal (Real.exp (labelExp one f g X X z))
        * ENNReal.ofReal (Real.exp (c * ‖X z.2 - (1 : ℝ) • X z.1‖ ^ 2))
      = ENNReal.ofReal (Real.exp ((⟪X z.1, X z.2⟫ - f (X z.1) - g (X z.2)) / one.1))
        * ENNReal.ofReal (Real.exp (c * ‖X z.1 - X z.2‖ ^ 2))
    rw [one_smul, norm_sub_rev]
    rfl
  have e2 : ∫⁻ z, (D * F) z ∂(q.meas.prod q.meas) = ∫⁻ z, F z ∂optimalPlan one q q := by
    rw [h.optimalPlan_eq, lintegral_withDensity_eq_lintegral_mul _ mD mF]
  have c2 : c < 1 / (2 * one.1) := by
    change c < 1 / (2 * 1)
    linarith
  rw [e1, e2]
  refine (lintegral_exp_sq_sub_le one q c0 c2).trans (ENNReal.ofReal_le_ofReal ?_)
  change (1 - 2 * c * 1) ^ (-(Module.finrank ℝ V : ℝ) / 2) ≤ _
  have d0 : (0 : ℝ) ≤ (Module.finrank ℝ V : ℝ) / 2 := by positivity
  rw [neg_div, Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
  refine Real.rpow_le_rpow (inv_nonneg.2 (by linarith)) ?_ d0
  rw [inv_le_comm₀ (by linarith) two_pos]
  linarith

/-- **the rows at coefficient one**: two sources with targets of bounded Gaussian moment -/
lemma Transfer.unit_rows (B c M : ℝ) (B0 : 0 < B) (c0 : 0 < c) (c4 : c ≤ 1 / 4) (M0 : 0 ≤ M)
    (Md : (2 : ℝ) ^ ((Module.finrank ℝ V : ℝ) / 2) ≤ M) :
    ∃ K, 0 ≤ K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Ω' : Type)
      [MeasurableSpace Ω'] (γ : Measure Ω') [IsProbabilityMeasure γ] (qX qA p'' ps'' : PTwo V),
      HasGaussianMoment p''.meas → HasGaussianMoment ps''.meas →
      ∀ (W₁ W₂ : Ω → V), Measurable W₁ → Measurable W₂ → MeasurePreserving W₁ P qX.meas →
      MeasurePreserving W₂ P qA.meas → ∀ (Z₁ Z₂ : Ω' → V), Measurable Z₁ → Measurable Z₂ →
      MeasurePreserving Z₁ γ p''.meas → MeasurePreserving Z₂ γ ps''.meas →
      ∫ w, ‖W₁ w‖ ^ 2 ∂P ≤ B ^ 2 → ∫ w, ‖W₂ w‖ ^ 2 ∂P ≤ B ^ 2 →
      ∫ z, ‖Z₁ z‖ ^ 2 ∂γ ≤ B ^ 2 → ∫ z, ‖Z₂ z‖ ^ 2 ∂γ ≤ B ^ 2 →
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖Z₁ z‖ ^ 2)) ∂γ ≤ ENNReal.ofReal M →
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖Z₂ z‖ ^ 2)) ∂γ ≤ ENNReal.ofReal M →
      ∀ s > (0 : ℝ), ∫ w, ‖W₁ w - W₂ w‖ ^ 2 ∂P ≤ s ^ 2 → ∫ z, ‖Z₁ z - Z₂ z‖ ^ 2 ∂γ ≤ s ^ 2 →
      ∀ x : V, ‖x‖ ≤ 2 →
        ‖velocity Transfer.one qX p'' x - velocity Transfer.one qA ps'' x‖ ≤ 2 * K * √s ∧
        ‖velocity Transfer.one qX p'' x‖ ≤ 2 * K ∧ ‖velocity Transfer.one qA ps'' x‖ ≤ 2 * K ∧
        ‖fderiv ℝ (condMean Transfer.one qX p'') x‖ ≤ K ∧ ‖fderiv ℝ (condMean Transfer.one qA ps'') x‖ ≤ K ∧
        ‖fderiv ℝ (condMean Transfer.one qX qX) x‖ ≤ K ∧ ‖fderiv ℝ (condMean Transfer.one qA qA) x‖ ≤ K := by
  obtain ⟨K, K0, hK⟩ := label_compare (V := V) B c M B0 c0 M0
  refine ⟨K, K0, fun Ω _ P _ Ω' _ γ _ qX qA p'' ps'' gp gs W₁ W₂ mW1 mW2 pW1 pW2 Z₁ Z₂ mZ1 mZ2 pZ1 pZ2
    b1 b2 b3 b4 x1 x2 s s0 dW dZ x hx => ?_⟩
  obtain ⟨f1, g1, d1⟩ := exists_isDualPair Transfer.one qX p''
  obtain ⟨f2, g2, d2⟩ := exists_isDualPair Transfer.one qA ps''
  obtain ⟨f3, g3, d3⟩ := exists_isDualPair Transfer.one qX qX
  obtain ⟨f4, g4, d4⟩ := exists_isDualPair Transfer.one qA qA
  have cross : ∀ (Z : Ω' → V) (W : Ω → V), Measurable Z →
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖Z z‖ ^ 2)) ∂γ ≤ ENNReal.ofReal M → ∀ π : Measure (Ω × Ω'),
      IsCoupling π P γ →
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖Z z.2 - (0 : ℝ) • W z.1‖ ^ 2)) ∂π ≤ ENNReal.ofReal M := by
    intro Z W mZ h π hπ
    have m1 : Measurable fun v : Ω' => ENNReal.ofReal (Real.exp (c * ‖Z v‖ ^ 2)) :=
      ((mZ.norm.pow_const 2).const_mul c).exp.ennreal_ofReal
    simp only [zero_smul, sub_zero]
    exact (hπ.measurePreserving_snd.lintegral_comp m1).le.trans h
  have self : ∀ (q : PTwo V) (f g : V → ℝ), IsDualPair Transfer.one q q f g → ∀ (W : Ω → V), Measurable W →
      MeasurePreserving W P q.meas →
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖W z.2 - (1 : ℝ) • W z.1‖ ^ 2))
          ∂(expPlan P P (labelExp Transfer.one f g W W)) ≤ ENNReal.ofReal M := fun q f g h W mW pW =>
    (Transfer.self_expMoment h mW pW c0 c4).trans (ENNReal.ofReal_le_ofReal Md)
  have C1 := hK Ω Ω' P γ qX p'' qA ps'' f1 g1 f2 g2 d1 d2 (Or.inl gp) (Or.inl gs) W₁ W₂ Z₁ Z₂ mW1 mW2 mZ1 mZ2
    pW1 pW2 pZ1 pZ2 b1 b2 b3 b4 0 le_rfl zero_le_one (cross Z₁ W₁ mZ1 x1 _ (d1.isCoupling_label pW1 pZ1))
    (cross Z₂ W₂ mZ2 x2 _ (d2.isCoupling_label pW2 pZ2)) s s0 dW dZ x hx
  have C2 := hK Ω Ω P P qX qX qA qA f3 g3 f4 g4 d3 d4 (Or.inr rfl) (Or.inr rfl) W₁ W₂ W₁ W₂ mW1 mW2 mW1 mW2
    pW1 pW2 pW1 pW2 b1 b2 b1 b2 1 zero_le_one le_rfl (self qX f3 g3 d3 W₁ mW1 pW1) (self qA f4 g4 d4 W₂ mW2 pW2)
    s s0 dW dW x hx
  obtain ⟨c1, c2, c3, c4', c5⟩ := C1
  obtain ⟨s1, s2, s3, s4, s5⟩ := C2
  refine ⟨?_, ?_, ?_, c4', c5, s4, s5⟩
  · have e : velocity Transfer.one qX p'' x - velocity Transfer.one qA ps'' x
        = (condMean Transfer.one qX p'' x - condMean Transfer.one qA ps'' x)
          - (condMean Transfer.one qX qX x - condMean Transfer.one qA qA x) := by
      unfold velocity
      abel
    rw [e, two_mul, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add c1 s1)
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add c2 s2)
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add c3 s3)

/-- the Gaussian moment bound gives integrability and a second moment bound -/
lemma Transfer.gaussian_second {a C₁ : ℝ} (ha : 0 < a) (p : PTwo V) (hp : GaussianMomentLE a C₁ p.meas) :
    Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas ∧ ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ |C₁| / a := by
  have me : AEStronglyMeasurable (fun y : V => Real.exp (a * ‖y‖ ^ 2)) p.meas :=
    (by fun_prop : Continuous fun y : V => Real.exp (a * ‖y‖ ^ 2)).aestronglyMeasurable
  have i : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas :=
    (lintegral_ofReal_ne_top_iff_integrable me (.of_forall fun _ => (Real.exp_pos _).le)).1
      (hp.trans_lt ENNReal.ofReal_lt_top).ne
  have le : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas ≤ |C₁| := by
    have h : ∫⁻ y, ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) ∂p.meas ≤ ENNReal.ofReal |C₁| :=
      hp.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (Real.exp_pos _).le)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 h
  refine ⟨i, ?_⟩
  rw [le_div_iff₀ ha, mul_comm, ← integral_const_mul]
  refine (integral_mono (((p.memLp_id).integrable_norm_pow two_ne_zero).const_mul a) i fun y => ?_).trans le
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- a dilation of a target with Gaussian moment has a Gaussian moment -/
lemma Transfer.gaussian_dilate {a C₁ l : ℝ} (ha : 0 < a) (l0 : 0 < l) (l1 : l ≤ 1) (p r : PTwo V)
    (hp : GaussianMomentLE a C₁ p.meas) (hr : r.meas = p.meas.map fun x => l • x) :
    HasGaussianMoment r.meas := by
  refine ⟨a, ha, ?_⟩
  have me : AEStronglyMeasurable (fun y : V => Real.exp (a * ‖y‖ ^ 2)) (p.meas.map fun x => l • x) :=
    (by fun_prop : Continuous fun y : V => Real.exp (a * ‖y‖ ^ 2)).aestronglyMeasurable
  rw [hr, integrable_map_measure me (measurable_smul_l l).aemeasurable]
  refine (Transfer.gaussian_second ha p hp).1.mono' (me.comp_aemeasurable (measurable_smul_l l).aemeasurable) (.of_forall fun y => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul, Real.norm_of_nonneg l0.le]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha.le)
  exact pow_le_pow_left₀ (mul_nonneg l0.le (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) l1) 2

theorem transfer_rows (d : ℕ) (C₀ a C₁ : ℝ) (ha : 0 < a) : ∃ C : ℝ, ∀ (t L : ℝ) (ε : Coeff),
    0 < t → t ≤ 1 → √t * L ≤ 1 → ε.1 = t⁻¹ → ∀ p' pₛ : PTwo (E d),
    GaussianMomentLE a C₁ p'.meas → GaussianMomentLE a C₁ pₛ.meas →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X A : Lp (E d) 2 P),
      ‖X‖ + ‖A‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) → ∀ x : E d, ‖x‖ ≤ 2 * L →
        ‖velocity ε (lawOf X) p' x - velocity ε (lawOf A) pₛ x‖ ≤
          C * t ^ (-(1 / 4) : ℝ) * √(‖X - A‖ + dist p' pₛ) ∧
        ‖velocity ε (lawOf X) p' x‖ ≤ C * t ^ (-(1 / 2) : ℝ) ∧
        ‖velocity ε (lawOf A) pₛ x‖ ≤ C * t ^ (-(1 / 2) : ℝ) ∧
        DifferentiableAt ℝ (velocity ε (lawOf X) p') x ∧ DifferentiableAt ℝ (velocity ε (lawOf A) pₛ) x ∧
        ‖fderiv ℝ (velocity ε (lawOf X) p') x‖ ≤ C ∧ ‖fderiv ℝ (velocity ε (lawOf A) pₛ) x‖ ≤ C := by
  obtain ⟨K, K0, hK⟩ := Transfer.unit_rows (V := E d) (max (|C₀| + 1) (√(|C₁| / a) + 1)) (min a (1 / 4))
    (max |C₁| ((2 : ℝ) ^ ((Module.finrank ℝ (E d) : ℝ) / 2)))
    (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (lt_min ha (by norm_num)) (min_le_right _ _)
    (le_max_of_le_left (abs_nonneg _)) (le_max_right _ _)
  set B : ℝ := max (|C₀| + 1) (√(|C₁| / a) + 1) with hB
  set c : ℝ := min a (1 / 4) with hc
  set M : ℝ := max |C₁| ((2 : ℝ) ^ ((Module.finrank ℝ (E d) : ℝ) / 2)) with hM
  have c0 : 0 < c := lt_min ha (by norm_num)
  refine ⟨2 * K, fun t L ε t0 t1 tL hε p' pₛ hp' hpₛ Ω _ P _ X A hXA x hx => ?_⟩
  set l : ℝ := √t with hl
  have l0 : 0 < l := Real.sqrt_pos.2 t0
  have l2 : l ^ 2 = t := Real.sq_sqrt t0.le
  have l1 : l ≤ 1 := Real.sqrt_le_one.2 t1
  have hsc : one.1 = l ^ 2 * ε.1 := by
    rw [l2, hε, mul_inv_cancel₀ t0.ne']
    rfl
  have x' : ‖l • x‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg l0.le]
    refine (mul_le_mul_of_nonneg_left hx l0.le).trans ?_
    linarith
  -- the dilated data
  obtain ⟨p'', hp''⟩ := exists_scaled l p'
  obtain ⟨ps'', hps''⟩ := exists_scaled l pₛ
  have gp := Transfer.gaussian_dilate ha l0 l1 p' p'' hp' hp''
  have gs := Transfer.gaussian_dilate ha l0 l1 pₛ ps'' hpₛ hps''
  have mX : Measurable (X : Ω → E d) := (Lp.stronglyMeasurable X).measurable
  have mA : Measurable (A : Ω → E d) := (Lp.stronglyMeasurable A).measurable
  obtain ⟨qX, hqX⟩ := exists_scaled l (lawOf X)
  obtain ⟨qA, hqA⟩ := exists_scaled l (lawOf A)
  have pX : MeasurePreserving (fun w => l • X w) P qX.meas :=
    scaled_label mX (measurePreserving_lawOf X) hqX
  have pA : MeasurePreserving (fun w => l • A w) P qA.meas :=
    scaled_label mA (measurePreserving_lawOf A) hqA
  obtain ⟨γ, hγ, Y, Y', -, -, -, hY, hY', hd⟩ := exists_isCoupling_norm_eq_dist p' pₛ
  have mY : Measurable (Y : E d × E d → E d) := (Lp.stronglyMeasurable Y).measurable
  have mY' : Measurable (Y' : E d × E d → E d) := (Lp.stronglyMeasurable Y').measurable
  have pY0 : MeasurePreserving Y γ p'.meas := hY ▸ measurePreserving_lawOf Y
  have pY0' : MeasurePreserving Y' γ pₛ.meas := hY' ▸ measurePreserving_lawOf Y'
  have pY : MeasurePreserving (fun z => l • Y z) γ p''.meas := scaled_label mY pY0 hp''
  have pY' : MeasurePreserving (fun z => l • Y' z) γ ps''.meas := scaled_label mY' pY0' hps''
  -- the moments of the labels
  have C0 : 0 ≤ C₀ * t ^ (-(1 / 2) : ℝ) := (add_nonneg (norm_nonneg X) (norm_nonneg A)).trans hXA
  have half : t ^ (-(1 / 2) : ℝ) = l⁻¹ := by
    rw [Real.rpow_neg t0.le, ← Real.sqrt_eq_rpow]
  have B0 : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have src : ∀ Z : Lp (E d) 2 P, ‖Z‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) → ∫ w, ‖l • Z w‖ ^ 2 ∂P ≤ B ^ 2 := by
    intro Z hZ
    have e : ∫ w, ‖l • Z w‖ ^ 2 ∂P = (l * ‖Z‖) ^ 2 := by
      simp only [norm_smul, Real.norm_of_nonneg l0.le, mul_pow]
      rw [integral_const_mul, Transfer.integral_sq_Lp]
    rw [e]
    refine pow_le_pow_left₀ (mul_nonneg l0.le (norm_nonneg _)) ?_ 2
    rw [half] at hZ
    have h := mul_le_mul_of_nonneg_left hZ l0.le
    rw [mul_left_comm, mul_inv_cancel₀ l0.ne', mul_one] at h
    exact h.trans ((le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)))
  have nX : ‖X‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) := (le_add_of_nonneg_right (norm_nonneg _)).trans hXA
  have nA : ‖A‖ ≤ C₀ * t ^ (-(1 / 2) : ℝ) := (le_add_of_nonneg_left (norm_nonneg _)).trans hXA
  have tar : ∀ (p : PTwo (E d)), GaussianMomentLE a C₁ p.meas → ∀ Z : E d × E d → E d, Measurable Z →
      MeasurePreserving Z γ p.meas → ∫ z, ‖l • Z z‖ ^ 2 ∂γ ≤ B ^ 2 := by
    intro p hp Z mZ pZ
    have e : ∫ z, ‖l • Z z‖ ^ 2 ∂γ = l ^ 2 * ∫ y, ‖y‖ ^ 2 ∂p.meas := by
      simp only [norm_smul, Real.norm_of_nonneg l0.le, mul_pow]
      rw [integral_const_mul]
      congr 1
      have h := integral_map (μ := γ) pZ.measurable.aemeasurable (f := fun y : E d => ‖y‖ ^ 2)
        (by fun_prop : Continuous fun y : E d => ‖y‖ ^ 2).aestronglyMeasurable
      rw [pZ.map_eq] at h
      exact h.symm
    rw [e]
    have h1 : l ^ 2 * ∫ y, ‖y‖ ^ 2 ∂p.meas ≤ |C₁| / a := by
      refine (mul_le_of_le_one_left (integral_nonneg fun _ => pow_two_nonneg _) ?_).trans (Transfer.gaussian_second ha p hp).2
      rw [l2]
      exact t1
    refine h1.trans ?_
    have q : 0 ≤ |C₁| / a := div_nonneg (abs_nonneg _) ha.le
    refine (Real.sq_sqrt q).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2)
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  -- the exponential moments of the dilated targets
  have expo : ∀ (p : PTwo (E d)), GaussianMomentLE a C₁ p.meas → ∀ (Z : E d × E d → E d), Measurable Z →
      MeasurePreserving Z γ p.meas →
      ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖l • Z z‖ ^ 2)) ∂γ ≤ ENNReal.ofReal M := by
    intro p hp Z mZ pZ
    have m2 : Measurable fun y : E d => ENNReal.ofReal (Real.exp (a * ‖y‖ ^ 2)) := by fun_prop
    refine le_trans (lintegral_mono fun v => ?_) (((pZ.lintegral_comp m2).le.trans hp).trans
      (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (le_max_left _ _))))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    refine mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (pow_two_nonneg _) ha.le
    rw [norm_smul, Real.norm_of_nonneg l0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) l1
  -- the comparison for every `s` above the distance of the data
  set D : ℝ := ‖X - A‖ + dist p' pₛ with hD
  have D0 : 0 ≤ D := add_nonneg (norm_nonneg _) dist_nonneg
  have comp : ∀ η > (0 : ℝ),
      ‖velocity one qX p'' (l • x) - velocity one qA ps'' (l • x)‖ ≤ 2 * K * √(l * D + η) ∧
      ‖velocity one qX p'' (l • x)‖ ≤ 2 * K ∧ ‖velocity one qA ps'' (l • x)‖ ≤ 2 * K ∧
      ‖fderiv ℝ (condMean one qX p'') (l • x)‖ ≤ K ∧ ‖fderiv ℝ (condMean one qA ps'') (l • x)‖ ≤ K ∧
      ‖fderiv ℝ (condMean one qX qX) (l • x)‖ ≤ K ∧ ‖fderiv ℝ (condMean one qA qA) (l • x)‖ ≤ K := by
    intro η η0
    set s : ℝ := l * D + η with hs
    have s0 : 0 < s := add_pos_of_nonneg_of_pos (mul_nonneg l0.le D0) η0
    have dX : ∫ w, ‖l • X w - l • A w‖ ^ 2 ∂P ≤ s ^ 2 := by
      have e : ∫ w, ‖l • X w - l • A w‖ ^ 2 ∂P = (l * ‖X - A‖) ^ 2 := by
        have h1 : ∀ᵐ w ∂P, ‖l • X w - l • A w‖ ^ 2 = l ^ 2 * ‖(X - A) w‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub X A] with w hw
          rw [hw, Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg l0.le, mul_pow]
        rw [integral_congr_ae h1, integral_const_mul, Transfer.integral_sq_Lp, mul_pow]
      rw [e]
      refine pow_le_pow_left₀ (mul_nonneg l0.le (norm_nonneg _)) ?_ 2
      have h := mul_le_mul_of_nonneg_left (show ‖X - A‖ ≤ D from le_add_of_nonneg_right dist_nonneg) l0.le
      linarith
    have dY : ∫ z, ‖l • Y z - l • Y' z‖ ^ 2 ∂γ ≤ s ^ 2 := by
      have e : ∫ z, ‖l • Y z - l • Y' z‖ ^ 2 ∂γ = (l * dist p' pₛ) ^ 2 := by
        have h1 : ∀ᵐ z ∂γ, ‖l • Y z - l • Y' z‖ ^ 2 = l ^ 2 * ‖(Y - Y') z‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub Y Y'] with z hz
          rw [hz, Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg l0.le, mul_pow]
        rw [integral_congr_ae h1, integral_const_mul, Transfer.integral_sq_Lp, hd, mul_pow]
      rw [e]
      refine pow_le_pow_left₀ (mul_nonneg l0.le dist_nonneg) ?_ 2
      have h := mul_le_mul_of_nonneg_left (show dist p' pₛ ≤ D from le_add_of_nonneg_left (norm_nonneg _)) l0.le
      linarith
    exact hK Ω P (E d × E d) γ qX qA p'' ps'' gp gs (fun w => l • X w) (fun w => l • A w) (mX.const_smul l)
      (mA.const_smul l) pX pA (fun z => l • Y z) (fun z => l • Y' z) (mY.const_smul l) (mY'.const_smul l) pY pY'
      (src X nX) (src A nA) (tar p' hp' Y mY pY0) (tar pₛ hpₛ Y' mY' pY0') (expo p' hp' Y mY pY0)
      (expo pₛ hpₛ Y' mY' pY0') s s0 dX dY (l • x) x'
  obtain ⟨-, n1, n2, a1, a2, a3, a4⟩ := comp 1 one_pos
  have lim : ‖velocity one qX p'' (l • x) - velocity one qA ps'' (l • x)‖ ≤ 2 * K * √(l * D) := by
    have h : Tendsto (fun η : ℝ => 2 * K * √(l * D + η)) (𝓝[>] 0) (𝓝 (2 * K * √(l * D))) := by
      have c : Continuous fun η : ℝ => 2 * K * √(l * D + η) := by fun_prop
      have h := c.tendsto 0
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h (eventually_nhdsWithin_of_forall fun η hη => (comp η hη).1)
  -- undo the dilation
  have dil := (dilation_aux (V := E d) l0 hsc).2
  have undo : ∀ (q ν q' ν' : PTwo (E d)), (q'.meas = q.meas.map fun x => l • x) →
      (ν'.meas = ν.meas.map fun x => l • x) → HasGaussianMoment ν'.meas →
      (∀ y, velocity ε q ν y = l⁻¹ • velocity one q' ν' (l • y)) ∧ DifferentiableAt ℝ (velocity ε q ν) x ∧
      (‖fderiv ℝ (condMean one q' ν') (l • x)‖ ≤ K → ‖fderiv ℝ (condMean one q' q') (l • x)‖ ≤ K →
        ‖fderiv ℝ (velocity ε q ν) x‖ ≤ 2 * K) := by
    intro q ν q' ν' hq hν g
    have v := (dil q ν q' ν' hq hν).2.2.2.2.1
    have ve : ∀ y, velocity ε q ν y = l⁻¹ • velocity one q' ν' (l • y) := fun y => by
      rw [v, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]
    have dc : DifferentiableAt ℝ (condMean one q' ν') (l • x) :=
      (SGF.analyticOnNhd_condMean one (Or.inl g) _ (mem_univ _)).differentiableAt
    have ds : DifferentiableAt ℝ (condMean one q' q') (l • x) :=
      (SGF.analyticOnNhd_condMean one (Or.inr rfl) _ (mem_univ _)).differentiableAt
    have dv : HasFDerivAt (velocity one q' ν')
        (fderiv ℝ (condMean one q' ν') (l • x) - fderiv ℝ (condMean one q' q') (l • x)) (l • x) :=
      dc.hasFDerivAt.sub ds.hasFDerivAt
    have sm : HasFDerivAt (fun y : E d => l • y) (l • ContinuousLinearMap.id ℝ (E d)) x :=
      (hasFDerivAt_id x).const_smul l
    have tot : HasFDerivAt (velocity ε q ν)
        (fderiv ℝ (condMean one q' ν') (l • x) - fderiv ℝ (condMean one q' q') (l • x)) x := by
      have e : velocity ε q ν = fun y => l⁻¹ • velocity one q' ν' (l • y) := funext ve
      rw [e]
      refine ((dv.comp x sm).const_smul l⁻¹).congr_fderiv ?_
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]
    refine ⟨ve, tot.differentiableAt, fun h1 h2 => ?_⟩
    rw [tot.fderiv, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  obtain ⟨v1, df1, b1⟩ := undo (lawOf X) p' qX p'' hqX hp'' gp
  obtain ⟨v2, df2, b2⟩ := undo (lawOf A) pₛ qA ps'' hqA hps'' gs
  have size : ∀ w : E d, ‖w‖ ≤ 2 * K → ‖l⁻¹ • w‖ ≤ 2 * K * t ^ (-(1 / 2) : ℝ) := by
    intro w hw
    rw [norm_smul, norm_inv, Real.norm_of_nonneg l0.le, half, mul_comm (2 * K)]
    exact mul_le_mul_of_nonneg_left hw (inv_nonneg.2 l0.le)
  refine ⟨?_, v1 x ▸ size _ n1, v2 x ▸ size _ n2, df1, df2, b1 a1 a3, b2 a2 a4⟩
  rw [v1 x, v2 x, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg l0.le]
  have quarter : l⁻¹ * √(l * D) = t ^ (-(1 / 4) : ℝ) * √D := by
    have sl : √l = t ^ (1 / 4 : ℝ) := by
      rw [hl, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul t0.le]
      norm_num
    have lq : l⁻¹ * √l = (√l)⁻¹ := by
      have h := Real.mul_self_sqrt l0.le
      have n : √l ≠ 0 := (Real.sqrt_pos.2 l0).ne'
      field_simp
      rw [Real.sq_sqrt l0.le]
    rw [Real.sqrt_mul l0.le, ← mul_assoc, lq, Real.rpow_neg t0.le, ← sl]
  refine (mul_le_mul_of_nonneg_left lim (inv_nonneg.2 l0.le)).trans_eq ?_
  rw [mul_left_comm, quarter]
  ring

end SGF

module

public import SinkhornGradientFlow.Independent.StartPlanB

/-! # Proof of Lemma C.10: the cross plan on the labels and the trial plan (lines 17040 to 17082) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

private lemma two_mul_le (a r : ℝ) : a * r ≤ r ^ 2 / 4 + a ^ 2 := by
  nlinarith only [sq_nonneg (r / 2 - a)]

/-- the exponent `x` is measurable and at most `2tδ|Y|` -/
lemma tiltExp_facts {B t c δ : ℝ} (ht : 0 < t) {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v)
    (bv : ∀ u, ‖v u‖ ≤ δ) :
    Measurable (tiltExp B t c v) ∧ ∀ s, |tiltExp B t c v s| ≤ 2 * (t * δ) * ‖firstPart s.2‖ := by
  have m1 : StronglyMeasurable (mehler c v) := stronglyMeasurable_mehler c mv.stronglyMeasurable
  refine ⟨?_, fun s => ?_⟩
  · unfold tiltExp
    exact (((mv.comp measurable_fst).sub (m1.measurable.comp
      ((measurable_lastPart.comp measurable_snd).div_const B))).inner
      (measurable_firstPart.comp measurable_snd)).const_mul t
  · unfold tiltExp
    have d : ‖v s.1 - mehler c v (lastPart s.2 / B)‖ ≤ 2 * δ := by
      refine (norm_sub_le _ _).trans ?_
      have a := bv s.1
      have b := norm_mehler_le c bv (lastPart s.2 / B)
      linarith
    rw [abs_mul, abs_of_pos ht]
    refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right d (norm_nonneg _))) ht.le).trans_eq ?_
    ring

/-- `e^x` is integrable against `π₀` -/
lemma integrable_exp_tilt {B c a : ℝ} {p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))}
    (cpl : IsCoupling (basePlan B c p) (gaussianReal 0 1) p)
    (mom : Integrable (fun z => Real.exp (‖firstPart z‖ ^ 2 / 4)) p)
    {x : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (mx : Measurable x) (hx : ∀ s, |x s| ≤ a * ‖firstPart s.2‖) :
    Integrable (fun s => Real.exp (x s)) (basePlan B c p) := by
  have h := (cpl.integrable_comp_snd mom).const_mul (Real.exp (a ^ 2))
  refine h.mono' mx.exp.aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ((hx s).trans ?_))
  rw [add_comm]
  exact two_mul_le _ _

/-- the second moment in `Y` of the perturbed target -/
lemma integrable_exp_firstPart {B Cσ : ℝ} {ρ' : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ') (ρ0 : ∀ w, 0 ≤ ρ' w)
    (ρC : ∀ w, ρ' w ≤ Cσ) {p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))} (pm : p = (dens B ρ').map Lm) :
    Integrable (fun z => Real.exp (‖firstPart z‖ ^ 2 / 4)) p := by
  have mF : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (‖firstPart z‖ ^ 2 / 4) :=
    ((measurable_firstPart.norm.pow_const 2).div_const 4).exp
  rw [pm, integrable_map_measure mF.aestronglyMeasurable measurable_Lm.aemeasurable]
  exact (integrable_dens mρ ρ0 ρC (integrable_exp_quarter.comp_fst _)).2

lemma le_of_fib {B : ℝ} (hB : 0 < B) {ρ' : EuclideanSpace ℝ ι × ℝ → ℝ} {m : ℝ → EuclideanSpace ℝ ι} {b Cf Cσ : ℝ}
    (h : Fib (fun s y => ρ' (y, B * s)) m b Cf Cσ) (w : EuclideanSpace ℝ ι × ℝ) : ρ' w ≤ Cσ := by
  have a := h.le (w.2 / B) w.1
  rwa [mul_div_cancel₀ _ hB.ne'] at a

/-! ### the two potentials of the density of the optimal plan against the tilt -/

/-- the potential of the label -/
def potA (t c Z : ℝ) (v : ℝ → EuclideanSpace ℝ ι) (w : ℝ) (f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) (u : ℝ) : ℝ :=
  -(t * f (pathAt v w u)) + c ^ 2 * u ^ 2 / (2 * (1 - c ^ 2)) + Real.log (√(1 - c ^ 2)) + Real.log Z

/-- the potential of the target -/
def potB (B t c : ℝ) (v : ℝ → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ Unit)) : ℝ :=
  -(t * g z) + c ^ 2 * (lastPart z / B) ^ 2 / (2 * (1 - c ^ 2)) + t * ⟪mehler c v (lastPart z / B), firstPart z⟫

lemma measurable_pathAt {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v) (w : ℝ) :
    Measurable (pathAt v w : ℝ → EuclideanSpace ℝ (ι ⊕ Unit)) :=
  measurable_Lm.comp (mv.prodMk (measurable_id.const_mul w))

lemma measurable_potA {t c Z w : ℝ} {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v)
    {f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (mf : Measurable f) : Measurable (potA t c Z v w f) := by
  have a : Measurable fun u => f (pathAt v w u) := mf.comp (measurable_pathAt mv w)
  unfold potA
  exact ((((a.const_mul t).neg.add (((measurable_id.pow_const 2).const_mul _).div_const _)).add_const _).add_const _)

lemma measurable_potB {B t c : ℝ} {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v)
    {g : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (mg : Measurable g) : Measurable (potB B t c v g) := by
  have mV : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart z / B := measurable_lastPart.div_const B
  have mM : Measurable (mehler c v) := (stronglyMeasurable_mehler c mv.stronglyMeasurable).measurable
  unfold potB
  exact (((mg.const_mul t).neg).add (((mV.pow_const 2).const_mul _).div_const _)).add
    (((mM.comp mV).inner measurable_firstPart).const_mul t)

/-- the exponent of the dual density, split against `π₀` and the tilt -/
lemma labelExp_split {B t w Z : ℝ} {ε : Coeff} (hε : ε.1 = t⁻¹) (hB : 0 < B) (v : ℝ → EuclideanSpace ℝ ι)
    (f g : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ) (s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit)) :
    let c := corrF (t * w * B)
    labelExp ε f g (pathAt v w) id s = Real.log (gk c s.1 (lastPart s.2 / B)) + (tiltExp B t c v s - Real.log Z)
      + (potA t c Z v w f s.1 + potB B t c v g s.2) := by
  intro c
  have hc : c ^ 2 < 1 := corrF_sq _
  have p1 := one_sub_sq_pos hc
  have sq0 : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 p1
  have twB : c / (1 - c ^ 2) = t * w * B := corrF_eq _
  have lg : Real.log (gk c s.1 (lastPart s.2 / B)) = -Real.log (√(1 - c ^ 2))
      + (2 * c * s.1 * (lastPart s.2 / B) - c ^ 2 * (s.1 ^ 2 + (lastPart s.2 / B) ^ 2)) / (2 * (1 - c ^ 2)) := by
    unfold gk
    rw [Real.log_mul (inv_ne_zero sq0.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  have ip : ⟪pathAt v w s.1, s.2⟫ = ⟪v s.1, firstPart s.2⟫ + w * s.1 * lastPart s.2 := by
    rw [inner_split]
    have e1 : firstPart (pathAt v w s.1) = v s.1 := firstPart_withLast _ _
    have e2 : lastPart (pathAt v w s.1) = w * s.1 := rfl
    rw [e1, e2]
  have cross : t * (w * s.1 * lastPart s.2) = c / (1 - c ^ 2) * s.1 * (lastPart s.2 / B) := by
    rw [twB]
    field_simp
  have xs : tiltExp B t c v s = t * (⟪v s.1, firstPart s.2⟫ - ⟪mehler c v (lastPart s.2 / B), firstPart s.2⟫) := by
    unfold tiltExp
    rw [inner_sub_left]
  have Ls : labelExp ε f g (pathAt v w) id s = t * (⟪pathAt v w s.1, s.2⟫ - f (pathAt v w s.1) - g s.2) := by
    unfold labelExp
    rw [hε, div_inv_eq_mul, mul_comm]
    rfl
  have split : (2 * c * s.1 * (lastPart s.2 / B) - c ^ 2 * (s.1 ^ 2 + (lastPart s.2 / B) ^ 2)) / (2 * (1 - c ^ 2))
      = c / (1 - c ^ 2) * s.1 * (lastPart s.2 / B) - c ^ 2 * s.1 ^ 2 / (2 * (1 - c ^ 2))
        - c ^ 2 * (lastPart s.2 / B) ^ 2 / (2 * (1 - c ^ 2)) := by
    have := p1.ne'
    field_simp
    ring
  unfold potA potB
  rw [Ls, lg, split, xs, ip]
  linear_combination cross

/-- the optimal plan on the labels has the density `exp(a(u) + b(z))` against the tilt of `π₀` -/
lemma expPlan_eq_tilted {B t w : ℝ} {ε : Coeff} (hε : ε.1 = t⁻¹) (hB : 0 < B) {v : ℝ → EuclideanSpace ℝ ι}
    (mv : Measurable v) {f g : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (mf : Measurable f) (mg : Measurable g)
    (p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))) [IsProbabilityMeasure p]
    (ix : Integrable (fun s => Real.exp (tiltExp B t (corrF (t * w * B)) v s)) (basePlan B (corrF (t * w * B)) p))
    (mx : Measurable (tiltExp B t (corrF (t * w * B)) v)) [IsProbabilityMeasure (basePlan B (corrF (t * w * B)) p)] :
    let c := corrF (t * w * B)
    let Z := ∫ s, Real.exp (tiltExp B t c v s) ∂basePlan B c p
    expPlan (gaussianReal 0 1) p (labelExp ε f g (pathAt v w) id)
      = ((basePlan B c p).tilted (tiltExp B t c v)).withDensity
          fun s => ENNReal.ofReal (Real.exp (potA t c Z v w f s.1 + potB B t c v g s.2)) := by
  intro c Z
  have hc : c ^ 2 < 1 := corrF_sq _
  have Z0 : 0 < Z := integral_exp_pos ix
  set x := tiltExp B t c v with hx
  have mV : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart z / B := measurable_lastPart.div_const B
  have mD : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => ENNReal.ofReal (gk c s.1 (lastPart s.2 / B)) :=
    ((measurable_gk c).comp (measurable_fst.prodMk (mV.comp measurable_snd))).ennreal_ofReal
  have mT : Measurable fun s => ENNReal.ofReal (Real.exp (x s) / Z) := (mx.exp.div_const _).ennreal_ofReal
  have mE : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) =>
      ENNReal.ofReal (Real.exp (potA t c Z v w f s.1 + potB B t c v g s.2)) :=
    (((measurable_potA mv mf).comp measurable_fst).add ((measurable_potB mv mg).comp measurable_snd)).exp.ennreal_ofReal
  have tl : (basePlan B c p).tilted x
      = (((gaussianReal 0 1).prod p).withDensity fun s => ENNReal.ofReal (gk c s.1 (lastPart s.2 / B))).withDensity
          fun s => ENNReal.ofReal (Real.exp (x s) / Z) := by
    rw [← basePlan_eq hc p]
    rfl
  rw [tl, ← withDensity_mul _ mD mT, ← withDensity_mul _ (mD.mul mT) mE]
  unfold expPlan
  refine congrArg _ (funext fun s => ?_)
  have g0 := gk_pos hc s.1 (lastPart s.2 / B)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul g0.le, ← ENNReal.ofReal_mul (mul_nonneg g0.le (div_nonneg (Real.exp_pos _).le Z0.le))]
  refine congrArg _ ?_
  have k := labelExp_split (w := w) (Z := Z) hε hB v f g s
  rw [k, Real.exp_add, Real.exp_add, Real.exp_log g0, Real.exp_sub, Real.exp_log Z0]

lemma integrable_potA {t c Z w : ℝ} {v : ℝ → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ}
    (i : Integrable (fun u => f (pathAt v w u)) (gaussianReal 0 1)) :
    Integrable (potA t c Z v w f) (gaussianReal 0 1) := by
  have i2 : Integrable (fun u : ℝ => u ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top : MemLp id 2 (gaussianReal 0 1)).integrable_sq
  unfold potA
  exact ((((i.const_mul t).neg.add ((i2.const_mul _).div_const _)).add (integrable_const _)).add
    (integrable_const _))

lemma norm_firstPart_le (z : EuclideanSpace ℝ (ι ⊕ Unit)) : ‖firstPart z‖ ≤ ‖z‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma integrable_mehler_firstPart {B c δ : ℝ} {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v)
    (bv : ∀ u, ‖v u‖ ≤ δ) (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) :
    Integrable (fun z => ⟪mehler c v (lastPart z / B), firstPart z⟫) p.meas := by
  have mV : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart z / B := measurable_lastPart.div_const B
  have mM : Measurable (mehler c v) := (stronglyMeasurable_mehler c mv.stronglyMeasurable).measurable
  have n1 : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ‖z‖) p.meas := (p.memLp_id.integrable one_le_two).norm
  have d : 0 ≤ δ := (norm_nonneg _).trans (bv 0)
  have m1 : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ⟪mehler c v (lastPart z / B), firstPart z⟫ :=
    (mM.comp mV).inner measurable_firstPart
  refine (n1.const_mul δ).mono' m1.aestronglyMeasurable (.of_forall fun z => ?_)
  have a : ‖mehler c v (lastPart z / B)‖ ≤ δ := norm_mehler_le c bv _
  calc ‖⟪mehler c v (lastPart z / B), firstPart z⟫‖
      ≤ ‖mehler c v (lastPart z / B)‖ * ‖firstPart z‖ := norm_inner_le_norm _ _
    _ ≤ δ * ‖z‖ := mul_le_mul a (norm_firstPart_le z) (norm_nonneg _) d

lemma integrable_potB {B t c δ : ℝ} (hB : 0 < B) {v : ℝ → EuclideanSpace ℝ ι} (mv : Measurable v)
    (bv : ∀ u, ‖v u‖ ≤ δ) {g : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (p : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)))
    (line : p.meas.map lastPart = lineGaussian B) (i : Integrable g p.meas) : Integrable (potB B t c v g) p.meas := by
  have pp : IsProbabilityMeasure p.meas := (p : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  have mV : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart z / B := measurable_lastPart.div_const B
  have mM : Measurable (mehler c v) := (stronglyMeasurable_mehler c mv.stronglyMeasurable).measurable
  have i2 : Integrable (fun z => (lastPart z / B) ^ 2) p.meas := by
    have d := map_div_line hB line
    have s2 : Integrable (fun u : ℝ => u ^ 2) (p.meas.map fun z => lastPart z / B) := by
      rw [d]
      exact (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top : MemLp id 2 (gaussianReal 0 1)).integrable_sq
    exact (integrable_map_measure s2.aestronglyMeasurable mV.aemeasurable).1 s2
  have i3 : Integrable (fun z => ⟪mehler c v (lastPart z / B), firstPart z⟫) p.meas :=
    integrable_mehler_firstPart mv bv p
  unfold potB
  exact ((i.const_mul t).neg.add ((i2.const_mul _).div_const _)).add (i3.const_mul t)

/-- **l. 17040–17048**: the cross plan on the labels: marginals, form, rows and minimality relative to the tilt of `π₀` -/
theorem lifted_plan {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) : ∃ κ₀ > 0, ∀ (t w δ M : ℝ), 0 < t → ∀ ε
    (p p' q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) r m v, IsResponse B θ₀ c₀ K₀ t w δ κ₀ M ε p p' q r m v →
      let c := corrF (t * w * B)
      let ρ := (basePlan B c p'.meas).tilted (tiltExp B t c v)
      (basePlan B c p'.meas).map Prod.fst = gaussianReal 0 1 ∧ (basePlan B c p'.meas).map Prod.snd = p'.meas ∧
      ∃ π : Measure (ℝ × EuclideanSpace ℝ (ι ⊕ Unit)), π.map Prod.fst = gaussianReal 0 1 ∧ π.map Prod.snd = p'.meas ∧
        (∃ (a : ℝ → ℝ) (b : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), Measurable a ∧ Measurable b ∧
          π = ρ.withDensity fun s => ENNReal.ofReal (Real.exp (a s.1 + b s.2))) ∧
        (∀ g : ℝ → ℝ, Measurable g → (∃ K, ∀ u, |g u| ≤ K) →
          ∫ s, g s.1 • s.2 ∂π = ∫ u, g u • condMean ε q p' (pathAt v w u) ∂gaussianReal 0 1) ∧
        ∀ π' : Measure (ℝ × EuclideanSpace ℝ (ι ⊕ Unit)), π'.map Prod.fst = gaussianReal 0 1 → π'.map Prod.snd = p'.meas →
          InformationTheory.klDiv π ρ ≤ InformationTheory.klDiv π' ρ := by
  obtain ⟨Cf, Cσ, κ₀, _, _, κ00, H⟩ := resp_fib ι (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  refine ⟨κ₀, κ00, fun t w δ M ht ε p p' q r m v h => ?_⟩
  obtain ⟨pm, mρ, ρ0, _, line, fib⟩ := H t p p' r h.start m h.profile h.density
  intro c ρ
  have hc : c ^ 2 < 1 := corrF_sq _
  have pp : IsProbabilityMeasure p'.meas := (p' : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  set ρ' : EuclideanSpace ℝ ι × ℝ → ℝ := fun w => pertRatio B r m (Lm w) with hρ'
  have cpl : IsCoupling (basePlan B c p'.meas) (gaussianReal 0 1) p'.meas := isCoupling_basePlan hB hc _ line
  refine ⟨cpl.fst_eq, cpl.snd_eq, ?_⟩
  have mom := integrable_exp_firstPart mρ ρ0 (le_of_fib hB fib) pm
  obtain ⟨mx, bx⟩ := tiltExp_facts (B := B) (c := c) ht h.meas h.small
  set x : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := tiltExp B t c v with hx
  have ix : Integrable (fun s => Real.exp (x s)) (basePlan B c p'.meas) := integrable_exp_tilt cpl mom mx bx
  have pb : IsProbabilityMeasure (basePlan B c p'.meas) := by
    refine ⟨?_⟩
    have a := congrArg (fun μ : Measure ℝ => μ univ) cpl.fst_eq
    simpa only [Measure.fst_univ, measure_univ] using a
  set Z : ℝ := ∫ s, Real.exp (x s) ∂basePlan B c p'.meas with hZ
  have Z0 : 0 < Z := integral_exp_pos ix
  have pρ : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted ix
  -- the potentials
  obtain ⟨f, g, hfg⟩ := exists_isDualPair ε q p'
  have hX : MeasurePreserving (pathAt v w) (gaussianReal 0 1) q.meas := ⟨measurable_pathAt h.meas w, h.law.symm⟩
  have hY : MeasurePreserving (id : EuclideanSpace ℝ (ι ⊕ Unit) → EuclideanSpace ℝ (ι ⊕ Unit)) p'.meas p'.meas :=
    MeasurePreserving.id _
  set π := expPlan (gaussianReal 0 1) p'.meas (labelExp ε f g (pathAt v w) id) with hπ
  have cπ : IsCoupling π (gaussianReal 0 1) p'.meas := hfg.isCoupling_label hX hY
  have pπ : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have a := congrArg (fun μ : Measure ℝ => μ univ) cπ.fst_eq
    simpa only [Measure.fst_univ, measure_univ] using a
  have mf : Measurable f := hfg.measurable_left
  have mg : Measurable g := hfg.measurable_right
  set a : ℝ → ℝ := potA t c Z v w f with ha
  set bb : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := potB B t c v g with hbb
  have ma : Measurable a := measurable_potA h.meas mf
  have mbb : Measurable bb := measurable_potB h.meas mg
  have piρ : π = ρ.withDensity fun s => ENNReal.ofReal (Real.exp (a s.1 + bb s.2)) :=
    expPlan_eq_tilted (w := w) h.coeff hB h.meas mf mg p'.meas ix mx
  have ia : Integrable a (gaussianReal 0 1) := integrable_potA (hX.integrable_comp_of_integrable hfg.integrable.1)
  have ibb : Integrable bb p'.meas := integrable_potB hB h.meas h.small p' line hfg.integrable.2
  have isum : ∀ μ : Measure (ℝ × EuclideanSpace ℝ (ι ⊕ Unit)), IsCoupling μ (gaussianReal 0 1) p'.meas →
      Integrable (fun s => a s.1 + bb s.2) μ ∧
        ∫ s, (a s.1 + bb s.2) ∂μ = ∫ u, a u ∂gaussianReal 0 1 + ∫ z, bb z ∂p'.meas := by
    intro μ hμ
    have j1 := hμ.integrable_comp_fst ia
    have j2 := hμ.integrable_comp_snd ibb
    refine ⟨j1.add j2, ?_⟩
    rw [integral_add j1 j2, hμ.integral_comp_fst ia.aestronglyMeasurable,
      hμ.integral_comp_snd ibb.aestronglyMeasurable]
  refine ⟨π, cπ.fst_eq, cπ.snd_eq, ⟨a, bb, ma, mbb, piρ⟩, fun gg mgg hgg => ?_, fun π' f1 f2 => ?_⟩
  · obtain ⟨K, hK⟩ := hgg
    have iv : Integrable (fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => gg s.1 • s.2) π := by
      have n1 := cπ.integrable_comp_snd ((p'.memLp_id.integrable one_le_two).norm)
      refine (n1.const_mul K).mono' ((mgg.comp measurable_fst).smul measurable_snd).aestronglyMeasurable
        (.of_forall fun s => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
    have mc : MemLp (fun u => condMean ε q p' (pathAt v w u)) 2 (gaussianReal 0 1) :=
      (memLp_condMean ε q p').comp_measurePreserving hX
    have iw : Integrable (fun u => gg u • condMean ε q p' (pathAt v w u)) (gaussianReal 0 1) :=
      (mc.integrable one_le_two).bdd_smul K mgg.aestronglyMeasurable (.of_forall fun u => by
        rw [Real.norm_eq_abs]
        exact hK u)
    refine ext_inner_left ℝ fun e => ?_
    have hH : MemLp (fun u => gg u • e) 2 (gaussianReal 0 1) := by
      refine MemLp.of_bound (mgg.smul_const e).aestronglyMeasurable (K * ‖e‖) (.of_forall fun u => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
    obtain ⟨_, eq⟩ := hfg.integral_inner_label hX hY hH
    rw [← integral_inner iv, ← integral_inner iw]
    have l : (fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => ⟪e, gg s.1 • s.2⟫) = fun s => ⟪gg s.1 • e, id s.2⟫ :=
      funext fun s => by rw [real_inner_smul_right, real_inner_smul_left, id]
    have r : (fun u => ⟪e, gg u • condMean ε q p' (pathAt v w u)⟫)
        = fun u => ⟪gg u • e, condMean ε q p' (pathAt v w u)⟫ :=
      funext fun u => by rw [real_inner_smul_right, real_inner_smul_left]
    rw [l, r]
    exact eq
  · have cπ' : IsCoupling π' (gaussianReal 0 1) p'.meas := ⟨f1, f2⟩
    have pπ' : IsProbabilityMeasure π' := by
      refine ⟨?_⟩
      have b := congrArg (fun μ : Measure ℝ => μ univ) f1
      simpa only [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]
        using b
    exact klDiv_le_of_exp (h := fun s => a s.1 + bb s.2) piρ
      ((ma.comp measurable_fst).add (mbb.comp measurable_snd)) (isum π cπ).1 (isum π' cπ').1
      ((isum π cπ).2.trans (isum π' cπ').2.symm)

end SGF.StartText

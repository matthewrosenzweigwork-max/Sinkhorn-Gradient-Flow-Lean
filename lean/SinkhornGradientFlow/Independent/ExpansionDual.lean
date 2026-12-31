module
public import Mathlib
public import SinkhornGradientFlow.Independent.ExpansionCoeff

/-!
# The fixed point gives the Sinkhorn potentials
-/

public section
open Set Metric Filter Topology MeasureTheory TauCeti
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
set_option maxSynthPendingDepth 3
namespace SGF.Ident
open SGF.Pot SGF.Bnd

variable {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {d : Data P (EuclideanSpace ℝ ι)} {Q : Kern d}
  {Y : Lp (EuclideanSpace ℝ ι) ⊤ P} {ν : Measure (EuclideanSpace ℝ ι)}

/-- the self problem satisfies the hypothesis on the second marginal -/
lemma setting_self (hY : Y ∈ ball d.X 1) : Setting (kerSelf d) Y (P.map Y) where
  Y_mem := hY
  prob := law_prob Y
  mom := law_expMom hY
  hU := by
    intro u hu he
    have h := self_int (P := P) (V := EuclideanSpace ℝ ι) d (X := ℝ) (F := Gf) (K := KG)
      Gf_smooth Gf_Bd
    have ae := h.2.2.2.2 u hu
    have c : Continuous fun y => Gf ((u, y) : Wv P (EuclideanSpace ℝ ι)) :=
      Gf_smooth.continuous.comp (by fun_prop)
    have m := (Lp.aestronglyMeasurable Y).aemeasurable
    change intX P ℝ (Nem P Gf (packL P AY u)) = _
    rw [intX_apply, integral_map m c.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae] with w hw
    rw [hw, he]

/-- the cross problem -/
lemma setting_cross {a C₁ : ℝ} {p : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure p]
    (ha : 0 < a) (hp : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p ≤ C₁) (hY : Y ∈ ball d.X 1) :
    Setting (kerCross d p ha hp hC) Y p where
  Y_mem := hY
  prob := inferInstance
  mom := fun K => (exp_moment ha hp hC K).1
  hU := fun _ _ _ => rfl

/-- **The dual pair.** -/
lemma logPartition_eq_w (s : Setting Q Y ν) (ε : Coeff) {t : ℝ} (ht : 0 < t)
    (htβ : t < Q.beta1) (hε : ε.1 = t⁻¹) (qP νP : PTwo (EuclideanSpace ℝ ι))
    (hq : qP.meas = P.map Y) (hν : νP.meas = ν) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ < d.L + 1) :
    logPartition ε qP νP x = Q.w (t, (Y, x)) := by
  have := s.prob
  have hp : ((t, Y) : ℝ × Lp (EuclideanSpace ℝ ι) ⊤ P) ∈ Q.S1 :=
    ⟨⟨by linarith, htβ⟩, s.Y_mem⟩
  set z := Q.zp (t, Y) with hz
  set v := Q.v (t, Y) with hv
  have zd : z ∈ d.domZ := Q.zp_mem hp
  have z1 : z.1 = t := rfl
  have z2 : z.2.1 = Y := rfl
  have z3 : z.2.2 = v := rfl
  have udom : ∀ y : EuclideanSpace ℝ ι, ‖y‖ < d.L + 1 → (z, y) ∈ d.dom := fun y hy =>
    d.mem_dom_of_domZ zd hy
  -- the integrand
  have Sc : Continuous fun y => S z y := by
    have c : Continuous fun y => (Gf (((z, 0), y) : Wv P (EuclideanSpace ℝ ι)))⁻¹ :=
      (Gf_smooth.continuous.comp (by fun_prop)).inv₀ fun y =>
        (mul_pos (Real.exp_pos _) (inv_pos.2 (S_pos _ _))).ne'
    refine c.congr fun y => ?_
    unfold Gf
    simp
  have Slow : ∀ y : EuclideanSpace ℝ ι, Real.exp (-(t * ‖Y‖ * ‖y‖ + ‖v‖)) ≤ S z y := by
    intro y
    rw [S_eq]
    have h := integral_mono_ae (μ := P) (integrable_const (Real.exp (-(t * ‖Y‖ * ‖y‖ + ‖v‖))))
      (integrable_S z y) ?_
    · simpa using h
    filter_upwards [ae_le_norm Y, ae_le_norm v] with w h1 h2
    refine Real.exp_le_exp.2 ?_
    rw [z1, z2, z3]
    have a1 : -(‖Y‖ * ‖y‖) ≤ ⟪Y w, y⟫ := by
      have := abs_real_inner_le_norm (Y w) y
      have := neg_abs_le ⟪Y w, y⟫
      have := mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
      linarith
    have a2 : v w ≤ ‖v‖ := (le_abs_self _).trans h2
    have := mul_le_mul_of_nonneg_left a1 ht.le
    nlinarith [this, a2]
  set F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun x y => Real.exp (t * ⟪x, y⟫) * (S z y)⁻¹ with hF
  have Fpos : ∀ x y, 0 < F x y := fun x y => mul_pos (Real.exp_pos _) (inv_pos.2 (S_pos _ _))
  have Fc : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => F p.1 p.2 := by
    refine Continuous.mul (by fun_prop) ?_
    exact (Sc.comp continuous_snd).inv₀ fun p => (S_pos _ _).ne'
  have Fi : ∀ x, Integrable (F x) ν := by
    intro x
    set K := ⌈t * ‖x‖ + t * ‖Y‖⌉₊ with hK
    refine ((s.mom K).const_mul (Real.exp ‖v‖)).mono'
      (Fc.comp (by fun_prop : Continuous fun y : EuclideanSpace ℝ ι => (x, y))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Fpos x y).le]
    have h1 : (S z y)⁻¹ ≤ Real.exp (t * ‖Y‖ * ‖y‖ + ‖v‖) := by
      have h := inv_anti₀ (Real.exp_pos _) (Slow y)
      rwa [← Real.exp_neg, neg_neg] at h
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have h2 := Nat.le_ceil (t * ‖x‖ + t * ‖Y‖)
    rw [← hK] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
    have h4 := mul_le_mul_of_nonneg_left (real_inner_le_norm x y) ht.le
    nlinarith [h3, h4]
  set U : EuclideanSpace ℝ ι → ℝ := fun x => ∫ y, F x y ∂ν with hU
  have Upos : ∀ x, 0 < U x := fun x => by
    have i : Integrable (fun y => Real.exp (Real.log (F x y))) ν :=
      (Fi x).congr (Eventually.of_forall fun y => (Real.exp_log (Fpos x y)).symm)
    have h := integral_exp_pos i
    simp only [Real.exp_log (Fpos x _)] at h
    exact h
  have Um : Measurable U :=
    (Fc.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have QU : ∀ y : EuclideanSpace ℝ ι, ‖y‖ < d.L + 1 → Q.U (z, y) = U y := by
    intro y hy
    rw [s.hU _ (udom y hy) z2]
    rfl
  have vae : ∀ᵐ w ∂P, v w = Real.log (U (Y w)) - Real.log (U 0) := by
    have x0 : ‖(0 : EuclideanSpace ℝ ι)‖ < d.L + 1 := by
      rw [norm_zero]; linarith [d.one_le]
    filter_upwards [Q.v_eq_w hp, ae_le_norm Y] with w h1 h2
    have hy : ‖Y w‖ < d.L + 1 := h2.trans_lt (norm_Y s.Y_mem)
    rw [hv, h1]
    change Real.log (Q.U (z, Y w)) - Real.log (Q.U (z, 0)) = _
    rw [QU _ hy, QU _ x0]
  -- the potentials
  set f : EuclideanSpace ℝ ι → ℝ := fun x => Real.log (U x / U 0) / t with hf
  set g : EuclideanSpace ℝ ι → ℝ := fun y => Real.log (S z y) / t with hg
  have fm : Measurable f := ((Um.div_const _).log).div_const _
  have gm : Measurable g := (Sc.measurable.log).div_const _
  set K : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp ((⟪p.1, p.2⟫ - f p.1 - g p.2) / ε.1)) with hK
  have Km : Measurable K := by rw [hK]; fun_prop
  have Kv : ∀ x y, Real.exp ((⟪x, y⟫ - f x - g y) / ε.1) = (U 0 / U x) * F x y := by
    intro x y
    have e : (⟪x, y⟫ - f x - g y) / ε.1
        = t * ⟪x, y⟫ - Real.log (U x / U 0) - Real.log (S z y) := by
      rw [hε, div_inv_eq_mul, hf, hg]
      change (⟪x, y⟫ - Real.log (U x / U 0) / t - Real.log (S z y) / t) * t = _
      field_simp
    rw [e, Real.exp_sub, Real.exp_sub, Real.exp_log (div_pos (Upos x) (Upos 0)),
      Real.exp_log (S_pos _ _), hF]
    change _ = U 0 / U x * (Real.exp (t * ⟪x, y⟫) * (S z y)⁻¹)
    have := (Upos x).ne'
    have := (Upos 0).ne'
    have := (S_pos z y).ne'
    field_simp
  have qp : IsProbabilityMeasure qP.meas := by rw [hq]; exact law_prob Y
  have np : IsProbabilityMeasure νP.meas := by rw [hν]; exact s.prob
  have lin1 : ∀ x, ∫⁻ y, K (x, y) ∂νP.meas = ENNReal.ofReal (U 0) := by
    intro x
    rw [hν]
    change ∫⁻ y, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - f x - g y) / ε.1)) ∂ν = _
    simp only [Kv]
    rw [← ofReal_integral_eq_lintegral_ofReal ((Fi x).const_mul _)
      (Eventually.of_forall fun y => mul_nonneg (div_nonneg (Upos 0).le (Upos x).le) (Fpos x y).le),
      integral_const_mul]
    change ENNReal.ofReal (U 0 / U x * U x) = _
    rw [div_mul_cancel₀ _ (Upos x).ne']
  have m := (Lp.aestronglyMeasurable Y).aemeasurable
  have lin2 : ∀ y, ∫⁻ x, K (x, y) ∂qP.meas = 1 := by
    intro y
    rw [hq]
    have Kc : Measurable fun x => K (x, y) := Km.comp (by fun_prop)
    rw [lintegral_map' Kc.aemeasurable m]
    have e : (fun w => K (Y w, y)) =ᵐ[P]
        fun w => ENNReal.ofReal (Real.exp (t * ⟪Y w, y⟫ - v w) * (S z y)⁻¹) := by
      filter_upwards [vae] with w hw
      change ENNReal.ofReal (Real.exp ((⟪Y w, y⟫ - f (Y w) - g y) / ε.1)) = _
      rw [Kv, hw, Real.exp_sub, Real.exp_sub, Real.exp_log (Upos _), Real.exp_log (Upos _), hF]
      congr 1
      change U 0 / U (Y w) * (Real.exp (t * ⟪Y w, y⟫) * (S z y)⁻¹) = _
      have := (Upos (Y w)).ne'
      have := (Upos 0).ne'
      field_simp
    have i : Integrable (fun w => Real.exp (t * ⟪Y w, y⟫ - v w)) P := by
      have h := integrable_S z y
      rwa [z1, z2, z3] at h
    rw [lintegral_congr_ae e, ← ofReal_integral_eq_lintegral_ofReal (i.mul_const _)
      (Eventually.of_forall fun w => mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (S_pos _ _).le)),
      integral_mul_const]
    have e2 : ∫ w, Real.exp (t * ⟪Y w, y⟫ - v w) ∂P = S z y := by
      rw [S_eq, z1, z2, z3]
    rw [e2, mul_inv_cancel₀ (S_pos _ _).ne', ENNReal.ofReal_one]
  set π := (qP.meas.prod νP.meas).withDensity K with hπ
  have m1 : π.fst = ENNReal.ofReal (U 0) • qP.meas := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.fst_apply hA, ← Set.prod_univ, hπ, withDensity_apply _ (hA.prod .univ),
      setLIntegral_prod _ Km.aemeasurable.restrict]
    simp only [Measure.restrict_univ, lin1]
    rw [setLIntegral_const, smul_apply, smul_eq_mul]
  have m2 : π.snd = νP.meas := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.snd_apply hB, ← Set.univ_prod, hπ, withDensity_apply _ (MeasurableSet.univ.prod hB),
      ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ Km.aemeasurable]
    simp only [lin2]
    rw [setLIntegral_const, one_mul]
  have U1 : ENNReal.ofReal (U 0) = 1 := by
    have a : π.fst univ = π univ := by rw [Measure.fst_apply .univ, Set.preimage_univ]
    have b : π.snd univ = π univ := by rw [Measure.snd_apply .univ, Set.preimage_univ]
    rw [m1, smul_apply, smul_eq_mul, measure_univ, mul_one] at a
    rw [m2, measure_univ] at b
    rw [a, ← b]
  have dp : IsDualPair ε qP νP f g :=
    ⟨fm, gm, ⟨by rw [← hK, ← hπ, m1, U1, one_smul], by rw [← hK, ← hπ, m2]⟩⟩
  have lp : IsLogPartition ε qP νP fun x => Real.log (U x / U 0) := by
    refine ⟨f, g, dp, fun x => ?_⟩
    have e : ∀ x, ∫ y, Real.exp ((⟪x, y⟫ - g y) / ε.1) ∂νP.meas = U x := by
      intro x
      rw [hν]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have a : (⟪x, y⟫ - g y) / ε.1 = t * ⟪x, y⟫ - Real.log (S z y) := by
        rw [hε, div_inv_eq_mul, hg]
        change (⟪x, y⟫ - Real.log (S z y) / t) * t = _
        field_simp
      change Real.exp ((⟪x, y⟫ - g y) / ε.1) = Real.exp (t * ⟪x, y⟫) * (S z y)⁻¹
      rw [a, Real.exp_sub, Real.exp_log (S_pos _ _), div_eq_mul_inv]
    rw [e, e]
  have x0 : ‖(0 : EuclideanSpace ℝ ι)‖ < d.L + 1 := by
    rw [norm_zero]; linarith [d.one_le]
  have u := (existsUnique_logPartition ε qP νP).unique
    (existsUnique_logPartition ε qP νP).choose_spec.1 lp
  change (existsUnique_logPartition ε qP νP).choose x = _
  rw [u]
  change Real.log (U x / U 0) = Real.log (Q.U (z, x)) - Real.log (Q.U (z, 0))
  rw [QU x hx, QU 0 x0, Real.log_div (Upos x).ne' (Upos 0).ne']

end SGF.Ident

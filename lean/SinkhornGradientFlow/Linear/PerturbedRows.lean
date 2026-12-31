module
public import SinkhornGradientFlow.Strict.SubgaussianRows
public import SinkhornGradientFlow.Flow.CrossRow

/-! # Conditional laws for second marginals near a strongly log-concave law

If `ν` has a density with values in `[l, M]` with respect to a strongly log-concave law, then the conditional laws of every optimal plan
with second marginal `ν` are subgaussian, with a constant depending on `M / l`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {q p ν : PTwo V} {f g : V → ℝ} {m : ℝ}

theorem integral_comb {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {F G : Ω → ℝ} (hF : Integrable F ρ)
    (hG : Integrable G ρ) (c d : ℝ) : Integrable (fun u => (c * F u + d * G u) / 2 - 1) ρ ∧
      ∫ u, ((c * F u + d * G u) / 2 - 1) ∂ρ = (c * (∫ u, F u ∂ρ) + d * ∫ u, G u ∂ρ) / 2 - 1 := by
  have h1 := (hF.const_mul c).fun_add (hG.const_mul d)
  refine ⟨(h1.div_const 2).sub (integrable_const 1), ?_⟩
  rw [integral_sub (h1.div_const 2) (integrable_const 1), integral_div, integral_add (hF.const_mul _) (hG.const_mul _),
    integral_const_mul, integral_const_mul]
  simp

/-- centred exponential moments under a law with bounded density -/
theorem integral_exp_sub_mean_le {Ω : Type*} [MeasurableSpace Ω] {κ μ : Measure Ω} [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
    {R : ℝ} (hR : 1 ≤ R) (hle : μ ≤ ENNReal.ofReal R • κ) {X : Ω → ℝ} (h1 : Integrable X κ) (hp : Integrable (fun y => Real.exp (X y)) κ)
    (hn : Integrable (fun y => Real.exp (-X y)) κ) {s : ℝ} (hs1 : ∫ y, Real.exp (X y - ∫ z, X z ∂κ) ∂κ ≤ Real.exp s)
    (hs2 : ∫ y, Real.exp (-X y - ∫ z, -X z ∂κ) ∂κ ≤ Real.exp s) :
    ∫ y, Real.exp (X y - ∫ z, X z ∂μ) ∂μ ≤ Real.exp (2 * R ^ 2 * s) := by
  have hR0 : 0 < R := by linarith
  have tr {F : Ω → ℝ} (hF : Integrable F κ) : Integrable F μ :=
    (hF.smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  have tl {F : Ω → ℝ} (h0 : ∀ y, 0 ≤ F y) (hF : Integrable F κ) : ∫ y, F y ∂μ ≤ R * ∫ y, F y ∂κ := by
    have := integral_mono_measure hle (ae_of_all _ h0) (hF.smul_measure ENNReal.ofReal_ne_top)
    rwa [integral_smul_measure, ENNReal.toReal_ofReal hR0.le, smul_eq_mul] at this
  set A := ∫ y, Real.exp (X y) ∂κ
  set B := ∫ y, Real.exp (-X y) ∂κ
  set a := ∫ y, Real.exp (X y) ∂μ
  set b := ∫ y, Real.exp (-X y) ∂μ
  have hcosh : ∀ t u : ℝ, 0 ≤ (Real.exp t * Real.exp (-u) + Real.exp (-t) * Real.exp u) / 2 - 1 := fun t u => by
    rw [← Real.exp_add, ← Real.exp_add]
    have h1 := Real.add_one_le_exp (t + -u)
    have h2 := Real.add_one_le_exp (-t + u)
    linarith
  have hAB : A * B ≤ Real.exp (2 * s) := by
    have e1 : ∫ y, Real.exp (X y - ∫ z, X z ∂κ) ∂κ = A * Real.exp (-∫ z, X z ∂κ) := by
      simp only [sub_eq_add_neg, Real.exp_add, integral_mul_const]; rfl
    have e2 : ∫ y, Real.exp (-X y - ∫ z, -X z ∂κ) ∂κ = B * Real.exp (∫ z, X z ∂κ) := by
      simp only [integral_neg, sub_neg_eq_add, Real.exp_add, integral_mul_const]; rfl
    rw [e1] at hs1
    rw [e2] at hs2
    have h3 := mul_le_mul hs1 hs2 (by positivity) (Real.exp_pos _).le
    have h4 : A * Real.exp (-∫ z, X z ∂κ) * (B * Real.exp (∫ z, X z ∂κ)) = A * B := by
      rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h4, ← Real.exp_add] at h3
    exact h3.trans_eq (congrArg _ (by ring))
  -- the inner and the outer integral
  have s1 : ∀ t : ℝ, (Real.exp t * b + Real.exp (-t) * a) / 2 - 1 ≤ R * ((Real.exp t * B + Real.exp (-t) * A) / 2 - 1) := fun t => by
    have := tl (fun u => hcosh t (X u)) (integral_comb hn hp _ _).1
    rwa [(integral_comb (tr hn) (tr hp) _ _).2, (integral_comb hn hp _ _).2] at this
  have s2 : a * b - 1 ≤ R ^ 2 * (A * B - 1) := by
    have h5 := integral_mono (integral_comb (tr hp) (tr hn) b a).1 ((tr (integral_comb hp hn B A).1).const_mul R) fun y => by
      have := s1 (X y)
      simp only
      linarith
    have h6 : ∀ y, 0 ≤ (B * Real.exp (X y) + A * Real.exp (-X y)) / 2 - 1 := fun y => by
      have : 0 ≤ ∫ u, ((Real.exp (X y) * Real.exp (-X u) + Real.exp (-X y) * Real.exp (X u)) / 2 - 1) ∂κ :=
        integral_nonneg fun u => hcosh (X y) (X u)
      rw [(integral_comb hn hp _ _).2] at this
      linarith
    have h7 := tl h6 (integral_comb hp hn B A).1
    rw [integral_const_mul, (integral_comb (tr hp) (tr hn) _ _).2] at h5
    rw [(integral_comb hp hn _ _).2] at h7
    have h9 := h5.trans (mul_le_mul_of_nonneg_left h7 hR0.le)
    change (b * a + a * b) / 2 - 1 ≤ R * (R * ((B * A + A * B) / 2 - 1)) at h9
    nlinarith
  -- Jensen's inequality
  have s3 : Real.exp (-∫ z, X z ∂μ) ≤ b := by
    have := convexOn_exp.map_integral_le (μ := μ) (f := fun y => -X y) Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
      (tr h1).neg (tr hn)
    rwa [integral_neg] at this
  have e4 : ∫ y, Real.exp (X y - ∫ z, X z ∂μ) ∂μ = a * Real.exp (-∫ z, X z ∂μ) := by
    simp only [sub_eq_add_neg, Real.exp_add, integral_mul_const]; rfl
  have ha : 0 ≤ a := by positivity
  have s4 : 1 + R ^ 2 * (Real.exp (2 * s) - 1) ≤ Real.exp (2 * R ^ 2 * s) := by
    have hR2 : 1 ≤ R ^ 2 := by nlinarith
    have h10 := one_add_mul_self_le_rpow_one_add (s := Real.exp (2 * s) - 1) (by linarith [Real.exp_pos (2 * s)]) hR2
    rw [add_sub_cancel, ← Real.exp_mul] at h10
    exact h10.trans_eq (congrArg _ (by ring))
  rw [e4]
  calc a * Real.exp (-∫ z, X z ∂μ) ≤ a * b := mul_le_mul_of_nonneg_left s3 ha
    _ ≤ 1 + R ^ 2 * (Real.exp (2 * s) - 1) := by nlinarith [mul_le_mul_of_nonneg_left hAB (sq_nonneg R)]
    _ ≤ _ := s4

/-- the second potential agrees almost everywhere with a convex function if the second marginal charges all open sets of positive measure -/
theorem exists_convexOn_of_ac (h : IsDualPair ε q ν f g) (hν : (volume : Measure V) ≪ ν.meas) :
    ∃ g' : V → ℝ, ConvexOn ℝ univ g' ∧ g =ᵐ[ν.meas] g' := by
  have hε := ε.2
  have hf := h.measurable_left
  have : NeZero q.meas := ⟨IsProbabilityMeasure.ne_zero _⟩
  have hcomb (y z x : V) (a b : ℝ) (hab : a + b = 1) : (⟪a • y + b • z, x⟫ - f x) / ε.1 =
      a * ((⟪y, x⟫ - f x) / ε.1) + b * ((⟪z, x⟫ - f x) / ε.1) := by
    obtain rfl : a = 1 - b := by linarith
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hmeas (y : V) : Measurable fun x => (⟪y, x⟫ - f x) / ε.1 := by fun_prop
  have hall : {y | Integrable (fun x => Real.exp ((⟪y, x⟫ - f x) / ε.1)) q.meas} = univ := by
    refine eq_univ_of_convex_of_ae_mem ?_ (hν.ae_le (h.swap.ae_exp_eq.mono fun y hy => hy.1))
    intro y hy z hz a b ha hb hab
    simp only [mem_ofPred_eq, hcomb y z _ a b hab]
    exact (integrable_exp_convex_comb (hmeas y) (hmeas z) hy hz ha hb hab).1
  have hint (y : V) : Integrable (fun x => Real.exp ((⟪y, x⟫ - f x) / ε.1)) q.meas := by
    have := mem_univ y; rwa [← hall] at this
  refine ⟨fun y => ε.1 * Real.log (∫ x, Real.exp ((⟪y, x⟫ - f x) / ε.1) ∂q.meas),
    ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩, ?_⟩
  · have h1 := (integrable_exp_convex_comb (hmeas y) (hmeas z) (hint y) (hint z) ha hb hab).2
    simp only [hcomb y z _ a b hab, smul_eq_mul]
    nlinarith
  · filter_upwards [h.swap.ae_exp_eq] with y hy
    rw [hy.2, Real.log_exp]
    field_simp

/-- tilting preserves the bounds on a density -/
theorem tilted_withDensity_le {μ : Measure V} [IsProbabilityMeasure μ] {c φ : V → ℝ} (hc : Measurable c) (hφ : Measurable φ) {l M : ℝ}
    (hl : 0 < l) (h : ∀ x, l ≤ c x ∧ c x ≤ M) (hi : Integrable (fun x => Real.exp (φ x)) μ) :
    IsProbabilityMeasure ((μ.withDensity fun x => ENNReal.ofReal (c x)).tilted φ) ∧
      (μ.withDensity fun x => ENNReal.ofReal (c x)).tilted φ ≤ ENNReal.ofReal (M / l) • μ.tilted φ := by
  have hc0 : ∀ x, 0 < c x := fun x => hl.trans_le (h x).1
  have hcM : ∀ x, ‖c x‖ ≤ M := fun x => by rw [Real.norm_of_nonneg (hc0 x).le]; exact (h x).2
  have i1 : Integrable (fun x => c x * Real.exp (φ x)) μ := hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hcM)
  have i2 : Integrable (fun x => Real.exp (φ x)) (μ.withDensity fun x => ENNReal.ofReal (c x)) :=
    (integrable_withDensity_ofReal_iff hc fun x => (hc0 x).le).2 i1
  have hne : NeZero (μ.withDensity fun x => ENNReal.ofReal (c x)) := ⟨fun h0 => by
    have h1 := withDensity_absolutelyContinuous' (μ := μ) (f := fun x => ENNReal.ofReal (c x)) (by fun_prop)
      (ae_of_all _ fun x => by simp [hc0 x])
    rw [h0] at h1
    exact IsProbabilityMeasure.ne_zero μ (Measure.absolutelyContinuous_zero_iff.1 h1)⟩
  refine ⟨isProbabilityMeasure_tilted i2, ?_⟩
  have hZ : 0 < ∫ x, Real.exp (φ x) ∂μ := integral_exp_pos hi
  have hZ' : l * ∫ x, Real.exp (φ x) ∂μ ≤ ∫ x, Real.exp (φ x) ∂(μ.withDensity fun x => ENNReal.ofReal (c x)) := by
    rw [integral_withDensity_ofReal hc fun x => (hc0 x).le, ← integral_const_mul]
    exact integral_mono (hi.const_mul _) i1 fun x => mul_le_mul_of_nonneg_right (h x).1 (Real.exp_pos _).le
  rw [Measure.tilted, Measure.tilted, ← withDensity_smul _ (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  have hM : 0 < M := (hc0 x).trans_le (h x).2
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (hc0 x).le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlZ := mul_pos hl hZ
  calc c x * (Real.exp (φ x) / _) ≤ M * (Real.exp (φ x) / (l * ∫ x, Real.exp (φ x) ∂μ)) := by
        refine mul_le_mul (h x).2 (div_le_div_of_nonneg_left (Real.exp_pos _).le hlZ hZ') (by positivity) hM.le
    _ = _ := by field_simp

/-- **conditional laws for a second marginal with bounded density** -/
theorem hasSubgaussianRows_of_density (hm : 0 < m) (hp : IsStronglyLogConcave m p) {c : V → ℝ} (hc : Measurable c) {l M : ℝ}
    (hl : 0 < l) (h : ∀ x, l ≤ c x ∧ c x ≤ M) (hν : ν.meas = p.meas.withDensity fun x => ENNReal.ofReal (c x)) :
    HasSubgaussianRows ε ν (m / (2 * (M / l) ^ 2)) := by
  intro q f g hd x
  have hlM : l ≤ M := (h 0).1.trans (h 0).2
  have hR : 1 ≤ M / l := (one_le_div hl).2 hlM
  have hac : p.meas ≪ ν.meas := by
    rw [hν]
    exact withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x => by simp [hl.trans_le (h x).1])
  obtain ⟨g', hg', hgg'⟩ := exists_convexOn_of_ac hd ((hp.volume_absolutelyContinuous hm).trans hac)
  rw [rowLaw_congr ε ν (g' := g') (a := 0) (by simpa using hgg') x]
  obtain ⟨W, hW, e⟩ := SGF.exists_rowLaw_eq_tilted_neg hp hm ε hg' x
  have hP : IsProbabilityMeasure (rowLaw ε p g' x) := by rw [e]; exact isProbabilityMeasure_tilted_neg hW hm
  have hgc : Continuous g' := by simpa using hg'.continuousOn isOpen_univ
  have hφ : Measurable fun y => (⟪x, y⟫ - g' y) / ε.1 := by have := hgc.measurable; fun_prop
  have hi : Integrable (fun y => Real.exp ((⟪x, y⟫ - g' y) / ε.1)) p.meas := by
    by_contra hni
    have h0 : rowLaw ε p g' x = 0 := tilted_of_not_integrable hni
    exact IsProbabilityMeasure.ne_zero (rowLaw ε p g' x) h0
  obtain ⟨hP', hle⟩ := tilted_withDensity_le hc hφ hl h hi
  have hν' : rowLaw ε ν g' x = (p.meas.withDensity fun x => ENNReal.ofReal (c x)).tilted fun y => (⟪x, y⟫ - g' y) / ε.1 := by rw [rowLaw, hν]
  rw [hν']
  change _ ≤ ENNReal.ofReal (M / l) • rowLaw ε p g' x at hle
  set μ := (p.meas.withDensity fun x => ENNReal.ofReal (c x)).tilted fun y => (⟪x, y⟫ - g' y) / ε.1
  have tr {E : Type} [NormedAddCommGroup E] {F : V → E} (hF : Integrable F (rowLaw ε p g' x)) : Integrable F μ :=
    (hF.smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  have hid : Integrable (fun y : V => y) (rowLaw ε p g' x) := by
    rw [e]; exact (memLp_id_tilted_neg hW hm).integrable (by norm_num)
  have hexp : ∀ v : V, Integrable (fun y => Real.exp ⟪v, y⟫) (rowLaw ε p g' x) := fun v => by
    have h1 := Port.StrongConvexOn.integrable_exp_mul_sq_norm_gibbsMeasure hW (c := m / 4) (by linarith)
    rw [Port.gibbsMeasure_def, ← e] at h1
    refine (h1.const_mul (Real.exp (‖v‖ ^ 2 / m))).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
    have h2 := real_inner_le_norm v y
    have h4 : 0 ≤ (‖v‖ - m / 2 * ‖y‖) ^ 2 / m := by positivity
    have : ‖v‖ ^ 2 / m + m / 4 * ‖y‖ ^ 2 - ‖v‖ * ‖y‖ = (‖v‖ - m / 2 * ‖y‖) ^ 2 / m := by field_simp; ring
    linarith
  refine ⟨hP', tr hid, fun v b => ⟨?_, ?_⟩⟩
  · refine ((tr (hexp v)).mul_const (Real.exp (-⟪v, b⟫))).congr (ae_of_all _ fun y => ?_)
    simp only [← Real.exp_add]
    rw [inner_sub_right, sub_eq_add_neg]
  · have c1 : ∀ w : V, ∫ y, Real.exp (⟪w, y⟫ - ∫ z, ⟪w, z⟫ ∂(rowLaw ε p g' x)) ∂(rowLaw ε p g' x) ≤ Real.exp (‖w‖ ^ 2 / (2 * m)) := fun w => by
      rw [e]; exact integral_exp_inner_sub_tilted_neg_le hW hm w
    have c2 := c1 (-v)
    simp only [inner_neg_left, norm_neg] at c2
    have hn := hexp (-v)
    simp only [inner_neg_left] at hn
    refine (integral_exp_sub_mean_le hR hle (hid.const_inner v) (hexp v) hn (c1 v) c2).trans_eq (congrArg _ ?_)
    have : M / l ≠ 0 := by positivity
    field_simp

end SGF.Lin

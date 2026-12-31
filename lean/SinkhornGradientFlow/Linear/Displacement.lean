module
public import SinkhornGradientFlow.Linear.ShortFlow
public import SinkhornGradientFlow.Linear.WeightedPlan
public import SinkhornGradientFlow.Linear.Diagonal
public import TauCeti.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.MeasureTheory.Function.Jacobian
public import SinkhornGradientFlow.Linear.LpTools
public import SinkhornGradientFlow.Flow.Realize
public import SinkhornGradientFlow.Functional.StronglyLogConcave

/-! # Displaced laws and laws with nearby densities

The law of `G + δ H(G)`, `G ∼ p`, has the density `1 + δ f_H` to first order, with `f_H = -p⁻¹ div(p H)`. Quantitatively, its distance from
a law with density `1 + δ h + O(δ²)` is at most a constant times `|δ| ‖h - f_H‖` up to `O(δ²)`. The proof pulls back by the flow of `H` and
applies the transport inequality of `p`. Support for Theorem 2.5. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {p : PTwo V} {m L : ℝ} {U : V → ℝ} {H : V → V}

/-- the transport inequality in terms of the density -/
theorem dist_le_of_density (hm : 0 < m) (hp : IsStronglyLogConcave m p) {κ : V → ℝ} {l M : ℝ} (hκ : IsWeight l M κ) {r : PTwo V}
    (hr : r.meas = p.meas.withDensity fun x => ENNReal.ofReal (κ x)) {A : ℝ} (hA : ∫ x, (κ x - 1) ^ 2 ∂p.meas ≤ A) :
    dist r p ≤ √(2 / m * A) := by
  have hi : Integrable κ p.meas := (hκ.memLp (p := p)).integrable (by norm_num)
  have hM : 0 ≤ M := (hκ.pos 0).le.trans (hκ.2.2 0).2
  have h1 : InformationTheory.klDiv r.meas p.meas ≠ ⊤ := by
    refine klDiv_ne_top_of_le_smul (c := M.toNNReal) ?_
    rw [hr]
    change _ ≤ ENNReal.ofReal M • p.meas
    rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hκ.2.2 x).2)
  refine Real.le_sqrt_of_sq_le ((hp.dist_sq_le hm h1).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hA) (by positivity)))
  rw [hr, Measure.toReal_klDiv_withDensity_ofReal (ae_of_all _ fun x => (hκ.pos x).le) hi]
  have hb : ∀ x, ‖(κ x - 1) ^ 2‖ ≤ (M + 1) ^ 2 := fun x => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hκ.norm_le x) (by simp))) 2
  refine integral_mono_of_nonneg (ae_of_all _ fun x => InformationTheory.klFun_nonneg (hκ.pos x).le)
    (Integrable.of_bound ((hκ.2.1.sub continuous_const).pow 2).aestronglyMeasurable _ (ae_of_all _ hb)) (ae_of_all _ fun x => TauCeti.klFun_le_sq_sub_one (hκ.pos x).le)

/-- product of two first-order expansions -/
theorem abs_expansion_le {δ h h' s J ϱ C₀ C₁ K S W : ℝ} (hδ : |δ| ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hs : |s| ≤ S) (hh : |h| ≤ W)
    (hhh : |h' - h| ≤ K * |δ|) (hK : 0 ≤ K) (hJ : |J + δ * s| ≤ C₀ * δ ^ 2) (hJ1 : (S + C₀) * |δ| ≤ 1) (hϱ : |ϱ - 1 - δ * h'| ≤ C₁ * δ ^ 2) :
    |ϱ * Real.exp J - 1 - δ * (h - s)| ≤ (3 * (C₁ + K) + (1 + W) * (C₀ + (S + C₀) ^ 2) + W * S) * δ ^ 2 := by
  have hS : 0 ≤ S := (abs_nonneg _).trans hs
  have hW : 0 ≤ W := (abs_nonneg _).trans hh
  have hsq : δ ^ 2 ≤ |δ| := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
  have hsq0 := sq_nonneg δ
  have b1 : |δ * s| ≤ S * |δ| := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have b2 : |J| ≤ (S + C₀) * |δ| := by
    have : J = (J + δ * s) - δ * s := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    nlinarith
  have b3 := Real.abs_exp_sub_one_sub_id_le (b2.trans hJ1)
  have b4 : J ^ 2 ≤ (S + C₀) ^ 2 * δ ^ 2 := by
    rw [← sq_abs J, ← sq_abs δ, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
  have b5 : |Real.exp J - 1 + δ * s| ≤ (C₀ + (S + C₀) ^ 2) * δ ^ 2 := by
    have : Real.exp J - 1 + δ * s = (Real.exp J - 1 - J) + (J + δ * s) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    linarith
  have b6 : |ϱ - 1 - δ * h| ≤ (C₁ + K) * δ ^ 2 := by
    have : ϱ - 1 - δ * h = (ϱ - 1 - δ * h') + δ * (h' - h) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have h1 : |δ * (h' - h)| ≤ K * δ ^ 2 := by
      rw [abs_mul, ← sq_abs δ]; nlinarith [mul_le_mul_of_nonneg_left hhh (abs_nonneg δ)]
    linarith
  have b7 : Real.exp J ≤ 3 := by
    have := (Real.exp_le_exp.2 ((le_abs_self J).trans (b2.trans hJ1))).trans Real.exp_one_lt_d9.le
    linarith
  have b8 : |δ * h| ≤ W := by
    rw [abs_mul]; nlinarith [abs_nonneg h, abs_nonneg δ]
  have e : ϱ * Real.exp J - 1 - δ * (h - s) = (ϱ - 1 - δ * h) * Real.exp J + (1 + δ * h) * (Real.exp J - 1 + δ * s) - δ ^ 2 * (h * s) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have c1 : |(ϱ - 1 - δ * h) * Real.exp J| ≤ 3 * (C₁ + K) * δ ^ 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos J)]
    have h0 : 0 ≤ (C₁ + K) * δ ^ 2 := by positivity
    calc _ ≤ (C₁ + K) * δ ^ 2 * 3 := mul_le_mul b6 b7 (Real.exp_pos _).le h0
      _ = _ := by ring
  have c2 : |(1 + δ * h) * (Real.exp J - 1 + δ * s)| ≤ (1 + W) * (C₀ + (S + C₀) ^ 2) * δ ^ 2 := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) b5 (abs_nonneg _) (by positivity)
    rw [abs_one]; linarith
  have c3 : |δ ^ 2 * (h * s)| ≤ W * S * δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hsq0, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hh hs (abs_nonneg _) hW) hsq0
  have := abs_add_le ((ϱ - 1 - δ * h) * Real.exp J) ((1 + δ * h) * (Real.exp J - 1 + δ * s))
  linarith

/-- the law pulled back by a diffeomorphism -/
theorem exists_pullback (hU : IsPotential m L p U) {Φ : V → V} (h1 : ContDiff ℝ 1 Φ) (h2 : Function.Bijective Φ) {J : V → ℝ} (h3 : Continuous J)
    (h4 : ∀ x, |J x| ≤ 1) (h5 : ∀ x, Real.exp (-U (Φ x)) * (fderiv ℝ Φ x).det = Real.exp (-U x) * Real.exp (J x)) {ϱ : V → ℝ}
    (hϱ : IsWeight (1 / 2) 2 ϱ) {q : PTwo V} (hq : q.meas = p.meas.withDensity fun x => ENNReal.ofReal (ϱ x)) :
    IsWeight (1 / 2 * Real.exp (-1)) (2 * Real.exp 1) (fun x => ϱ (Φ x) * Real.exp (J x)) ∧
      ∃ r : PTwo V, r.meas = p.meas.withDensity (fun x => ENNReal.ofReal (ϱ (Φ x) * Real.exp (J x))) ∧ r.meas.map Φ = q.meas := by
  have cΦ := h1.continuous
  have cU := hU.continuous
  have cϱ := hϱ.2.1
  have wκ : IsWeight (1 / 2 * Real.exp (-1)) (2 * Real.exp 1) fun x => ϱ (Φ x) * Real.exp (J x) := by
    refine ⟨by positivity, (hϱ.2.1.comp cΦ).mul (Real.continuous_exp.comp h3), fun x => ⟨?_, ?_⟩⟩
    · exact mul_le_mul (hϱ.2.2 _).1 (Real.exp_le_exp.2 (abs_le.1 (h4 x)).1) (Real.exp_pos _).le (hϱ.pos _).le
    · exact mul_le_mul (hϱ.2.2 _).2 (Real.exp_le_exp.2 (abs_le.1 (h4 x)).2) (Real.exp_pos _).le (by norm_num)
  have hmap : (p.meas.withDensity fun x => ENNReal.ofReal (ϱ (Φ x) * Real.exp (J x))).map Φ = q.meas := by
    rw [hq, hU.meas_eq, ← withDensity_mul _ (by fun_prop) (by fun_prop), ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    refine Differentiable.map_withDensity_eq_withDensity volume (h1.differentiable one_ne_zero) h2 fun x => ?_
    have hdet : 0 < (fderiv ℝ Φ x).det := by
      have : 0 < Real.exp (-U (Φ x)) * (fderiv ℝ Φ x).det := by rw [h5]; positivity
      exact pos_of_mul_pos_right this (Real.exp_pos _).le
    simp only [Pi.mul_apply]
    rw [abs_of_pos hdet, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hdet.le]
    congr 1
    calc Real.exp (-U x) * (ϱ (Φ x) * Real.exp (J x)) = Real.exp (-U x) * Real.exp (J x) * ϱ (Φ x) := by ring
      _ = _ := by rw [← h5]; ring
  have hmass : ∫ x, ϱ (Φ x) * Real.exp (J x) ∂p.meas = 1 := by
    have h1 : (p.meas.withDensity fun x => ENNReal.ofReal (ϱ (Φ x) * Real.exp (J x))) univ = 1 := by
      have := measure_univ (μ := q.meas)
      rwa [← hmap, Measure.map_apply cΦ.measurable .univ, preimage_univ] at this
    rw [withDensity_apply _ .univ, setLIntegral_univ] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (wκ.pos x).le) wκ.2.1.aestronglyMeasurable, h1, ENNReal.toReal_one]
  obtain ⟨r, hr⟩ := exists_law wκ hmass
  exact ⟨wκ, r, hr, hr ▸ hmap⟩

/-- the transport inequality for a density with a first-order expansion -/
theorem dist_le_of_expansion (hm : 0 < m) (hp : IsStronglyLogConcave m p) {κ : V → ℝ} {l M : ℝ} (hκ : IsWeight l M κ) {r : PTwo V}
    (hr : r.meas = p.meas.withDensity fun x => ENNReal.ofReal (κ x)) {k : V → ℝ} (hk : Integrable (fun x => k x ^ 2) p.meas) {δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, |κ x - 1 - δ * k x| ≤ C * δ ^ 2) : dist r p ≤ 2 / √m * (|δ| * √(∫ x, k x ^ 2 ∂p.meas) + C * δ ^ 2) := by
  have hN0 : 0 ≤ ∫ x, k x ^ 2 ∂p.meas := integral_nonneg fun x => sq_nonneg _
  have h1 : ∫ x, (κ x - 1) ^ 2 ∂p.meas ≤ 2 * δ ^ 2 * ∫ x, k x ^ 2 ∂p.meas + 2 * (C * δ ^ 2) ^ 2 := by
    have : ∫ x, (2 * δ ^ 2 * k x ^ 2 + 2 * (C * δ ^ 2) ^ 2) ∂p.meas = 2 * δ ^ 2 * (∫ x, k x ^ 2 ∂p.meas) + 2 * (C * δ ^ 2) ^ 2 := by
      rw [integral_add (hk.const_mul _) (integrable_const _), integral_const_mul]; simp
    rw [← this]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ((hk.const_mul _).add (integrable_const _)) (ae_of_all _ fun x => ?_)
    have h2 := sq_le_sq' (abs_le.1 (h x)).1 (abs_le.1 (h x)).2
    simp only
    nlinarith [sq_nonneg ((κ x - 1 - δ * k x) - δ * k x)]
  generalize ∫ x, k x ^ 2 ∂p.meas = N at *
  refine (dist_le_of_density hm hp hκ hr h1).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have h3 : (2 / √m * (|δ| * √N + C * δ ^ 2)) ^ 2 = 4 / m * (|δ| * √N + C * δ ^ 2) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hm.le]; norm_num
  rw [h3]
  have h4 : (|δ| * √N) ^ 2 = δ ^ 2 * N := by rw [mul_pow, sq_abs, Real.sq_sqrt hN0]
  have h5 : 0 ≤ (|δ| * √N) * (C * δ ^ 2) := by positivity
  have : 2 / m * (2 * δ ^ 2 * N + 2 * (C * δ ^ 2) ^ 2) = 4 / m * ((|δ| * √N) ^ 2 + (C * δ ^ 2) ^ 2) := by rw [h4]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- the displaced variable and the image under the flow -/
theorem dist_displaced_le {Φ : V → V} (cΦ : Continuous Φ) (cH : Continuous H) {K₁ : ℝ≥0} (hK₁ : LipschitzWith K₁ H) {M C₀ δ : ℝ} (hC₀ : 0 ≤ C₀)
    (hM : ∀ x, ‖H x‖ ≤ M) (hδ : K₁ * |δ| ≤ 1) (h3 : ∀ x, ‖Φ x - x - δ • H x‖ ≤ C₀ * δ ^ 2) {r q : PTwo V} (hr : r.meas.map Φ = q.meas)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G X : Lp V 2 P) (hG : lawOf G = p)
    (hX : X =ᵐ[P] (fun w => G w + δ • H (G w))) : dist (lawOf X) q ≤ C₀ * δ ^ 2 + 2 * dist r p := by
  obtain ⟨π, hP, R, G₂, -, -, -, hR, hG₂, hd⟩ := exists_isCoupling_norm_eq_dist r p
  have m1 : MemLp (fun w => G₂ w + δ • H (G₂ w)) 2 π :=
    (Lp.memLp G₂).add ((MemLp.of_bound (cH.comp_aestronglyMeasurable (Lp.aestronglyMeasurable G₂)) M (ae_of_all _ fun w => hM _)).const_smul δ)
  have hΦx : ∀ x, ‖Φ x - x‖ ≤ C₀ * δ ^ 2 + |δ| * M := fun x => by
    have : Φ x - x = (Φ x - x - δ • H x) + δ • H x := by abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add (h3 x) ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
  have m2 : MemLp (fun w => Φ (R w)) 2 π := by
    have h1 : MemLp (fun w => (Φ (R w) - R w) + R w) 2 π :=
      (MemLp.of_bound ((cΦ.sub continuous_id).comp_aestronglyMeasurable (Lp.aestronglyMeasurable R)) _ (ae_of_all _ fun w => hΦx _)).add (Lp.memLp R)
    simpa using h1
  have l1 : lawOf (m1.toLp _) = lawOf X := by
    refine PTwo.ext_meas ?_
    have cF : Measurable fun x => x + δ • H x := by have := cH.measurable; fun_prop
    have h1 := lawOf_toLp_comp (F := fun x => x + δ • H x) cF G₂ m1
    rw [h1, hG₂, lawOf_meas, Measure.map_congr hX, ← hG, lawOf_meas, Measure.map_map cF (Lp.stronglyMeasurable G).measurable]
    rfl
  have l2 : lawOf (m2.toLp _) = q := by
    refine PTwo.ext_meas ?_
    rw [lawOf_toLp_comp cΦ.measurable R m2, hR, hr]
  rw [← l1, ← l2, ← hd]
  refine (dist_lawOf_le _ _).trans (norm_le_add_of_ae (by positivity) (by norm_num) ?_)
  filter_upwards [Lp.coeFn_sub (m1.toLp _) (m2.toLp _), m1.coeFn_toLp, m2.coeFn_toLp, Lp.coeFn_sub R G₂] with w w1 w2 w3 w4
  rw [w1, Pi.sub_apply, w2, w3, w4, Pi.sub_apply]
  have e : G₂ w + δ • H (G₂ w) - Φ (R w) = -(Φ (R w) - R w - δ • H (R w)) - (R w - G₂ w) - δ • (H (R w) - H (G₂ w)) := by
    rw [smul_sub]; abel
  rw [e]
  have h1 : ‖δ • (H (R w) - H (G₂ w))‖ ≤ ‖R w - G₂ w‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm]
    calc |δ| * dist (H (R w)) (H (G₂ w)) ≤ |δ| * (K₁ * dist (R w) (G₂ w)) := mul_le_mul_of_nonneg_left (hK₁.dist_le_mul _ _) (abs_nonneg _)
      _ = (K₁ * |δ|) * dist (R w) (G₂ w) := by ring
      _ ≤ 1 * dist (R w) (G₂ w) := mul_le_mul_of_nonneg_right hδ dist_nonneg
      _ = _ := one_mul _
  have h2 := h3 (R w)
  have h5 := norm_sub_le (-(Φ (R w) - R w - δ • H (R w)) - (R w - G₂ w)) (δ • (H (R w) - H (G₂ w)))
  have h4 := norm_sub_le (-(Φ (R w) - R w - δ • H (R w))) (R w - G₂ w)
  rw [norm_neg] at h4
  linarith

/-- **distance of the displaced law from a law with a given first-order density** -/
theorem exists_dist_displaced_le (hm : 0 < m) (hU : IsPotential m L p U) (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) {h : V → ℝ} {K : ℝ≥0}
    (hh : LipschitzWith K h) {W : ℝ} (hW : ∀ x, |h x| ≤ W) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C ≥ 0, ∃ δ₁ > 0, ∀ δ : ℝ, |δ| ≤ δ₁ → ∀ (ϱ : V → ℝ) (q : PTwo V), IsWeight (1 / 2) 2 ϱ → (∀ x, |ϱ x - 1 - δ * h x| ≤ C₁ * δ ^ 2) →
      q.meas = p.meas.withDensity (fun x => ENNReal.ofReal (ϱ x)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G X : Lp V 2 P), lawOf G = p →
        X =ᵐ[P] (fun w => G w + δ • H (G w)) →
        dist (lawOf X) q ≤ 4 / √m * |δ| * √(∫ x, (h x - score U H x) ^ 2 ∂p.meas) + C * δ ^ 2 := by
  obtain ⟨Φ, C₀, hC₀, hΦ⟩ := exists_shortFlow hU.contDiff hH hc
  obtain ⟨K₁, hK₁⟩ := hH.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hH.continuous
  have hsc := (contDiff_score hU.contDiff hH).continuous
  obtain ⟨S, hS⟩ := (hasCompactSupport_score U hc).exists_bound_of_continuous hsc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0)
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hK10 : 0 ≤ (K₁ : ℝ) := K₁.coe_nonneg
  set C₂ := 3 * (C₁ + K * (M + C₀)) + (1 + W) * (C₀ + (S + C₀) ^ 2) + W * S with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₀ + 4 / √m * C₂, by positivity, min 1 (min (S + C₀ + 1)⁻¹ (K₁ + 1 : ℝ)⁻¹), by positivity, fun δ hδ ϱ q hϱ hϱ1 hq Ω _ P _ G X hG hX => ?_⟩
  have d1 : |δ| ≤ 1 := hδ.trans (min_le_left _ _)
  have small : ∀ {a : ℝ}, 0 ≤ a → |δ| ≤ (a + 1)⁻¹ → a * |δ| ≤ 1 := fun {a} ha h1 => by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a + 1)
    rw [mul_inv_cancel₀ (by positivity)] at this
    nlinarith [abs_nonneg δ]
  have d2 : (S + C₀) * |δ| ≤ 1 := small (by positivity) (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have d3 : K₁ * |δ| ≤ 1 := small hK10 (hδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsq : δ ^ 2 ≤ |δ| := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
  obtain ⟨p1, p2, p3, J, p4, p5, p6⟩ := hΦ δ
  have hsx : ∀ x, |δ * score U H x| ≤ S * |δ| := fun x => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hS x) (abs_nonneg _)
  have hΦx : ∀ x, ‖Φ δ x - x‖ ≤ (M + C₀) * |δ| := fun x => by
    have : Φ δ x - x = (Φ δ x - x - δ • H x) + δ • H x := by abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖δ • H x‖ ≤ M * |δ| := by rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
    nlinarith [p3 x]
  have hκ1 : ∀ x, |ϱ (Φ δ x) * Real.exp (J x) - 1 - δ * (h x - score U H x)| ≤ C₂ * δ ^ 2 := fun x => by
    refine abs_expansion_le d1 hC₀ hC₁ (hS x) (hW x) (h' := h (Φ δ x)) ?_ (by positivity) (p5 x) d2 (hϱ1 _)
    have := hh.dist_le_mul (Φ δ x) x
    rw [Real.dist_eq, dist_eq_norm] at this
    exact this.trans ((mul_le_mul_of_nonneg_left (hΦx x) hK0).trans_eq (by ring))
  have hJ1 : ∀ x, |J x| ≤ 1 := fun x => by
    have e : J x = (J x + δ * score U H x) - δ * score U H x := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    nlinarith [p5 x, hsx x]
  obtain ⟨wκ, r, hr, hrq⟩ := exists_pullback hU p1 p2 p4 hJ1 p6 hϱ hq
  have hi2 : Integrable (fun x => (h x - score U H x) ^ 2) p.meas := by
    refine Integrable.of_bound ((hh.continuous.sub hsc).pow 2).aestronglyMeasurable ((W + S) ^ 2) (ae_of_all _ fun x => ?_)
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hW x) (hS x))) 2
  have h1 := dist_le_of_expansion hm hU.isStronglyLogConcave wκ hr hi2 hC₂0 hκ1
  refine (dist_displaced_le p1.continuous hH.continuous hK₁ hC₀ hM d3 p3 hrq G X hG hX).trans ?_
  have : 2 * dist r p ≤ 4 / √m * |δ| * √(∫ x, (h x - score U H x) ^ 2 ∂p.meas) + 4 / √m * C₂ * δ ^ 2 :=
    (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  linarith

end SGF.Lin

module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Slow.MakeRun
import SinkhornGradientFlow.Slow.Targets
import SinkhornGradientFlow.Flow.VelocityLaw
public import SinkhornGradientFlow.Nested.PicardLabels
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness

/-! # Local existence for the perturbed equation in `L^∞` (l. 17592–17621, row N374)

For fixed `t` the field is bounded and Lipschitz in the supremum norm on the ball of radius `3L`: in the position by compactness of the
laws carried by a ball, in the law by the expansion of Lemma C.2. The rest is the iteration of `Nested/PicardLabels`. -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

section field
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the velocity is Lipschitz on a ball, uniformly over the laws carried by that ball -/
theorem lipschitz_field (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (R : ℝ) : ∃ K : ℝ≥0, ∀ q : PTwo V, (∀ᵐ x ∂q.meas, ‖x‖ ≤ R) →
    LipschitzOnWith K (velocity ε q p) (Metric.closedBall 0 R) := by
  have hS : IsCompact (closure {q : PTwo V | ∀ᵐ x ∂q.meas, ‖x‖ ≤ R}) := by
    refine (WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le (p := 2) ENNReal.ofNat_ne_top (0 : V)).2
      fun η _ => ⟨(R + 1).toNNReal, fun μ hμ => ?_⟩
    have h0 : ((μ : ProbabilityMeasure V) : Measure V) {y : V | (R + 1).toNNReal ≤ nnDist (0 : V) y} = 0 := by
      refine measure_mono_null (fun y hy => ?_) (show ((μ : ProbabilityMeasure V) : Measure V) {x : V | ¬ ‖x‖ ≤ R} = 0 from ae_iff.1 hμ)
      have h1 : R + 1 ≤ (nnDist (0 : V) y : ℝ) := Real.toNNReal_le_iff_le_coe.1 hy
      rw [coe_nnDist, dist_zero_left] at h1
      simp only [mem_ofPred_eq, not_le]; linarith
    rw [setLIntegral_measure_zero _ _ h0]; exact zero_le
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_velocity (T := PTwo V) (ε := fun _ => ε) (q := id) continuous_const continuous_id hp hS R
  exact ⟨K, fun q hq => hK q (subset_closure hq)⟩

/-- the velocity satisfies the hypotheses of the iteration as soon as it is Lipschitz in the law -/
theorem isField_velocity (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) (R M : ℝ)
    (hM : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Lp V 2 P), (∀ᵐ w ∂P, ‖X w‖ ≤ R) → (∀ᵐ w ∂P, ‖Y w‖ ≤ R) →
      ∀ x, ‖x‖ ≤ R → ‖velocity ε (lawOf X) p x - velocity ε (lawOf Y) p x‖ ≤ M * ‖X - Y‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P], PicardLabels.IsField P (fun q => velocity ε q p) R K := by
  obtain ⟨K₁, K10, h1⟩ := bounded_field ε hp R
  obtain ⟨K₂, h2⟩ := lipschitz_field ε hp R
  have hK : 0 ≤ K₁ + K₂ + |M| := by positivity
  refine ⟨K₁ + K₂ + |M|, hK, fun Ω _ P _ => ⟨?_, fun q hq x hx => (h1 q hq x hx).trans (by linarith [K₂.2, abs_nonneg M]), ?_⟩⟩
  · exact continuous_uncurry_velocity (T := PTwo V) (ε := fun _ => ε) (q := id) continuous_const continuous_id hp
  intro Y Y' q q' mY mY' hq hq' bY bY' r hr x x' hx hx'
  have m1 := PicardLabels.memLp_of_bound mY bY
  have m2 := PicardLabels.memLp_of_bound mY' bY'
  have e1 : q = lawOf (m1.toLp Y) := PTwo.ext_meas (by rw [lawOf_meas, hq]; exact (Measure.map_congr m1.coeFn_toLp).symm)
  have e2 : q' = lawOf (m2.toLp Y') := PTwo.ext_meas (by rw [lawOf_meas, hq']; exact (Measure.map_congr m2.coeFn_toLp).symm)
  have r0 : 0 ≤ r := by
    obtain ⟨w, hw⟩ := hr.exists
    exact (norm_nonneg _).trans hw
  have n1 : ‖m1.toLp Y - m2.toLp Y'‖ ≤ r := by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal r0 ((eLpNorm_le_of_ae_bound (mY.sub mY').aestronglyMeasurable hr).trans (by simp))
  have s1 : ‖velocity ε q p x - velocity ε q p x'‖ ≤ K₂ * ‖x - x'‖ := by
    have := (h2 q (PicardLabels.ae_law mY bY hq)).dist_le_mul x (by simpa using hx) x' (by simpa using hx')
    rwa [dist_eq_norm, dist_eq_norm] at this
  have s2 : ‖velocity ε q p x' - velocity ε q' p x'‖ ≤ |M| * r := by
    have := hM Ω P (m1.toLp Y) (m2.toLp Y') (by filter_upwards [m1.coeFn_toLp, bY] with w h h'; rw [h]; exact h') (by filter_upwards [m2.coeFn_toLp, bY'] with w h h'; rw [h]; exact h') x' hx'
    rw [e1, e2]
    exact this.trans (mul_le_mul (le_abs_self M) n1 (norm_nonneg _) (abs_nonneg _))
  have n2 := norm_nonneg (x - x')
  calc ‖velocity ε q p x - velocity ε q' p x'‖ = ‖(velocity ε q p x - velocity ε q p x') + (velocity ε q p x' - velocity ε q' p x')‖ := by rw [sub_add_sub_cancel]
    _ ≤ K₂ * ‖x - x'‖ + |M| * r := (norm_add_le _ _).trans (add_le_add s1 s2)
    _ ≤ _ := by nlinarith [mul_nonneg K10 n2, mul_nonneg K10 r0, mul_nonneg (abs_nonneg M) n2, mul_nonneg K₂.2 r0]

/-- the length of the interval -/
theorem exists_length {K E L : ℝ} (K0 : 0 ≤ K) (E0 : 0 ≤ E) (L0 : 0 < L) : ∃ a : ℝ, 0 < a ∧ 5 / 2 * L + (K + E) * a ≤ 3 * L ∧ K * a ≤ 1 / 4 := by
  have den : 0 < 4 * (K + E) + 1 := by positivity
  have m0 : 0 < min 1 L := lt_min one_pos L0
  have m1 := min_le_left 1 L
  have m2 := min_le_right 1 L
  refine ⟨min 1 L / (4 * (K + E) + 1), div_pos m0 den, ?_, ?_⟩
  · have h1 : (K + E) * (min 1 L / (4 * (K + E) + 1)) ≤ 1 / 4 * min 1 L := by
      rw [← mul_div_assoc, div_le_iff₀ den]; nlinarith
    linarith
  · rw [← mul_div_assoc, div_le_iff₀ den]; nlinarith

end field

namespace Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

variable (D) in
/-- **l. 17602–17621**: for fixed `t` the field is bounded and Lipschitz in the supremum norm on the ball of radius `3L`, and the
perturbed equation in physical time has exactly one solution there, on an interval whose length depends on `t` only -/
theorem local_existence {Ccut : ℝ} (hCcut : 0 < Ccut) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ ε : Coeff, ε.1 = t⁻¹ →
    ∃ Ct a : ℝ, 0 < a ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
      (∀ (X X' : Ω → Jt J e e') (q q' : PTwo (Jt J e e')), Measurable X → Measurable X' → q.meas = P.map X → q'.meas = P.map X' →
        (∀ᵐ w ∂P, ‖X w‖ ≤ 3 * D.L Ccut t) → (∀ᵐ w ∂P, ‖X' w‖ ≤ 3 * D.L Ccut t) →
          (∀ᵐ w ∂P, ‖velocity ε q (D.p t) (X w)‖ ≤ Ct) ∧ ∀ r, (∀ᵐ w ∂P, ‖X w - X' w‖ ≤ r) →
            ∀ᵐ w ∂P, ‖velocity ε q (D.p t) (X w) - velocity ε q' (D.p t) (X' w)‖ ≤ Ct * r) ∧
      ∀ (X₀ : Ω → Jt J e e') (err : ℝ → Ω → Jt J e e'), Measurable X₀ → Measurable (Function.uncurry err) →
        (∀ᵐ w ∂P, ‖X₀ w‖ ≤ 5 / 2 * D.L Ccut t) → (∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖err u w‖ ≤ t ^ 50) →
        let Sol : (ℝ → Ω → Jt J e e') → Prop := fun X => Measurable (Function.uncurry X) ∧
          (∀ u ∈ Icc 0 a, ∀ᵐ w ∂P, ‖X u w‖ ≤ 3 * D.L Ccut t) ∧ ∃ q : ℝ → PTwo (Jt J e e'),
            (∀ u ∈ Icc 0 a, (q u).meas = P.map (X u)) ∧ ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a,
              IntervalIntegrable (fun u => velocity ε (q u) (D.p t) (X u w) + err u w) volume 0 u ∧
              X u w = X₀ w + ∫ u' in (0 : ℝ)..u, (velocity ε (q u') (D.p t) (X u' w) + err u' w)
        (∃ X, Sol X) ∧ ∀ X X', Sol X → Sol X' → ∀ᵐ w ∂P, ∀ u ∈ Icc 0 a, X u w = X' u w := by
  obtain ⟨a₁, C₁, a₁0, -, hexp⟩ := D.exp_moments
  obtain ⟨N, t₁, t10, H⟩ := exists_velocity_sub_le (Bx J e e' ⊕ Unit) (3 * Ccut) a₁ C₁ a₁0
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < t₁ ∧ t ≤ 1 ∧ 1 ≤ 3 * Ccut * √(Real.log (1 / t)) := by
    have h1 : Tendsto (fun t : ℝ => √(Real.log (1 / t))) (𝓝[>] 0) atTop := by
      simp only [one_div]
      exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds t10), eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds one_pos),
      (h1.const_mul_atTop (by positivity : 0 < 3 * Ccut)).eventually_ge_atTop 1] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨t₀, t00, h0⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  refine ⟨t₀, t00, fun t ht ht₁ ε hε => ?_⟩
  obtain ⟨s1, s2, s3⟩ := h0 ht
  have eL : 3 * D.L Ccut t = 3 * Ccut * √(Real.log (1 / t)) := by change 3 * (Ccut * _) = _; ring
  have htD : t ∈ Ioo 0 D.t₁ := ⟨ht.1, ht₁⟩
  obtain ⟨K, K0, hF⟩ := isField_velocity ε (D.gaussian_target htD) (3 * D.L Ccut t) (N * (1 + 3 * D.L Ccut t) ^ N) fun Ω _ P _ X Y hX hY x hx =>
    H t ht.1 s1 s2 _ eL (eL ▸ s3) ε hε (D.p t) (hexp t htD).2.2.2.gaussianMomentLE Ω P X Y hX hY x hx
  have L0 : 0 < D.L Ccut t := by linarith
  have p50 : 0 ≤ t ^ 50 := pow_nonneg ht.1.le _
  obtain ⟨a, a0, k1, k2⟩ := exists_length K0 p50 L0
  refine ⟨2 * K, a, a0, fun Ω _ P _ => ⟨fun X X' q q' mX mX' hq hq' bX bX' => ⟨?_, fun r hr => ?_⟩, ?_⟩⟩
  · filter_upwards [bX] with w hw
    exact ((hF Ω P).2.1 q (PicardLabels.ae_law mX bX hq) _ hw).trans (by linarith)
  · filter_upwards [bX, bX', hr] with w h1 h2 h3
    refine ((hF Ω P).2.2 X X' q q' mX mX' hq hq' bX bX' r hr _ _ h1 h2).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h3 K0]
  · intro X₀ err m₀ me h₀ he Sol
    have e1 : Sol = PicardLabels.Sol P (fun q => velocity ε q (D.p t)) X₀ err (3 * D.L Ccut t) a := rfl
    rw [e1]
    exact ⟨PicardLabels.exists_sol (E := t ^ 50) (R₀ := 5 / 2 * D.L Ccut t) (hF Ω P) K0 p50 a0.le me he m₀ h₀ k1 k2, fun X X' hX hX' => PicardLabels.unique (hF Ω P) K0 k2 hX hX'⟩

end Data

end SGF.SlowText

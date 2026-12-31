module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Plans.Step
import SinkhornGradientFlow.Flow.IterExpMoments
import SinkhornGradientFlow.Flow.IterMoments
import SinkhornGradientFlow.Flow.ConditionalMeanL2
import SinkhornGradientFlow.Strict.MomentCompact
import SinkhornGradientFlow.Terminal.Limit
import SinkhornGradientFlow.Plans.MeansConverge
import SinkhornGradientFlow.Strict.Closeness
import SinkhornGradientFlow.Plans.Moments

/-! # The update is continuous on classes with a common Gaussian moment

Manuscript, lines 12086–12104 and 12293–12300: convergence of the maps and of the outputs of one update, compactness of the classes with a Gaussian
moment bound, and the uniform closeness of the cross means. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.IterationText

theorem isCompact_gaussianMoment {c : ℝ} (hc : 0 < c) (C : ℝ) :
    IsCompact {q : PTwo ℝ | GaussianMomentLE c C q.meas} := by
  exact isCompact_gaussianSet (V := ℝ) hc ENNReal.ofReal_ne_top

/-- moments of one update, for every real step -/
theorem eLpNorm_step_le (ε : Coeff) (q ν : PTwo ℝ) (h : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (fun x : ℝ => x) r (step ε ν h q).meas ≤ eLpNorm (fun x : ℝ => x) r q.meas +
      ENNReal.ofReal |h| * (eLpNorm (fun x : ℝ => x) r ν.meas + eLpNorm (fun x : ℝ => x) r q.meas) := by
  have mv := (memLp_velocity ε q ν).aestronglyMeasurable
  have mT : AEMeasurable (fun x => x + h • velocity ε q ν x) q.meas := (aestronglyMeasurable_id.add (mv.const_smul h)).aemeasurable
  rw [step_meas, eLpNorm_map_measure (g := fun x : ℝ => x) aestronglyMeasurable_id mT]
  refine (eLpNorm_add_le hr).trans (add_le_add le_rfl ?_)
  change eLpNorm (h • velocity ε q ν) r q.meas ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
  gcongr
  exact (eLpNorm_sub_le hr).trans (add_le_add (eLpNorm_condMean_le ε q ν hr) (eLpNorm_condMean_le ε q q hr))

/-- two updates of one law with different steps -/
theorem edist_step_step_le (ε : Coeff) (q ν : PTwo ℝ) (h h' : ℝ) :
    edist (step ε ν h q) (step ε ν h' q) ≤ ENNReal.ofReal |h - h'| * (eLpNorm (fun x : ℝ => x) 2 ν.meas + eLpNorm (fun x : ℝ => x) 2 q.meas) := by
  have mv := (memLp_velocity ε q ν).aestronglyMeasurable
  have mT : ∀ h : ℝ, AEMeasurable (fun x => x + h • velocity ε q ν x) q.meas := fun h => (aestronglyMeasurable_id.add (mv.const_smul h)).aemeasurable
  have hc : TauCeti.IsCoupling (q.meas.map fun x => (x + h • velocity ε q ν x, x + h' • velocity ε q ν x)) (step ε ν h q).meas (step ε ν h' q).meas := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst_map_prodMk₀ (mT h), step_meas]
      exact mT h'
    · rw [Measure.snd_map_prodMk₀ (mT h), step_meas]
      exact mT h'
  rw [WassersteinSpace.edist_def]
  refine (wassersteinEDist_le hc 2).trans ?_
  rw [eLpNorm_map_measure (by fun_prop) ((mT h).prodMk (mT h'))]
  have e : eLpNorm ((fun z : ℝ × ℝ => edist z.1 z.2) ∘ fun x => (x + h • velocity ε q ν x, x + h' • velocity ε q ν x)) 2 q.meas =
      eLpNorm (fun x => (h - h') • velocity ε q ν x) 2 q.meas := by
    refine eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop) (ae_of_all _ fun x => ?_)
    simp only [Function.comp, eNorm_eq_self, eDist_eq_eNorm_sub]
    congr 1; rw [sub_smul]; abel
  rw [e]
  change eLpNorm ((h - h') • velocity ε q ν) 2 q.meas ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs]
  gcongr
  exact (eLpNorm_sub_le one_le_two).trans (add_le_add (eLpNorm_condMean_le ε q ν one_le_two) (eLpNorm_condMean_le ε q q one_le_two))

/-- a common bound of the moments of order `j` over a class with a Gaussian moment bound -/
theorem eLpNorm_le_of_gaussianMoment {a : ℝ} (ha : 0 < a) (C : ℝ) {j : ℝ} (hj : 2 ≤ j) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q : PTwo ℝ, GaussianMomentLE a C q.meas →
    eLpNorm (fun x : ℝ => x) (ENNReal.ofReal j) q.meas ≤ ENNReal.ofReal B := by
  refine ⟨√(j / (2 * a)) * √(max C 1), by positivity, fun q hq => ?_⟩
  refine eLpNorm_le_of_exp_sq (by fun_prop) ha (le_max_right _ _) ?_ hj
  refine le_trans (le_of_eq ?_) (hq.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  simp only [Real.norm_eq_abs, sq_abs]

/-- the laws of the updates converge in `W₂` when the laws, the targets and the steps converge -/
theorem tendsto_step (ε : Coeff) {q ν : PTwo ℝ} {qi νi : ℕ → PTwo ℝ} {h : ℝ} {hi : ℕ → ℝ} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hq : Tendsto qi atTop (𝓝 q)) (hν : Tendsto νi atTop (𝓝 ν)) (hh : Tendsto hi atTop (𝓝 h))
    (b : ∀ i, eLpNorm (fun x : ℝ => x) 2 (νi i).meas + eLpNorm (fun x : ℝ => x) 2 (qi i).meas ≤ B) :
    Tendsto (fun i => step ε (νi i) (hi i) (qi i)) atTop (𝓝 (step ε ν h q)) := by
  have c := ((continuous_step (V := ℝ) ε h).tendsto (ν, q)).comp (hν.prodMk_nhds hq)
  rw [tendsto_iff_edist_tendsto_0] at c ⊢
  have d : Tendsto (fun i => ENNReal.ofReal |hi i - h| * B) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => |hi i - h|) atTop (𝓝 0) := by simpa using (hh.sub_const h).abs
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (.inr hB) (b := B)
    simpa using h2
  have s := d.add c
  rw [add_zero] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s (fun _ => zero_le) fun i => ?_
  refine (edist_triangle _ (step ε (νi i) h (qi i)) _).trans (add_le_add ((edist_step_step_le ε _ _ _ _).trans ?_) le_rfl)
  gcongr
  exact b i

theorem update_tendsto (ε : Coeff) {q ν : PTwo ℝ} {qi νi : ℕ → PTwo ℝ} {h : ℝ} {hi : ℕ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hq : Tendsto (fun i => (qi i : ProbabilityMeasure ℝ)) atTop (𝓝 q))
    (hν : Tendsto (fun i => (νi i : ProbabilityMeasure ℝ)) atTop (𝓝 ν))
    (hC : ∀ i, GaussianMomentLE a C (qi i).meas ∧ GaussianMomentLE a C (νi i).meas)
    (hh : Tendsto hi atTop (𝓝 h)) (h01 : h ∈ Icc (0 : ℝ) 1) :
    TendstoLocallyUniformly (fun i x => x + hi i * velocity ε (qi i) (νi i) x) (fun x => x + h * velocity ε q ν x) atTop ∧
    (∀ (f : ℝ → ℝ) (K R : ℝ), Continuous f → (∀ x, |f x| ≤ K) → 0 < R → ∀ η > 0, ∀ᶠ i in atTop,
      |∫ x, f x ∂(step ε (νi i) (hi i) (qi i)).meas - ∫ x, f x ∂(step ε ν h q).meas| ≤
        2 * K * q.meas.real {x : ℝ | R ≤ |x|} + η) ∧
    (∃ C₄ : ℝ, ∀ i, ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(step ε (νi i) (hi i) (qi i)).meas ≤ ENNReal.ofReal C₄) ∧
    Tendsto (fun i => step ε (νi i) (hi i) (qi i)) atTop (𝓝 (step ε ν h q)) := by
  have _ := h01
  have hq2 : Tendsto qi atTop (𝓝 q) := tendsto_of_weak_of_gaussian hq ⟨a, ha, C.toNNReal, fun i => (hC i).1⟩
  have hν2 : Tendsto νi atTop (𝓝 ν) := tendsto_of_weak_of_gaussian hν ⟨a, ha, C.toNNReal, fun i => (hC i).2⟩
  have hνC : GaussianMomentLE a C ν.meas :=
    (isCompact_gaussianMoment ha C).isClosed.mem_of_tendsto hν2 (Eventually.of_forall fun i => (hC i).2)
  have hG : HasGaussianMoment ν.meas := hasGaussianMoment_of_lintegral_le ha ENNReal.ofReal_ne_top hνC
  obtain ⟨B, hB, b⟩ := eLpNorm_le_of_gaussianMoment ha C (le_refl (2 : ℝ))
  obtain ⟨B₄, hB₄, b₄⟩ := eLpNorm_le_of_gaussianMoment ha C (by norm_num : (2 : ℝ) ≤ 4)
  have e2 : ENNReal.ofReal 2 = 2 := by norm_num
  have e4 : ENNReal.ofReal 4 = 4 := by norm_num
  rw [e2] at b
  rw [e4] at b₄
  have T := tendsto_step ε (B := ENNReal.ofReal B + ENNReal.ofReal B) (by simp) hq2 hν2 hh fun i => add_le_add (b _ (hC i).2) (b _ (hC i).1)
  refine ⟨?_, fun f K R hf hK hR η hη => ?_, ?_, T⟩
  · have cv : Continuous (velocity ε q ν) := by
      have h1 := (analyticOnNhd_condMean ε (q := q) (.inl hG)).continuousOn
      have h2 := (analyticOnNhd_condMean ε (q := q) (ν := q) (.inr rfl)).continuousOn
      exact (continuousOn_univ.1 h1).sub (continuousOn_univ.1 h2)
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro x
    have h1 := (tendsto_deriv_velocity_prod (ε := ε) hq2 hν2 hG ha ENNReal.ofReal_ne_top (fun i => (hC i).2) x).1
    have h2 : Tendsto (fun z : ℕ × ℝ => z.2 + hi z.1 * velocity ε (qi z.1) (νi z.1) z.2) (atTop ×ˢ 𝓝 x) (𝓝 (x + h * velocity ε q ν x)) :=
      tendsto_snd.add ((hh.comp tendsto_fst).mul h1)
    have h3 : Tendsto (fun z : ℕ × ℝ => z.2 + h * velocity ε q ν z.2) (atTop ×ˢ 𝓝 x) (𝓝 (x + h * velocity ε q ν x)) :=
      ((continuous_id.add (cv.const_mul h)).tendsto x).comp tendsto_snd
    exact (h3.prodMk_nhds h2).mono_right (nhds_le_uniformity _)
  · have K0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    have hw := ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := ℝ)).tendsto _).comp T
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hw (BoundedContinuousFunction.ofNormedAddCommGroup f hf K hK)
    have h2 := (tendsto_iff_dist_tendsto_zero.1 h1).eventually (gt_mem_nhds hη)
    filter_upwards [h2] with i hi
    rw [Real.dist_eq] at hi
    have : 0 ≤ 2 * K * q.meas.real {x : ℝ | R ≤ |x|} := by positivity
    exact (le_of_lt hi).trans (by linarith)
  · obtain ⟨H, hH⟩ := (hh.abs).bddAbove_range
    have hH' : ∀ i, |hi i| ≤ H := fun i => hH ⟨i, rfl⟩
    have H0 : 0 ≤ H := (abs_nonneg _).trans (hH' 0)
    refine ⟨(B₄ + H * (B₄ + B₄)) ^ 4, fun i => ?_⟩
    have h1 : eLpNorm (fun x : ℝ => x) 4 (step ε (νi i) (hi i) (qi i)).meas ≤ ENNReal.ofReal (B₄ + H * (B₄ + B₄)) := by
      refine (eLpNorm_step_le ε (qi i) (νi i) (hi i) (by norm_num)).trans ?_
      rw [ENNReal.ofReal_add hB₄ (by positivity), ENNReal.ofReal_mul H0, ENNReal.ofReal_add hB₄ hB₄]
      gcongr
      · exact b₄ _ (hC i).1
      · exact hH' i
      · exact b₄ _ (hC i).2
      · exact b₄ _ (hC i).1
    rw [ENNReal.ofReal_pow (by positivity)]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ zero_le h1 4)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (by fun_prop)]
    have : (4 : ℝ≥0∞).toReal = (4 : ℕ) := by norm_num
    rw [this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    rw [one_div, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_natCast, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, Even.pow_abs (by decide)]

theorem cross_mean_uniform {c : ℝ} (hc : 0 < c) (C R η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ q ν P : PTwo ℝ,
    GaussianMomentLE c C q.meas → GaussianMomentLE c C ν.meas → GaussianMomentLE c C P.meas →
    wassersteinEDist 4 ν.meas P.meas ≤ ENNReal.ofReal δ → ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      |condMean unitCoeff q ν x - condMean unitCoeff q P x| +
        |deriv (condMean unitCoeff q ν) y - deriv (condMean unitCoeff q P) y| ≤ η := by
  by_contra! H
  choose q ν P hq hν hP hW x hx y hy hxy using fun n : ℕ => H (1 / (n + 1)) (by positivity)
  have K := isCompact_gaussianMoment hc C
  have K5 := K.prod (K.prod (K.prod ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R)))))
  obtain ⟨⟨q₀, ν₀, P₀, x₀, y₀⟩, -, φ, hφ, t⟩ := K5.tendsto_subseq (x := fun n => (q n, ν n, P n, x n, y n)) fun n => ⟨hq n, hν n, hP n, hx n, hy n⟩
  simp only [Prod.tendsto_iff, Function.comp_def] at t
  obtain ⟨tq, tν, tP, tx, ty⟩ := t
  have hw := WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := ℝ)
  have e : ν₀ = P₀ := by
    have t2 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto' (tν.dist tP) t2 fun n => ?_)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← edist_dist, WassersteinSpace.edist_def]
    exact (wassersteinEDist_mono_exponent (by norm_num) _ _).trans (hW (φ n))
  subst e
  have key {ρ : ℕ → PTwo ℝ} (hρ : ∀ n, GaussianMomentLE c C (ρ n).meas) (tρ : Tendsto (fun n => ρ (φ n)) atTop (𝓝 ν₀)) :
      Tendsto (fun n => condMean unitCoeff (q (φ n)) (ρ (φ n)) (x (φ n))) atTop (𝓝 (condMean unitCoeff q₀ ν₀ x₀)) ∧
      Tendsto (fun n => deriv (condMean unitCoeff (q (φ n)) (ρ (φ n))) (y (φ n))) atTop (𝓝 (deriv (condMean unitCoeff q₀ ν₀) y₀)) := by
    have k := tendsto_condMean_of_moment (tendsto_const_nhds (x := unitCoeff)) ((hw.tendsto _).comp tq) ((hw.tendsto _).comp tρ) hc ENNReal.ofReal_ne_top fun n => hρ (φ n)
    refine ⟨(k x₀).tendsto.comp (tendsto_id.prodMk tx), ?_⟩
    have := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp (((k y₀).tendsto_fderiv (by simp)).comp (tendsto_id.prodMk ty))
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv, id] using this
  obtain ⟨a1, a2⟩ := key hν tν
  obtain ⟨b1, b2⟩ := key hP tP
  have l := (a1.sub b1).abs.add (a2.sub b2).abs
  simp only [sub_self, abs_zero, add_zero] at l
  obtain ⟨n, hn⟩ := (l.eventually (gt_mem_nhds hη)).exists
  exact absurd hn (not_lt.2 (hxy (φ n)).le)

end SGF.IterationText

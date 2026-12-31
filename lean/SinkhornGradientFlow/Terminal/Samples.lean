module
public import SinkhornGradientFlow.Terminal.TerminalLine
import SinkhornGradientFlow.Flow.SampleLaws
import SinkhornGradientFlow.Empirical.SelfSystem
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Terminal.Order
import Mathlib.Probability.StrongLaw

/-! # The terminal laws of independent samples

Manuscript, Section 6.2, lines 8387–8405: the corollary of Theorem 2.9 for independent samples of an atomless law and of the
target, on a single event of probability one. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- independent samples of an atomless law are almost surely distinct -/
theorem ae_injective_samples {q₀ : PTwo ℝ} (h0 : ∀ x, q₀.meas {x} = 0) {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, HasLaw (ξ i) q₀.meas P)
    (hi : iIndepFun ξ P) : ∀ᵐ w ∂P, Function.Injective fun i => ξ i w := by
  have h1 : ∀ i j : ℕ, i ≠ j → ∀ᵐ w ∂P, ξ i w ≠ ξ j w := fun i j hij => by
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map (hξ i).aemeasurable (hξ j).aemeasurable).1 (hi.indepFun hij)
    rw [(hξ i).map_eq, (hξ j).map_eq] at h2
    have h3 : ∀ᵐ z ∂(q₀.meas.prod q₀.meas), z.1 ≠ z.2 := by
      have hm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
      rw [ae_iff]
      simp only [ne_eq, not_not]
      rw [Measure.measure_prod_null hm]
      refine ae_of_all _ fun x => ?_
      have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by ext y; simp [eq_comm]
      change q₀.meas (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0
      rw [this]; exact h0 x
    rw [← h2] at h3
    exact ae_of_ae_map ((hξ i).aemeasurable.prodMk (hξ j).aemeasurable) h3
  have h2 : ∀ᵐ w ∂P, ∀ i j : ℕ, i ≠ j → ξ i w ≠ ξ j w :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases hij : i = j
      · exact ae_of_all _ fun w h => absurd hij h
      · filter_upwards [h1 i j hij] with w hw _ using hw
  filter_upwards [h2] with w hw i j h
  by_contra hij
  exact hw i j hij h

/-- the empirical exponential moments converge almost surely -/
theorem ae_tendsto_exp_moment {p : PTwo ℝ} {a : ℝ} (ha : Integrable (fun y => Real.exp (a * y ^ 2)) p.meas) {ζ : ℕ → Ω → ℝ}
    (hζ : ∀ i, HasLaw (ζ i) p.meas P) (hi : iIndepFun ζ P) :
    ∀ᵐ w ∂P, Tendsto (fun M : ℕ => ∫ y, Real.exp (a * y ^ 2) ∂(empirical fun i : Fin (M + 1) => ζ i w).meas) atTop
      (𝓝 (∫ y, Real.exp (a * y ^ 2) ∂p.meas)) := by
  have hm : Measurable fun y : ℝ => Real.exp (a * y ^ 2) := by fun_prop
  have h1 := strong_law_ae_real (μ := P) (fun i w => Real.exp (a * ζ i w ^ 2))
    ((hζ 0).integrable_comp ha)
    (fun i j hij => (hi.indepFun hij).comp hm hm) fun i => (((hζ i).identDistrib (hζ 0)).comp hm)
  filter_upwards [h1] with w hw
  have h2 : ∫ w, Real.exp (a * ζ 0 w ^ 2) ∂P = ∫ y, Real.exp (a * y ^ 2) ∂p.meas :=
    (hζ 0).integral_comp hm.aestronglyMeasurable
  rw [h2] at hw
  refine (hw.comp (tendsto_add_atTop_nat 1)).congr fun M => ?_
  rw [integral_empirical, Fin.sum_univ_eq_sum_range (fun i => Real.exp (a * ζ i w ^ 2)) (M + 1), Function.comp_apply,
    div_eq_inv_mul]

/-- **independent samples**: almost surely the initial positions are distinct, the hypotheses of Theorem 2.9 hold, and the
terminal laws converge to `p` as `min(N,M) → ∞`, uniformly in the step; the same in continuous time -/
theorem terminal_line_samples (ε : Coeff) {m L : ℝ} (hm : 0 < m) {p q₀ : PTwo ℝ} (hp : p ∈ targetClass 2 m L)
    (h0 : ∀ x, q₀.meas {x} = 0) {ξ ζ : ℕ → Ω → ℝ} (hs : IsSampling P q₀ p ξ ζ) :
    ∀ᵐ w ∂P, (∀ N : ℕ, Function.Injective fun i : Fin N => ξ i w) ∧
      Tendsto (fun M : ℕ => empirical fun i : Fin (M + 1) => ζ i w) atTop (𝓝 p) ∧
      (∃ a > 0, Integrable (fun y => Real.exp (a * y ^ 2)) p.meas ∧
        Tendsto (fun M : ℕ => ∫ y, Real.exp (a * y ^ 2) ∂(empirical fun i : Fin (M + 1) => ζ i w).meas) atTop
          (𝓝 (∫ y, Real.exp (a * y ^ 2) ∂p.meas))) ∧
      (∀ (N M : ℕ) [NeZero N] [NeZero M] (h : ℝ), 0 < h → h < (descentConst N)⁻¹ →
        ∃ y, Tendsto (fun k => (particleStep ε (empirical fun i : Fin M => ζ i w) h)^[k] fun i : Fin N => ξ i w) atTop (𝓝 y)) ∧
      (∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ min N M → ∀ (h : ℝ) (y : Fin N → ℝ), 0 < h →
        h < (descentConst N)⁻¹ →
        Tendsto (fun k => (particleStep ε (empirical fun i : Fin M => ζ i w) h)^[k] fun i : Fin N => ξ i w) atTop (𝓝 y) →
        dist (empirical y) p ≤ δ) ∧
      (∀ (N M : ℕ) [NeZero N] [NeZero M], ∃ (x : ℝ → Fin N → ℝ) (y : Fin N → ℝ), x 0 = (fun i : Fin N => ξ i w) ∧
        (∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (empirical fun i : Fin M => ζ i w) (x t i)) (Ici 0) t) ∧
        Tendsto x atTop (𝓝 y)) ∧
      ∀ δ > 0, ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ min N M → ∀ (x : ℝ → Fin N → ℝ) (y : Fin N → ℝ),
        x 0 = (fun i : Fin N => ξ i w) →
        (∀ t ≥ 0, HasDerivWithinAt x (fun i => velocity ε (empirical (x t)) (empirical fun i : Fin M => ζ i w) (x t i)) (Ici 0) t) →
        Tendsto x atTop (𝓝 y) → dist (empirical y) p ≤ δ := by
  obtain ⟨U, hU, hge, hle, hpU⟩ := id hp
  obtain ⟨a, ha, hi⟩ : HasGaussianMoment p.meas := IsStronglyLogConcave.hasGaussianMoment (m := m) hm ⟨U, hU, hge, hpU⟩
  simp only [Real.norm_eq_abs, sq_abs] at hi
  filter_upwards [ae_injective_samples h0 hs.hasLaw_init hs.iIndep_init,
    ae_forall_exists_dist_empirical_le hs.hasLaw_target hs.iIndep_target,
    ae_tendsto_exp_moment hi hs.hasLaw_target hs.iIndep_target] with w h1 h2 h3
  have hinj : ∀ N : ℕ, Function.Injective fun i : Fin N => ξ i w := fun N => h1.comp Fin.val_injective
  set pM : ℕ → PTwo ℝ := fun M => empirical fun i : Fin (M + 1) => ζ i w with hpM
  have hlim : Tendsto pM atTop (𝓝 p) := Metric.tendsto_atTop.2 fun δ hδ => by
    obtain ⟨n₀, h4⟩ := h2 (δ / 2) (half_pos hδ)
    exact ⟨n₀, fun M hM => (h4 (M + 1) (by omega)).trans_lt (half_lt_self hδ)⟩
  have hfin : ∀ M, (pM M).meas.support.Finite := fun M => by
    simp only [hpM, support_empirical]; exact finite_range _
  have hmom : ∃ a > 0, ∃ C : ℝ, ∀ M, Integrable (fun y => Real.exp (a * y ^ 2)) (pM M).meas ∧
      ∫ y, Real.exp (a * y ^ 2) ∂(pM M).meas ≤ C := by
    obtain ⟨C, hC⟩ := h3.bddAbove_range
    refine ⟨a, ha, C, fun M => ⟨?_, hC (mem_range_self M)⟩⟩
    obtain ⟨D, hD⟩ := (hfin M).isCompact.exists_bound_of_continuousOn (f := fun y : ℝ => Real.exp (a * y ^ 2)) (by fun_prop)
    exact Integrable.of_bound (by fun_prop) D (Filter.mem_of_superset Measure.support_mem_ae fun x hx => hD x hx)
  obtain ⟨t1, t2, t3, t4, t5⟩ := terminal_line ε hm hp pM hfin hlim hmom
  refine ⟨hinj, hlim, ⟨a, ha, hi, h3⟩, fun N M _ _ h hh hh' => ?_, fun δ hδ => ?_, fun N M _ _ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
    exact t1 N M _ h (hinj N) hh hh'
  · obtain ⟨n₀, h4⟩ := t2 δ hδ
    refine ⟨n₀ + 1, fun N M _ _ hNM h y hh hh' hy => ?_⟩
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
    have h5 := le_min_iff.1 hNM
    exact h4 N M (by omega) (by omega) _ y h (hinj N) hh hh' hy
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
    obtain ⟨x, hx0, hx⟩ := t3 N M _ (hinj N)
    obtain ⟨y, hy⟩ := t4 N M x (hx0 ▸ hinj N) hx
    exact ⟨x, y, hx0, hx, hy⟩
  · obtain ⟨n₀, h4⟩ := t5 δ hδ
    refine ⟨n₀ + 1, fun N M _ _ hNM x y hx0 hx hy => ?_⟩
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
    have h5 := le_min_iff.1 hNM
    exact h4 N M (by omega) (by omega) x y (hx0 ▸ hinj N) hx hy

end SGF

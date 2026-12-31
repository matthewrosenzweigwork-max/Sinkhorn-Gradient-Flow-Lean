module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Strict.EntropyGrowth
import SinkhornGradientFlow.Strict.BoundedRatio
import SinkhornGradientFlow.Strict.BallTarget
import SinkhornGradientFlow.Strict.BallInvariance

/-! # Corollary 5.4, a counterexample on a ball; manuscript l. 6068–6177 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem ball_counterexample [Nontrivial V] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L) {ps : PTwo V}
    (hps : ps ∈ targetClass ⊤ m L) {n : ℕ} {z : Fin n → V} {a : Weights n} {κ : ℝ}
    (hs : IsStrictEquilibrium ε ps z a.1 (discrete a z) κ) :
    ∃ R > 0, ∃ pR q₀ : PTwo V, pR.meas = ps.meas[|Metric.closedBall 0 R] ∧
      (∃ ρ : V → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ HasCompactSupport ρ ∧
        tsupport ρ ⊆ Metric.ball 0 R ∧ q₀.meas = volume.withDensity fun x => ENNReal.ofReal (ρ x)) ∧
      (∃ q, IsFlow (fun _ => ε) pR q ∧ q 0 = q₀) ∧
      (∀ q q', IsFlow (fun _ => ε) pR q → IsFlow (fun _ => ε) pR q' → q 0 = q₀ → q' 0 = q₀ → EqOn q q' (Ici 0)) ∧
      ∃ K : Set V, IsCompact K ∧ K ⊆ Metric.ball 0 R ∧ pR.meas K < 1 / 2 ∧
        ∀ q, IsFlow (fun _ => ε) pR q → q 0 = q₀ → ∀ t ≥ 0, (q t).meas K = 1 := by
  have hL : 0 < L := hm.trans hmL
  have hpl := isStronglyLogConcave_of_mem hps
  have hpg := hpl.hasGaussianMoment hm
  -- the radius of the balls
  obtain ⟨D, hD, hball⟩ := exists_mass_balls_le (V := V) hm hL n
  obtain ⟨Rz, hRz, hdis⟩ := exists_separation hs.injective
  obtain ⟨r, hr, hrz, hrD⟩ : ∃ r > 0, r ≤ Rz ∧ D * r ^ Module.finrank ℝ V < 1 / 4 := by
    have hd : Module.finrank ℝ V ≠ 0 := (Module.finrank_pos (R := ℝ) (M := V)).ne'
    have h1 : Tendsto (fun r : ℝ => D * r ^ Module.finrank ℝ V) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun r : ℝ => D * r ^ Module.finrank ℝ V := by fun_prop
      have h3 := h2.tendsto 0
      simp only [ne_eq, hd, not_false_eq_true, zero_pow, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h7 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ Rz := nhdsWithin_le_nhds (ge_mem_nhds hRz)
    obtain ⟨r, h4, h5, h6⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      ((h7.and self_mem_nhdsWithin))).exists
    exact ⟨r, h6, h5, h4⟩
  set K := ⋃ i, Metric.closedBall (z i) r with hK
  have hKc : IsCompact K := isCompact_iUnion fun i => isCompact_closedBall _ _
  have hpK : ps.meas.real K < 1 / 4 := (hball ps hps z r hr.le).trans_lt hrD
  -- the basin and the truncated target
  obtain ⟨b, hb, hbi⟩ := hpg
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ps ∈ gaussianSet V b M := by
    refine ⟨(∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂ps.meas).toNNReal, ?_⟩
    change ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂ps.meas ≤ _
    rw [ENNReal.coe_toNNReal hbi.lintegral_lt_top.ne]
  obtain ⟨δ, c₀, hδ, hc₀, hcr, H⟩ := exists_ball_invariance ⟨b, hb, hbi⟩ hs hs.forceBound_pos hr
    (fun i j hij => hrz.trans (hdis i j hij)) hb (2 * M)
  obtain ⟨Q, hQ⟩ := hKc.isBounded.subset_ball (0 : V)
  obtain ⟨R, ⟨pR, hpR, haeR, hdR, hgR, hhalf⟩, hRQ, hR⟩ := ((eventually_exists_ball_target hb hM hδ).and
    ((eventually_ge_atTop Q).and (eventually_gt_atTop 0))).exists
  have hKR : K ⊆ Metric.ball 0 R := hQ.trans (Metric.ball_subset_ball hRQ)
  obtain ⟨q₀, ρ, h1, h2, h3, h4, h5, h6⟩ := exists_smooth_law a z hc₀
  have hone : IsOneSided ε pR ((R ^ 2)⁻¹ * ε.1)⁻¹ := (hasSubgaussianRows_of_ae_norm_le ε hR haeR).isOneSided (by positivity)
  have hK' : 0 ≤ ((R ^ 2)⁻¹ * ε.1)⁻¹ := by have := ε.2; positivity
  refine ⟨R, hR, pR, q₀, hpR, ⟨ρ, h1, h2, h3, h4.trans (Subset.trans (iUnion_mono fun i => Metric.closedBall_subset_closedBall
    (by linarith)) hKR), h5⟩, hone.exists_isFlow hK' q₀, fun q q' hq hq' h0 h0' => hone.flow_eqOn hK' hq hq' (h0.trans h0'.symm),
    K, hKc, hKR, ?_, fun q hq h0 t ht => H pR hdR.le hgR _ hK' hone q hq (fun i => by rw [h0]; exact h6 i) t ht⟩
  -- the mass of the compact set under the truncated target
  have hB := (Metric.isClosed_closedBall (x := (0 : V)) (ε := R)).measurableSet
  have h7 : pR.meas.real K < 1 / 2 := by
    rw [hpR, measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv, inter_eq_right.2
      (hKR.trans Metric.ball_subset_closedBall), ← measureReal_def, ← measureReal_def, inv_mul_eq_div, div_lt_iff₀ (by linarith)]
    linarith
  rw [measureReal_def, ← ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)] at h7
  refine h7.trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos two_pos]; simp

end SGF

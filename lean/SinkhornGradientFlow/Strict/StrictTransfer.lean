module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Strict.TransferFlow
import SinkhornGradientFlow.Strict.SampleEvent
import SinkhornGradientFlow.Strict.AnalyticApprox

/-! # Theorem 5.2, transfer from a strict finite equilibrium; manuscript l. 5673–5727 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem strict_transfer (εs : Coeff) {ps : PTwo V} {n : ℕ} {z : Fin n → V} {a : Weights n}
    {κ : ℝ} (hs : IsStrictEquilibrium εs ps z a.1 (discrete a z) κ) (hz : ps.meas (range z) = 0)
    {hs' : ℝ} (hh : 0 < hs') (hh2 : hs' < 2 / forceBound εs ps a z) {𝒞 : Set (PTwo V)} (hps : ps ∈ 𝒞)
    (hmom : ∃ W, IsOpen W ∧ ps ∈ W ∧ ∃ b > 0, ∃ K : ℝ≥0, ∀ p ∈ W ∩ 𝒞,
      ∫⁻ y, ENNReal.ofReal (Real.exp (b * ‖y‖ ^ 2)) ∂p.meas ≤ K)
    {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ (𝒰 : Set (PTwo V)) (G : Set (ProbabilityMeasure V)) (δ : ℝ) (φ : V → ℝ) (c C : ℝ),
      IsOpen 𝒰 ∧ ps ∈ 𝒰 ∧ IsOpen G ∧ (discrete a z : ProbabilityMeasure V) ∈ G ∧ 0 < δ ∧ δ < εs.1 ∧
      IsCutoff φ ∧ 0 < c ∧ 0 < C ∧
      (∀ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G → ∀ p ∈ 𝒰 ∩ 𝒞, ∀ ε : Coeff, |ε.1 - εs.1| < δ →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs') → ∀ k, 1 - η ≤ gap φ (iterate ε p h q₀ k) p) ∧
      (∀ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G → ∀ p ∈ 𝒰 ∩ 𝒞,
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ ζ : ℕ → Ω → V),
        IsSampling P q₀ p ξ ζ → ∀ N₀ : ℕ, 1 ≤ N₀ →
        P {w | ¬ ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∃ (S : Finset (Fin N)) (grp : Fin N → Fin n),
          (1 - η) * N ≤ S.card ∧ ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ →
          ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs') → ∀ k,
            1 - η ≤ gap φ (particleLaw ε h ξ ζ N M k w) p ∧
            ∀ i ∈ S, ∀ j ∈ S, grp i = grp j →
              dist (particles ε (empirical fun l : Fin M => ζ l w) h (fun l : Fin N => ξ l w) k i)
                (particles ε (empirical fun l : Fin M => ζ l w) h (fun l : Fin N => ξ l w) k j) ≤
                C * Real.exp (-c * time h k)} ≤ ENNReal.ofReal (C / N₀)) ∧
      (∀ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G → ∀ p ∈ 𝒰 ∩ 𝒞,
        ∀ m L : ℝ, 0 < m → m < L → p ∈ targetClass ⊤ m L → ∀ ε : Coeff, |ε.1 - εs.1| < δ →
        ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, 1 - η ≤ gap φ (q t) p ∧
          ∃ x : Fin n → V, 1 - η ≤ (q t).meas.real (⋃ i, Metric.closedBall (x i) (C * Real.exp (-c * t)))) ∧
      (∃ ρ > 0, ∀ q₀ ∈ Metric.ball (discrete a z) ρ, (q₀ : ProbabilityMeasure V) ∈ G) ∧
      ∃ q₀ : PTwo V, (q₀ : ProbabilityMeasure V) ∈ G ∧ HasAnalyticDensity q₀.meas := by
  classical
  obtain ⟨W, hWo, hWp, b, hb, K, hK⟩ := hmom
  have hp : HasGaussianMoment ps.meas :=
    ⟨b, hb, (integrable_iff_lintegral_ne_top b).2 (ne_top_of_le_ne_top ENNReal.coe_ne_top (hK ps ⟨hWp, hps⟩))⟩
  have hn : NeZero n := ⟨fun h0 => by subst h0; simpa using a.2.2⟩
  obtain ⟨R, hR, hRz⟩ : ∃ R > 0, ∀ i j, i ≠ j → R ≤ ‖z i - z j‖ := by
    exact exists_separation hs.injective
  obtain ⟨r, hr, hrR, hφp⟩ := exists_radius_integral_siteCutoff_lt hz (half_pos hη) hR
  obtain ⟨δ, c, c₀, hδ, hc, hc₀, hcr, hD, H⟩ := exists_transfer_core hp hs hh hh2 hr (fun i j hij => hrR.le.trans (hRz i j hij))
    (lam := b / 4) (by positivity) (K + 1)
  set β := min δ (η / (2 * (n + 1))) with hβ
  have hβ0 : 0 < β := lt_min hδ (by positivity)
  have hβδ : β ≤ δ := min_le_left _ _
  have hnβ : n * β ≤ η / 2 := by
    have h1 : β ≤ η / (2 * (n + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  obtain ⟨C₁, hC₁, H₁⟩ := exists_sample_const_finset (V := V) (Finset.univ.image fun i => bump (z i) c₀) (half_pos hβ0)
  obtain ⟨C₂, hC₂, H₂⟩ := exists_target_const (V := V) hb K (half_pos hδ)
  have hO : IsOpen {p : PTwo V | ∫ x, siteCutoff z r x ∂p.meas < η / 2} := by
    let F : BoundedContinuousFunction V ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (siteCutoff z r) (continuous_siteCutoff z hr) 1 fun x => by
      rw [Real.norm_of_nonneg (siteCutoff_mem z r x).1]; exact (siteCutoff_mem z r x).2
    exact isOpen_lt ((ProbabilityMeasure.continuous_integral F).comp (WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)))
      continuous_const
  have hball : ∀ i, ∀ q : PTwo V, a.1 i - β ≤ ∫ x, bump (z i) c₀ x ∂q.meas →
      a.1 i - β ≤ q.meas.real (Metric.closedBall (z i) c₀) := fun i q hq =>
    hq.trans (integral_bump_le (z i) hc₀ q)
  -- the population gap
  have hpop : ∀ (ε : Coeff) (p p' : PTwo V), |ε.1 - εs.1| ≤ δ → dist p' ps ≤ δ → p' ∈ gaussianSet V (b / 4) (K + 1 : ℝ≥0) →
      ∫ x, siteCutoff z r x ∂p.meas < η / 2 → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs') → ∀ q₀ : PTwo V,
      (∀ i, a.1 i - β ≤ q₀.meas.real (Metric.closedBall (z i) c₀)) → ∀ k,
      1 - η ≤ gap (siteCutoff z r) (iterate ε p' h q₀ k) p := fun ε p p' hε hp' hg hφ h hh' q₀ hq₀ k => by
    obtain ⟨C, hC⟩ := (H ε p' hε hp' hg h hh').1 q₀ β hβδ hq₀
    have ht : 0 ≤ time h k := Finset.sum_nonneg fun j _ => (hh' j).1.le
    have he : Real.exp (-c * time h k) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h1 := le_integral_siteCutoff hr (by nlinarith : c₀ * Real.exp (-c * time h k) ≤ r) (hC k).1 (hC k).2
    rw [gap]; linarith
  have hsub : ∀ p ∈ gaussianSet V b K, p ∈ gaussianSet V (b / 4) (K + 1 : ℝ≥0) := fun p hp => by
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hp.trans ?_)
    · nlinarith [mul_nonneg hb.le (sq_nonneg ‖y‖)]
    · exact ENNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le_one)
  have hG := isOpen_siteNhd a z c₀ (β / 2)
  have hsG := discrete_mem_siteNhd a z c₀ (half_pos hβ0)
  have hev : ∃ ρ > 0, ∀ q₀ ∈ Metric.ball (discrete a z) ρ, (q₀ : ProbabilityMeasure V) ∈ siteNhd a z c₀ (β / 2) :=
    Metric.mem_nhds_iff.1 ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).continuousAt.preimage_mem_nhds
      (hG.mem_nhds hsG))
  have hεs := εs.2
  refine ⟨W ∩ Metric.ball ps (δ / 2) ∩ {p | ∫ x, siteCutoff z r x ∂p.meas < η / 2}, siteNhd a z c₀ (β / 2), min δ (εs.1 / 2),
    siteCutoff z r, c, C₁ + C₂ + 2 * c₀, (hWo.inter Metric.isOpen_ball).inter hO, ⟨⟨hWp, Metric.mem_ball_self (half_pos hδ)⟩, hφp⟩,
    hG, hsG, lt_min hδ (half_pos hεs), (min_le_right _ _).trans_lt (half_lt_self hεs), isCutoff_siteCutoff z hr, hc, by positivity,
    ?_, ?_, ?_, hev, ?_⟩
  · intro q₀ hq₀ p hp ε hε h hh' k
    have hq₀' : ∀ i, a.1 i - β ≤ ∫ x, bump (z i) c₀ x ∂q₀.meas := fun i => (by linarith : a.1 i - β ≤ a.1 i - β / 2).trans (hq₀ i).le
    exact hpop ε p p (hε.le.trans (min_le_left _ _)) ((Metric.mem_ball.1 hp.1.1.2).le.trans (half_le_self hδ.le))
      (hsub p (hK p ⟨hp.1.1.1, hp.2⟩)) hp.1.2 h hh' q₀ (fun i => hball i q₀ (hq₀' i)) k
  · intro q₀ hq₀ p hp Ω _ P _ ξ ζ hS N₀ hN₀
    have hpK : p ∈ gaussianSet V b K := hK p ⟨hp.1.1.1, hp.2⟩
    have e1 := H₁ q₀ Ω P ξ hS.hasLaw_init hS.iIndep_init N₀ hN₀
    have e2 := H₂ p hpK Ω P ζ hS.hasLaw_target hS.iIndep_target N₀ hN₀
    have hN₀' : (0 : ℝ) < N₀ := by exact_mod_cast hN₀
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add e1 e2).trans ?_))
    · intro w hw
      by_contra hcon
      rw [mem_union, not_or] at hcon
      refine hw fun N _ hN => ?_
      have hm : ∀ i, a.1 i - β ≤ (empirical fun l : Fin N => ξ l w).meas.real (Metric.closedBall (z i) c₀) := fun i => by
        refine hball i _ ?_
        have h1 : ¬ β / 2 ≤ |∫ x, bump (z i) c₀ x ∂(empirical fun l : Fin N => ξ l w).meas - ∫ x, bump (z i) c₀ x ∂q₀.meas| :=
          fun h2 => hcon.1 ⟨bump (z i) c₀, Finset.mem_image_of_mem _ (Finset.mem_univ i), N, inferInstance, hN, h2⟩
        have h3 : a.1 i - β / 2 < ∫ x, bump (z i) c₀ x ∂q₀.meas := hq₀ i
        linarith [(abs_lt.1 (not_le.1 h1)).1]
      obtain ⟨S, grp, hS1, hS2⟩ := exists_large_group hD (fun l : Fin N => ξ l w) hm
      refine ⟨S, grp, le_trans ?_ hS1, fun M _ hM ε hε h hh' k => ?_⟩
      · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
      have hM' : (empirical fun l : Fin M => ζ l w) ∈ gaussianSet V (b / 4) (K + 1 : ℝ≥0) ∧
          dist (empirical fun l : Fin M => ζ l w) p < δ / 2 := by
        by_contra h1
        exact hcon.2 ⟨M, inferInstance, hM, h1⟩
      have hε' : |ε.1 - εs.1| ≤ δ := hε.le.trans (min_le_left _ _)
      have hd : dist (empirical fun l : Fin M => ζ l w) ps ≤ δ := by
        linarith [dist_triangle (empirical fun l : Fin M => ζ l w) p ps, hM'.2, Metric.mem_ball.1 hp.1.1.2]
      refine ⟨hpop ε p _ hε' hd hM'.1 hp.1.2 h hh' _ hm k, fun i hi j hj hij => ?_⟩
      refine ((H ε _ hε' hd hM'.1 h hh').2 N _ (fun i => le_trans (by linarith) (hm i)) k (grp i) i j (hS2 i hi)
        (hij ▸ hS2 j hj)).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hN₀'.le)
  · intro q₀ hq₀ p hp m L hm _ hpm ε hε q hq hq0 t ht
    obtain ⟨U, hU1, hU2, -, hU3⟩ := hpm
    have hlc : IsStronglyLogConcave m p := ⟨U, hU1.of_le (by exact WithTop.coe_le_coe.2 le_top), hU2, hU3⟩
    have hε' : |ε.1 - εs.1| ≤ δ := hε.le.trans (min_le_left _ _)
    have hpd : dist p ps ≤ δ := (Metric.mem_ball.1 hp.1.1.2).le.trans (half_le_self hδ.le)
    have hpg := hsub p (hK p ⟨hp.1.1.1, hp.2⟩)
    subst hq0
    have hq₀' : ∀ i, a.1 i - β ≤ ∫ x, bump (z i) c₀ x ∂(q 0).meas := fun i =>
      (by linarith : a.1 i - β ≤ a.1 i - β / 2).trans (hq₀ i).le
    obtain ⟨x, hx1, hx2⟩ := hq.mass_near_centers hm hlc hh hc₀ (θ := n * β)
      (fun h hh' => (H ε p hε' hpd hpg h hh').1 (q 0) β hβδ fun i => hball i (q 0) (hq₀' i)) ht
    have he : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have he0 := Real.exp_pos (-c * t)
    refine ⟨?_, x, le_trans (by linarith) (hx2.trans (measureReal_mono (iUnion_mono fun i => Metric.closedBall_subset_closedBall ?_)
      (measure_ne_top _ _)))⟩
    · have h1 := le_integral_siteCutoff hr (by nlinarith : 2 * c₀ * Real.exp (-c * t) ≤ r) hx1 hx2
      have h2 : ∫ x, siteCutoff z r x ∂p.meas < η / 2 := hp.1.2
      rw [gap]; linarith
    · exact mul_le_mul_of_nonneg_right (by linarith) he0.le
  · obtain ⟨ρ, hρ, h1⟩ := hev
    obtain ⟨q₀, h2, h3⟩ := exists_analytic_near_discrete a z hρ
    exact ⟨q₀, h1 q₀ (Metric.mem_ball.2 h2), h3⟩

end SGF

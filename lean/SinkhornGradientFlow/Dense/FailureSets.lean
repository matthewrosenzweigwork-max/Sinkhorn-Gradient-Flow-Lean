module
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Dense.Approx
import SinkhornGradientFlow.Dense.Baire
import SinkhornGradientFlow.Dense.OpenFamily
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Strict.TargetBounds

/-! # The density assertions of Theorem 2.7

Manuscript, l. 7580–7686: the sets `𝒪_r`, their density in both topologies, the density of their intersection in both topologies, and the
residual set of targets without local convergence. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Dense

/-- a target for which arbitrarily close good balls fail is not a local limit -/
theorem not_locallyConverges {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff}
    {m L : ℝ} (hm : 0 < m) {p : PTwo V} (hp : p ∈ targetClass ⊤ m L) {a : ℝ} (ha : 0 < a)
    (h : ∀ r > 0, ∃ (B : Set (PTwo V)) (φ : V → ℝ) (hs C : ℝ) (J : Set Coeff), IsGoodBall B ∧ IsCutoff φ ∧ ε ∈ J ∧ FailsOnBall J r a B φ hs C p) :
    ¬ LocallyConverges ε p := by
  rintro ⟨r, hr, H⟩
  obtain ⟨B, φ, hs, C, J, ⟨-, q₀, hq₀, ρ, -, -, hρ⟩, ⟨hφc, ⟨K, hK⟩, hφ⟩, hεJ, hF⟩ := h r hr
  obtain ⟨h1, h2, -⟩ := hF q₀ hq₀
  obtain ⟨-, hex, -⟩ := wellposed.{0} ε hm (isStronglyLogConcave_of_mem hp)
  obtain ⟨q, hq, h0⟩ := hex q₀
  have h3 := H q hq (by rw [h0, hρ]; exact withDensity_absolutelyContinuous _ _) (by rwa [h0])
  let ψ : BoundedContinuousFunction V ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hK.continuous 1 fun x => by
    rw [Real.norm_of_nonneg (hφ x).1]; exact (hφ x).2
  have h4 : Tendsto (fun t => gap φ (q t) p) atTop (𝓝 0) := by
    have h5 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).tendsto p).comp h3) ψ
    have h6 := h5.sub_const (∫ x, φ x ∂p.meas)
    have e : (∫ x, ψ x ∂((p : ProbabilityMeasure V) : Measure V)) - ∫ x, φ x ∂p.meas = 0 := sub_self _
    rw [e] at h6
    exact h6
  obtain ⟨t, ht, ht0⟩ := ((h4.eventually (gt_mem_nhds ha)).and (eventually_ge_atTop 0)).exists
  exact absurd (h2 ε hεJ q hq h0 t ht0) (not_le.2 ht)

/-- **the density assertions of Theorem 2.7**, l. 7580–7686, with the density of the intersection of the `𝒪_{1/j}` in `W₂` and in the local smooth topology -/
theorem failure_sets : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    (∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ O : ℝ → Set (PTwo (E d)),
      (∀ r > 0, IsRelOpenDense (targetClass ⊤ m L) (O r) ∧
        (∀ p ∈ O r, ∃ (𝒰 B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C : ℝ) (J : Set Coeff),
          IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
          ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L, FailsOnBall J r (1 - η) B φ hs C p') ∧
        targetClass ⊤ m L ⊆ closure {p ∈ O r | HasAnalyticDensity p.meas} ∧
        LocallySmoothlyDense m L (O r) ∧ ∀ ps s, IsStrictPair ε m L (r / 3) ps s → ps ∈ O r) ∧
      targetClass ⊤ m L ⊆ closure (⋂ j : ℕ, O (1 / (j + 1))) ∧
      ∀ U : E d → ℝ, IsClass m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ →
        ∃ p ∈ ⋂ j : ℕ, O (1 / (j + 1)), ∃ U', IsClass m L U' ∧ HasPotential p U' ∧ Near R δ k U' U) ∧
    (∃ Z : Set (PTwo (E d)), IsGδ Z ∧ targetClass ⊤ m L ⊆ closure (targetClass ⊤ m L ∩ Z) ∧
      ∀ p ∈ targetClass ⊤ m L ∩ Z, ¬ LocallyConverges ε p) := by
  obtain ⟨D₁, hD₁⟩ := approximation
  obtain ⟨D₂, -, hD₂⟩ := exists_parameters
  refine ⟨fun a A => max (D₁ a A) (D₂ a A), fun d ε m L hm hmL hr => ?_⟩
  have happ := hD₁ d ε m L hm hmL (hr.imp_right fun h => ⟨(le_max_left _ _).trans h.1, h.2⟩)
  have hd : d ≠ 0 := (hD₂ d ε m L hm hmL (hr.imp_right fun h => ⟨(le_max_right _ _).trans h.1, h.2⟩)).1
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    infer_instance
  have part : ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ O : ℝ → Set (PTwo (E d)),
      (∀ r > 0, IsRelOpenDense (targetClass ⊤ m L) (O r) ∧
        (∀ p ∈ O r, ∃ (𝒰 B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C : ℝ) (J : Set Coeff),
          IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
          ∀ p' ∈ 𝒰 ∩ targetClass ⊤ m L, FailsOnBall J r (1 - η) B φ hs C p') ∧
        targetClass ⊤ m L ⊆ closure {p ∈ O r | HasAnalyticDensity p.meas} ∧
        LocallySmoothlyDense m L (O r) ∧ ∀ ps s, IsStrictPair ε m L (r / 3) ps s → ps ∈ O r) ∧
      targetClass ⊤ m L ⊆ closure (⋂ j : ℕ, O (1 / (j + 1))) ∧
      ∀ U : E d → ℝ, IsClass m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ →
        ∃ p ∈ ⋂ j : ℕ, O (1 / (j + 1)), ∃ U', IsClass m L U' ∧ HasPotential p U' ∧ Near R δ k U' U := by
    intro η hη hη2
    choose! ρ ρ' h1 O hO h2 h3 using fun (r : ℝ) (hr : 0 < r) => exists_open_family (V := E d) (ε := ε) hm hmL hr hη hη2
    -- analytic members near every potential
    have h4 : ∀ r > 0, ∀ U : E d → ℝ, IsClass m L U → ∀ p, HasPotential p U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → ∃ p' ∈ O r, HasAnalyticDensity p'.meas ∧ dist p' p < δ ∧
        ∃ U', IsClass m L U' ∧ HasPotential p' U' ∧ Near R δ k U' U := fun r hr U hU p hp R δ k hδ => by
      obtain ⟨p', s, U', ⟨g1, g2, g3⟩, g4, -, g5, g6, g7, g8⟩ := happ U p hU hp R (min δ (r / 3)) k (by positivity)
      exact ⟨p', h3 r hr p' s ⟨g1, g2, g3.trans_le (min_le_right _ _)⟩, g4, g5.trans_le (min_le_left _ _), U', g6, g7, g8.mono le_rfl (min_le_left _ _) le_rfl⟩
    have h5 : ∀ r > 0, targetClass ⊤ m L ⊆ closure {p ∈ O r | HasAnalyticDensity p.meas} := fun r hr p hp => by
      obtain ⟨U, hU, hpU⟩ := exists_isClass_of_mem hp
      refine Metric.mem_closure_iff.2 fun e he => ?_
      obtain ⟨p', g1, g2, g3, -⟩ := h4 r hr U hU p hpU 0 e 0 he
      exact ⟨p', ⟨g1, g2⟩, by rwa [dist_comm]⟩
    obtain ⟨g1, g2⟩ := baire_closures hm (O := fun j : ℕ => O (1 / ((j : ℝ) + 1))) (fun j => h2 _ (by positivity)) fun j U hU R δ k hδ => by
      obtain ⟨p, hp⟩ := hU.exists_law hm
      obtain ⟨p', a1, -, -, U', a2, a3, a4⟩ := h4 (1 / ((j : ℝ) + 1)) (by positivity) U hU p hp R δ k hδ
      exact ⟨p', a1, U', a2, a3, a4⟩
    refine ⟨O, fun r hr => ⟨⟨?_, h2 r hr, (h5 r hr).trans (closure_mono fun p hp => hp.1)⟩, fun p hp => ?_, h5 r hr, fun U hU1 hU2 hU3 R δ k hδ => ?_, h3 r hr⟩, g2, g1⟩
    · obtain ⟨G, -, hG⟩ := h2 r hr
      rw [hG]; exact inter_subset_left
    · rw [hO r hr] at hp
      obtain ⟨-, ps, s, hps, hd⟩ := hp
      obtain ⟨-, -, -, -, a5, φ, hs, C, J, a6, a7, a8, a9, a10, a11⟩ := h1 r hr ps s hps
      exact ⟨Metric.ball ps (ρ r ps s), Metric.ball s (ρ' r ps s), φ, hs, C, J, Metric.isOpen_ball, hd, a5, a6, a7, a8, a9, a10, a11⟩
    · obtain ⟨p, hp⟩ := (show IsClass m L U from ⟨hU1, hU2, hU3⟩).exists_law hm
      obtain ⟨p', a1, a2, -, U', a3, a4, a5⟩ := h4 r hr U ⟨hU1, hU2, hU3⟩ p hp R δ k hδ
      exact ⟨p', a1, a2, U', a4, a3.1, a5⟩
  refine ⟨part, ?_⟩
  -- the residual set
  obtain ⟨O, hO, h1, -⟩ := part (1 / 4) (by norm_num) (by norm_num)
  have hO' := fun j : ℕ => hO (1 / ((j : ℝ) + 1)) (by positivity)
  choose G hG hOG using fun j => (hO' j).1.2.1
  have e : targetClass ⊤ m L ∩ ⋂ j, G j = ⋂ j : ℕ, O (1 / ((j : ℝ) + 1)) := by
    rw [inter_iInter]; exact iInter_congr fun j => (hOG j).symm
  refine ⟨⋂ j, G j, .iInter_of_isOpen hG, by rwa [e], fun p hp => not_locallyConverges hm hp.1 (a := 1 - 1 / 4) (by norm_num) fun r hr => ?_⟩
  rw [e] at hp
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  obtain ⟨𝒰, B, φ, hs, C, J, -, a2, a3, a4, -, -, -, a5, a6⟩ := (hO' j).2.1 p (mem_iInter.1 hp j)
  exact ⟨B, φ, hs, C, J, a3, a4, a5, FailsOnBall.mono (a6 p ⟨a2, ((hO' j).1.1 (mem_iInter.1 hp j))⟩) hj.le⟩

end SGF.Dense

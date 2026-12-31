module
public import SinkhornGradientFlow.Flow.StartDefs
import SinkhornGradientFlow.Flow.NearTarget
import SinkhornGradientFlow.Flow.TestTracking
import SinkhornGradientFlow.Flow.SampleLaws
import SinkhornGradientFlow.Nested.Samples
import Mathlib.Probability.HasLawExists

/-! # The raw gap for all pairs of laws near the data

Manuscript, l. 8716–8763: the lower bound for the empirical iterations near the data holds for the samples of every pair of laws near the
data by the strong laws, and it passes to the flow by local tracking. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.StartText

section samples
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- almost surely all large samples of the target are close to it and have a bounded exponential moment -/
theorem ae_exists_good_target {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : PTwo V} {ζ : ℕ → Ω → V}
    (hζ : ∀ j, HasLaw (ζ j) p.meas P) (hi : iIndepFun ζ P) {a C₀ δ : ℝ} (ha : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas < C₀) (hδ : 0 < δ) :
    ∀ᵐ w ∂P, ∃ n₀ : ℕ, ∀ (M : ℕ) [NeZero M], n₀ ≤ M → dist (empirical fun j : Fin M => ζ j w) p ≤ δ ∧
      ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂(empirical fun j : Fin M => ζ j w).meas ≤ C₀ := by
  filter_upwards [ae_forall_exists_dist_empirical_le hζ hi, ae_tendsto_integral_exp_sq_empirical hζ hi ha] with w h1 h2
  obtain ⟨n₁, hn₁⟩ := h1 δ hδ
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (h2.eventually (Iic_mem_nhds hC))
  refine ⟨max n₁ (n₂ + 1), fun M _ hM => ⟨hn₁ M ((le_max_left _ _).trans hM), ?_⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by have := (le_max_right n₁ (n₂ + 1)).trans hM; omega⟩
  exact hn₂ n (by have := (le_max_right n₁ (n₂ + 1)).trans hM; omega)

/-- an empirical law near a given law, with a bounded exponential moment -/
theorem exists_empirical_target (p : PTwo V) {a C₀ δ : ℝ} (ha : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas)
    (hC : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas < C₀) (hδ : 0 < δ) :
    ∃ (M : ℕ) (_ : NeZero M) (y : Fin M → V), dist (empirical y) p ≤ δ ∧ ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ := by
  obtain ⟨Ω, _, P, ζ, -, hζ, hi, _⟩ := exists_iid ℕ p.meas
  obtain ⟨w, n₀, hw⟩ := (ae_exists_good_target hζ hi ha hC hδ).exists
  exact ⟨n₀ + 1, inferInstance, _, hw (n₀ + 1) n₀.le_succ⟩

/-- an empirical law near a given law -/
theorem exists_empirical_near (q : PTwo V) {δ : ℝ} (hδ : 0 < δ) : ∃ (N : ℕ) (_ : NeZero N) (x : Fin N → V), dist (empirical x) q ≤ δ := by
  obtain ⟨M, h, y, hy, -⟩ := exists_empirical_target q (a := 0) (C₀ := 2) (by simp) (by simp) hδ
  exact ⟨M, h, y, hy⟩

end samples

variable {d : ℕ}

/-- **l. 8716–8747 and 8753–8763**: (ng:rawgap) and its passage to the flow. If a test of mass at most `0.01` under `p_*` has mass at
least `0.98` along every empirical iteration close to the data, then the gap is at least `0.96` for all pairs of laws near
`(γ_σ, p_*)`: for the flow at all times, and almost surely for all large samples, all steps and all iterations -/
theorem raw_gap {ε : Coeff} {m₀ M₀ σ : ℝ} (hm : 0 < m₀) (hmM : m₀ ≤ M₀) {ps γ : PTwo (E d)} (hγ : γ.meas = scaledGaussian d σ)
    (hps : ps ∈ targetClass ⊤ m₀ M₀) {φ : E d → ℝ} (h0 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {K : ℝ≥0} (hL : LipschitzWith K φ)
    (hφ : ∫ x, φ x ∂ps.meas ≤ 0.01) (H : TestAtLeast ε ps φ m₀ σ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ 𝒱 𝒰 : Set (PTwo (E d)), IsOpen 𝒱 ∧ γ ∈ 𝒱 ∧ IsOpen 𝒰 ∧ ps ∈ 𝒰 ∧
      ∀ q₀ ∈ 𝒱, ∀ p ∈ 𝒰 ∩ targetClass ⊤ m₀ M₀, ∫ x, φ x ∂p.meas ≤ 0.02 ∧
        (∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, 0.96 ≤ gap φ (q t) p) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (ξ ζ : ℕ → Ω → E d), IsSampling P q₀ p ξ ζ → ∀ᵐ w ∂P, ∃ n₀ : ℕ,
          ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M → ∀ h : ℕ → ℝ,
          (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k, 0.96 ≤ gap φ (particleLaw ε h ξ ζ N M k w) p := by
  obtain ⟨h₀, δ₀, a₀, C₀, hh₀, hh₁, hδ₀, ha₀, ha₁, hC₀, H⟩ := H
  obtain ⟨-, N1⟩ := near_target hm hmM hps
  obtain ⟨⟨B, hB⟩, N2⟩ := N1 a₀ ha₀ ha₁
  obtain ⟨ρ₁, hρ₁, N3⟩ := N2 _ (sub_pos.2 hC₀)
  set ρ := min (min 1 ρ₁) (min (δ₀ / 4) (0.01 / (K + 1)))
  have hρ : 0 < ρ := by positivity
  refine ⟨h₀, hh₀, hh₁, Metric.ball γ (δ₀ / 4), Metric.ball ps ρ, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), Metric.isOpen_ball,
    Metric.mem_ball_self hρ, fun q₀ hq₀ p hp => ?_⟩
  obtain ⟨hpρ, hpC⟩ := hp
  rw [Metric.mem_ball] at hq₀ hpρ
  have p1 : dist p ps ≤ 1 := hpρ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have p2 : dist p ps < ρ₁ := hpρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have p3 : dist p ps < δ₀ / 4 := hpρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have p4 : dist p ps ≤ 0.01 / (K + 1) := hpρ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlc : IsStronglyLogConcave m₀ p := by
    obtain ⟨U, hU, h1, -, hpU⟩ := hpC
    exact ⟨U, hU.of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.2 le_top), h1, hpU⟩
  have hmass : ∫ x, φ x ∂p.meas ≤ 0.02 := by
    have h1 := (abs_le.1 (abs_gap_le_mul_dist hL p ps)).2
    have h2 : K * dist p ps ≤ 0.01 := by
      calc K * dist p ps ≤ (K + 1) * (0.01 / (K + 1)) := by gcongr; linarith
        _ = _ := by field_simp
    rw [gap] at h1; linarith
  have hint : Integrable (fun y => Real.exp (a₀ * ‖y‖ ^ 2)) p.meas := by
    have h1 : Integrable (fun y => Real.exp (2 * a₀ * ‖y‖ ^ 2)) p.meas :=
      (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB p hpC p1))
    refine h1.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (by nlinarith [show 0 ≤ a₀ * ‖y‖ ^ 2 by positivity])
  have hmom : ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂p.meas < C₀ := by
    have := (abs_lt.1 (N3 p hpC p2)).2; linarith
  -- the lower bound for the empirical iterations
  have key : ∀ (N M : ℕ) [NeZero N] [NeZero M] (x : Fin N → E d) (y : Fin M → E d), dist (empirical x) q₀ ≤ δ₀ / 8 →
      dist (empirical y) p ≤ δ₀ / 8 → ∫ y, Real.exp (a₀ * ‖y‖ ^ 2) ∂(empirical y).meas ≤ C₀ → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) → ∀ k,
        0.96 ≤ gap φ (iterate ε (empirical y) h (empirical x) k) p := fun N M _ _ x y hx hy hy' h hh k => by
    have h1 := H γ hγ N M x y (by linarith [dist_triangle (empirical x) q₀ γ, dist_triangle (empirical y) p ps]) hy' h hh k
    rw [gap]; linarith
  refine ⟨hmass, fun q hq hq0 t ht => ?_, fun Ω _ P _ ξ ζ hs => ?_⟩
  · refine le_of_forall_sub_le fun η hη => ?_
    suffices ∃ r : PTwo (E d), 0.96 ≤ gap φ r p ∧ |gap φ r (q t)| ≤ η by
      obtain ⟨r, h1, h2⟩ := this
      have h3 := (abs_le.1 h2).2
      rw [gap] at h1 h3 ⊢; linarith
    rcases ht.lt_or_eq' with ht0 | rfl
    · obtain ⟨C, hC, HT⟩ := test_tracking hm hlc hq ht0
      set b := η / (C * K + 1)
      have hb : 0 < b := by positivity
      set s := min (min 1 (δ₀ / 8)) (b ^ 2 / 3)
      have hs : 0 < s := by positivity
      have s1 : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have s2 : s ≤ δ₀ / 8 := (min_le_left _ _).trans (min_le_right _ _)
      have s3 : s ≤ b ^ 2 / 3 := min_le_right _ _
      obtain ⟨N, _, x, hx⟩ := exists_empirical_near q₀ hs
      obtain ⟨M, _, y, hy, hy'⟩ := exists_empirical_target p hint hmom hs
      obtain ⟨l, hl⟩ := exists_nat_ge (max t (t / min h₀ s))
      have l1 : t ≤ l := (le_max_left _ _).trans hl
      have l0 : (0 : ℝ) < l := ht0.trans_le l1
      have l2 : t / l ≤ min h₀ s := by
        have := (le_max_right _ _).trans hl
        rw [div_le_iff₀ (by positivity)] at this ⊢; linarith
      refine ⟨_, key N M x y (hx.trans s2) (hy.trans s2) hy' (fun _ => t / l) (fun _ => ⟨by positivity, l2.trans (min_le_left _ _)⟩) l, ?_⟩
      refine (HT _ _ (by rw [hq0]; exact hx.trans s1) (hy.trans s1) l l1 K φ hL ⟨1, fun x => abs_le.2 ⟨by linarith [(h0 x).1], (h0 x).2⟩⟩).trans ?_
      have h5 : √(dist (empirical x) (q 0) ^ 2 + t / l + dist (empirical y) p) ≤ b := by
        rw [Real.sqrt_le_left hb.le, hq0]
        have : dist (empirical x) q₀ ^ 2 ≤ s := by nlinarith [dist_nonneg (x := empirical x) (y := q₀)]
        linarith [l2.trans (min_le_right _ _)]
      calc _ ≤ C * K * b := by gcongr
        _ ≤ (C * K + 1) * b := by linarith
        _ = η := by simp only [b]; field_simp
    · obtain ⟨N, _, x, hx⟩ := exists_empirical_near q₀ (show 0 < min (δ₀ / 8) (η / (K + 1)) by positivity)
      obtain ⟨M, _, y, hy, hy'⟩ := exists_empirical_target p hint hmom (show 0 < δ₀ / 8 by positivity)
      refine ⟨empirical x, key N M x y (hx.trans (min_le_left _ _)) hy hy' (fun _ => h₀) (fun _ => ⟨hh₀, le_rfl⟩) 0, ?_⟩
      rw [hq0]
      refine (abs_gap_le_mul_dist hL _ _).trans ?_
      calc K * dist (empirical x) q₀ ≤ (K + 1) * (η / (K + 1)) := by
            gcongr
            · linarith
            · exact hx.trans (min_le_right _ _)
        _ = η := by field_simp
  · filter_upwards [ae_forall_exists_dist_empirical_le hs.hasLaw_init hs.iIndep_init, ae_exists_good_target hs.hasLaw_target hs.iIndep_target hint hmom (show 0 < δ₀ / 8 by positivity)]
      with w h1 h2
    obtain ⟨n₁, hn₁⟩ := h1 (δ₀ / 8) (by positivity)
    obtain ⟨n₂, hn₂⟩ := h2
    refine ⟨max n₁ n₂, fun N M _ _ hN hM h hh k => ?_⟩
    exact key N M _ _ (hn₁ N ((le_max_left _ _).trans hN)) (hn₂ M ((le_max_right _ _).trans hM)).1 (hn₂ M ((le_max_right _ _).trans hM)).2 h hh k

end SGF.StartText

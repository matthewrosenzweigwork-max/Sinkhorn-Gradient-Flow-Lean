module
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Dense.Class
import SinkhornGradientFlow.Dense.Approx
import SinkhornGradientFlow.Dense.OpenFamily
import SinkhornGradientFlow.Dense.SingleTarget
import SinkhornGradientFlow.Dense.EntropyTarget
import SinkhornGradientFlow.Dense.MixtureInitial
import SinkhornGradientFlow.Generic.FailBall
import SinkhornGradientFlow.Generic.StrictPush
import SinkhornGradientFlow.Strip.OneTarget
import SinkhornGradientFlow.Strict.Compression
import SinkhornGradientFlow.Strict.AnalyticApprox
import SinkhornGradientFlow.Strict.TargetBounds
import SinkhornGradientFlow.Linear.Stability
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Flow.Oscillation

/-! # Concentration arbitrarily close to a fixed target

Manuscript, l. 7940–8000, and the assertion of the introduction, l. 442–463. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.OneTarget

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {m L : ℝ}

/-- the ball `B` of initial laws, centred at a finite law, on which the flows to `p` fail and concentrate -/
def Concentrates (ε : Coeff) (r : ℝ) (p : PTwo V) {n : ℕ} (a : Weights n) (z : Fin n → V) (ρ : ℝ) (φ : V → ℝ) (hs C₁ c C : ℝ) : Prop :=
  0 < ρ ∧ IsGoodBall (Metric.ball (discrete a z) ρ) ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C₁ ∧ 0 < c ∧ FailsOnBall {ε} r (3 / 4) (Metric.ball (discrete a z) ρ) φ hs C₁ p ∧
    ∀ q : ℝ → PTwo V, IsFlow (fun _ => ε) p q → q 0 ∈ Metric.ball (discrete a z) ρ →
      (∀ t ≥ 0, ENNReal.ofReal (c * t - C) ≤ InformationTheory.klDiv (q t).meas p.meas) ∧
      Tendsto (fun t => ⨆ A : {A : Set V // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1|) atTop (𝓝 1)

/-- one ball of targets around a target with a close strict finite equilibrium: Theorem 5.2 and Corollary 5.3 with common balls -/
theorem exists_concentration_ball [Nontrivial V] (hm : 0 < m) (hmL : m < L) {r : ℝ} (hr : 0 < r) {ps s : PTwo V} (h : IsStrictPair ε m L (r / 3) ps s) :
    ∃ ρ₁ > 0, ∃ (n : ℕ) (a : Weights n) (z : Fin n → V) (ρ : ℝ) (φ : V → ℝ) (hs C₁ c C : ℝ),
      ∀ p ∈ Metric.ball ps ρ₁ ∩ targetClass ⊤ m L, Concentrates ε r p a z ρ φ hs C₁ c C := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨n, z, a, κ, rfl, h4⟩ := h2.exists_discrete
  obtain ⟨r₁, r₂, φ, hs, C₁, J, hr₁, -, hr₂, -, -, hφ, hhs, hC, -, hεJ, H⟩ := exists_fail_ball ε hm hmL h1 h2 (ρ := r / 6) (by positivity) (η := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨⟨𝒰, -, G, -, hU, hpU, hG, hsG, ⟨c, C, hc, -, hcomp⟩, -⟩, -⟩ := compression ε hm hmL h1 h4 (𝒰' := univ) (G' := univ) isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
  obtain ⟨r₁', hr₁', hU'⟩ := Metric.isOpen_iff.1 hU ps hpU
  obtain ⟨r₂', hr₂', hG'⟩ : ∃ ρ > 0, ∀ q ∈ Metric.ball (discrete a z) ρ, ((q : PTwo V) : ProbabilityMeasure V) ∈ G :=
    Metric.mem_nhds_iff.1 ((WassersteinSpace.continuous_toProbabilityMeasure (p := 2) (X := V)).continuousAt.preimage_mem_nhds (hG.mem_nhds hsG))
  have hr2 : 0 < min r₂ r₂' := lt_min hr₂ hr₂'
  obtain ⟨q₁, hq₁, hq₁a⟩ := exists_analytic_near_discrete a z hr2
  refine ⟨min r₁ r₁', lt_min hr₁ hr₁', n, a, z, min r₂ r₂', φ, hs, C₁, c, C, fun p hp => ⟨hr2, ⟨⟨_, _, hr2, rfl⟩, q₁, hq₁, hq₁a⟩, hφ, hhs, hC, hc, ?_, fun q hq h0 => ?_⟩⟩
  · have h5 := FailsOnBall.mono_all (H p ⟨Metric.ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩) (singleton_subset_iff.2 hεJ) (r' := r) (a' := 3 / 4) (by linarith) (by norm_num)
    exact fun q₀ hq₀ => h5 q₀ (Metric.ball_subset_ball (min_le_left _ _) hq₀)
  · exact hcomp p ⟨hU' (Metric.ball_subset_ball (min_le_right _ _) hp.1), hp.2⟩ q hq (hG' _ (Metric.ball_subset_ball (min_le_right _ _) h0))

/-- a function with Lipschitz constant `K` separates two laws by at most `K` times their distance -/
theorem gap_le_mul_dist {φ : V → ℝ} {K : ℝ≥0} (hK : LipschitzWith K φ) (q p : PTwo V) : gap φ q p ≤ K * dist q p := by
  rcases eq_or_ne K 0 with h0 | h0
  · subst h0
    have h1 : ∀ x, φ x = φ 0 := fun x => dist_le_zero.1 (by simpa using hK.dist_le_mul x 0)
    rw [gap]; simp only [h1]; simp
  · have hK0 : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
    have h1 : LipschitzWith 1 fun x => (K : ℝ)⁻¹ * φ x := LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK0), inv_mul_le_iff₀ hK0, ← Real.dist_eq]
      exact hK.dist_le_mul x y
    have h2 := (le_abs_self _).trans (abs_integral_sub_le_dist h1 q p)
    rw [integral_const_mul, integral_const_mul, ← mul_sub, inv_mul_le_iff₀ hK0] at h2
    exact h2

/-- a cutoff function separates laws at a positive distance -/
theorem exists_dist_ge_of_gap {φ : V → ℝ} (hφ : IsCutoff φ) {a : ℝ} (ha : 0 < a) : ∃ c₀ > 0, ∀ q p : PTwo V, a ≤ gap φ q p → c₀ ≤ dist q p := by
  obtain ⟨-, ⟨K, hK⟩, -⟩ := hφ
  refine ⟨a / (K + 1), by positivity, fun q p h => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 : gap φ q p ≤ K * dist q p := gap_le_mul_dist hK q p
  nlinarith [dist_nonneg (x := q) (y := p)]

/-- **l. 7930–7937 and 7949–7955**: the Lipschitz constants of the tests tend to infinity -/
theorem lipschitz_tests_general {p : PTwo V} {φ : ℕ → V → ℝ} {K : ℕ → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (φ j)) {q : ℕ → PTwo V}
    (hq : Tendsto q atTop (𝓝 p)) (h : ∀ j, 1 / 2 ≤ gap (φ j) (q j) p) : (∀ j, 1 / 2 ≤ K j * dist (q j) p) ∧ Tendsto K atTop atTop := by
  have h1 : ∀ j, 1 / 2 ≤ K j * dist (q j) p := fun j => (h j).trans (gap_le_mul_dist (hK j) (q j) p)
  refine ⟨h1, tendsto_atTop.2 fun b => ?_⟩
  have h2 := (tendsto_iff_dist_tendsto_zero.1 hq).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (b + 1)) by positivity))
  filter_upwards [h2] with j hj
  by_contra hc
  have h3 : (K j : ℝ) ≤ b := NNReal.coe_le_coe.2 (not_le.1 hc).le
  rw [lt_div_iff₀ (by positivity)] at hj
  have h4 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := q j) (y := p))
  nlinarith [h1 j, dist_nonneg (x := q j) (y := p)]

end general

/-- **l. 7930–7937 and 7949–7955**: the Lipschitz constants of the tests tend to infinity -/
theorem lipschitz_tests {d : ℕ} {p : PTwo (E d)} {φ : ℕ → E d → ℝ} {K : ℕ → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (φ j)) {q : ℕ → PTwo (E d)}
    (hq : Tendsto q atTop (𝓝 p)) (h : ∀ j, 1 / 2 ≤ gap (φ j) (q j) p) : (∀ j, 1 / 2 ≤ K j * dist (q j) p) ∧ Tendsto K atTop atTop := lipschitz_tests_general hK hq h

/-- **the assertion of the introduction, l. 442–463, and of l. 7940–8000**: for one analytic target and every `r > 0` there is a good ball on which the flow and the
particles fail with gap `3/4`; its flows stay within `r` of `p` and away from `p`, their total variation tends to one and their relative entropy grows at least
linearly; one of them starts from an analytic density comparable to `p`, and its relative entropy grows at most linearly -/
theorem concentration_near_target : ∃ D : ℝ → ℝ → ℕ, ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧ ∀ r > 0, ∃ (B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C₁ : ℝ),
      IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C₁ ∧ FailsOnBall {ε} r (3 / 4) B φ hs C₁ p ∧
      (∃ (c₀ r' c C : ℝ), 0 < c₀ ∧ r' < r ∧ 0 < c ∧ ∀ q : ℝ → PTwo (E d), IsFlow (fun _ => ε) p q → q 0 ∈ B →
        (∀ t ≥ 0, c₀ ≤ dist (q t) p ∧ dist (q t) p ≤ r' ∧ ENNReal.ofReal (c * t - C) ≤ InformationTheory.klDiv (q t).meas p.meas) ∧
        Tendsto (fun t => ⨆ A : {A : Set (E d) // MeasurableSet A}, |(q t).meas.real A.1 - p.meas.real A.1|) atTop (𝓝 1)) ∧
      ∃ q : ℝ → PTwo (E d), IsFlow (fun _ => ε) p q ∧ q 0 ∈ B ∧ HasAnalyticDensity (q 0).meas ∧
        (∃ (δ K : ℝ) (ρ : E d → ℝ), 0 < δ ∧ Measurable ρ ∧ (∀ x, δ ≤ ρ x ∧ ρ x ≤ K) ∧ (q 0).meas = p.meas.withDensity fun x => ENNReal.ofReal (ρ x)) ∧
        ∃ C : ℝ, ∀ t ≥ 0, InformationTheory.klDiv (q t).meas p.meas ≠ ⊤ ∧ (InformationTheory.klDiv (q t).meas p.meas).toReal ≤ d * t + C := by
  obtain ⟨D, -, hD⟩ := exists_parameters
  refine ⟨D, fun d ε m L hm hmL hr => ?_⟩
  obtain ⟨hd, lam, α, h1, h2, h3, h4, h5, 𝓛, i1, i2, M, n₀, J, h6, h7⟩ := hD d ε m L hm hmL hr
  have : NeZero d := ⟨hd⟩
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    infer_instance
  -- the open families at the scales `1/(j+1)`
  choose! ρ₁ hρ₁ n a z ρ φ hs C₁ c C H using fun (j : ℕ) (ps s : PTwo (E d)) (h : IsStrictPair ε m L (1 / ((j : ℝ) + 1) / 3) ps s) =>
    exists_concentration_ball (V := E d) (r := 1 / ((j : ℝ) + 1)) hm hmL (by positivity) h
  obtain ⟨p, hp, hpa, hpO⟩ := Strip.single_target hm h1 h2 h3 h4 h5 𝓛 h6 h7
    (O := fun j => targetClass ⊤ m L ∩ ⋃ (x : PTwo (E d) × PTwo (E d)) (_ : IsStrictPair ε m L (1 / ((j : ℝ) + 1) / 3) x.1 x.2), Metric.ball x.1 (ρ₁ j x.1 x.2))
    (fun j => ⟨_, isOpen_iUnion fun x => isOpen_iUnion fun _ => Metric.isOpen_ball, rfl⟩) (r := fun j => 1 / ((j : ℝ) + 1) / 3) (fun j => by positivity) fun j p s a1 a2 a3 =>
      ⟨a1, mem_iUnion₂.2 ⟨(p, s), ⟨a1, a2, a3⟩, Metric.mem_ball_self (hρ₁ j p s ⟨a1, a2, a3⟩)⟩⟩
  have hpl := isStronglyLogConcave_of_mem hp
  refine ⟨p, hp, hpa, fun r hr => ?_⟩
  -- the scale, by the stability of `p`
  obtain ⟨r₀, hr₀, hst⟩ := exists_stability (ε := ε) hm hpl (half_pos hr)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min hr hr₀)
  obtain ⟨-, b1⟩ := mem_iInter.1 hpO j
  obtain ⟨⟨ps, s⟩, b2, b3⟩ := mem_iUnion₂.1 b1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := H j ps s b2 p ⟨b3, hp⟩
  obtain ⟨c₀, hc₀, hgap⟩ := exists_dist_ge_of_gap g3 (a := 3 / 4) (by norm_num)
  refine ⟨_, φ j ps s, hs j ps s, C₁ j ps s, g2, g3, g4, g5, FailsOnBall.mono_all g7 subset_rfl (hj.le.trans (min_le_left _ _)) le_rfl,
    ⟨c₀, r / 2, c j ps s, C j ps s, hc₀, half_lt_self hr, g6, fun q hq h0 => ⟨fun t ht => ⟨?_, ?_, (g8 q hq h0).1 t ht⟩, (g8 q hq h0).2⟩⟩, ?_⟩
  · exact hgap _ _ ((g7 (q 0) h0).2.1 ε rfl q hq rfl t ht)
  · exact hst q hq ((g7 (q 0) h0).1.trans (hj.trans_le (min_le_right _ _))) t ht
  -- the initial law comparable to `p`
  set ρ' := ρ j ps s with hρ'
  set s' := discrete (a j ps s b2) (z j ps s) with hs'
  set W := dist p s' ^ 2 with hW
  set δ := min (1 / 2) (ρ' ^ 2 / (4 * (W + 1))) with hδd
  have hW0 : 0 ≤ W := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hL : 0 < L := hm.trans hmL
  set τ := min (ρ' ^ 2 / (4 * (d + 1))) (1 / (2 * L)) with hτd
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hσ : 0 < √τ := Real.sqrt_pos.2 hτ
  have hσ2 : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  obtain ⟨q₀, -, k2, k3, k4⟩ := mixture_initial (a j ps s b2) (z j ps s) hm hp hpa hδ hδ1 hσ
  have hq₀ : dist q₀ s' < ρ' := by
    refine lt_of_pow_lt_pow_left₀ 2 g1.le (k2.trans_lt ?_)
    have e1 : (1 - δ) * d * √τ ^ 2 ≤ ρ' ^ 2 / 4 := by
      have e2 : τ * (4 * (d + 1)) ≤ ρ' ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
      have e3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have e4 : (1 - δ) * (d * τ) ≤ 1 * (d * τ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [hσ2]; nlinarith
    have e5 : δ * dist p s' ^ 2 ≤ ρ' ^ 2 / 4 := by
      have e2 : δ * (4 * (W + 1)) ≤ ρ' ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      rw [← hW]; nlinarith
    have : 0 < ρ' ^ 2 := pow_pos g1 2
    linarith
  have hLσ : L < (√τ ^ 2)⁻¹ := by
    have e2 : τ * (2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [hσ2, lt_inv_comm₀ hL hτ, ← one_div, lt_div_iff₀ hL]
    nlinarith [mul_pos hτ hL]
  obtain ⟨K, θ, hθ, hθb, hθd⟩ := k4 hLσ
  obtain ⟨q, hq, hq0⟩ := (wellposed.{0} ε hm hpl).2.1 q₀
  obtain ⟨U, u1, u2, u3, u4⟩ := hp
  rw [← hq0] at hq₀ k3 hθd
  exact ⟨q, hq, Metric.mem_ball.2 hq₀, k3, ⟨δ, K, θ, hδ, hθ, hθb, hθd⟩, entropy_upper hm ⟨u1, u2, u3⟩ u4 hq hδ ⟨θ, hθ, hθb, hθd⟩⟩

end SGF.OneTarget

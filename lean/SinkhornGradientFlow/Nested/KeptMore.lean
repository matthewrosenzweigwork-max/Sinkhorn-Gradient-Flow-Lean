module
public import SinkhornGradientFlow.Nested.IntroGaps
public import SinkhornGradientFlow.Flow.SingleTarget
public import SinkhornGradientFlow.Flow.SeparatingTest
public import SinkhornGradientFlow.Strict.BallCounterexample
public import SinkhornGradientFlow.Strict.SubgaussianRows

/-! # The closing remark l. 698–701 for Corollary 5.4 and Theorem 2.14

For the closed ball the discrepancy of the
mass of `K` is seen by the Lipschitz function `(1 - n dist(·, K))₊` for large `n`. For Theorem 2.14 the subsequence is shifted to where the
rate is positive. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **l. 698–701**: every solution which stays at a distance `c > 0` at the fixed coefficient `ε` and starts from an absolutely continuous measure -/
theorem kept_of_dist (ε : Coeff) {p q₀ : PTwo V} (hp : HasGaussianMoment p.meas) (hq : q₀.meas ≪ volume) {c : ℝ} (hc : 0 < c)
    (H : ∀ q, IsFlow (fun _ => ε) p q → q 0 = q₀ → ∀ t ≥ 0, c ≤ dist (q t) p) : KeptThenConverges ε p q₀ := by
  refine ⟨c, hc, H, fun T hT e he hanti hlim => ⟨?_, fixed_then_decreasing ε hp hq H hT e he hanti hlim⟩⟩
  obtain ⟨X, h0, hX⟩ := ((cooling hp hq e hanti hlim).1 V q₀.meas (idLp q₀) (lawOf_idLp q₀)).1
  exact ⟨fun t => lawOf (X t), ⟨V, inferInstance, q₀.meas, inferInstance, X, hX, fun _ _ => rfl⟩, by simp only [h0, lawOf_idLp]⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- a compact set of mass less than `1/2` is separated from the measures carried by it, by one Lipschitz function -/
theorem exists_lipschitz_gap {K : Set V} (hK : IsClosed K) (hne : K.Nonempty) {p : PTwo V} (hp : p.meas K < 1 / 2) :
    ∃ (φ : V → ℝ) (n : ℝ≥0), LipschitzWith n φ ∧ ∀ q : PTwo V, q.meas K = 1 → 1 / 2 ≤ gap φ q p := by
  set f : ℕ → V → ℝ := fun n x => max (1 - n * Metric.infDist x K) 0 with hf
  have f0 (n : ℕ) (x : V) : 0 ≤ f n x := le_max_right _ _
  have f1 (n : ℕ) (x : V) : f n x ≤ 1 := max_le (sub_le_self _ (mul_nonneg n.cast_nonneg Metric.infDist_nonneg)) zero_le_one
  have fK (n : ℕ) {x : V} (hx : x ∈ K) : f n x = 1 := by simp [hf, Metric.infDist_zero_of_mem hx]
  have fc (n : ℕ) : Continuous (f n) := by have := Metric.continuous_infDist_pt K; fun_prop
  have fl (n : ℕ) : LipschitzWith n (f n) := by
    refine .of_dist_le_mul fun x y => ?_
    have h1 := (Metric.lipschitz_infDist_pt K).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    rw [Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - (n : ℝ) * Metric.infDist x K - (1 - n * Metric.infDist y K) = -(n * (Metric.infDist x K - Metric.infDist y K)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n), NNReal.coe_natCast]
    gcongr
  have ht : Tendsto (fun n => ∫ x, f n x ∂p.meas) atTop (𝓝 (∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂p.meas)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (fc n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by rw [Real.norm_of_nonneg (f0 n x)]; exact f1 n x) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; simp only [fK _ hx]; exact tendsto_const_nhds
    · rw [indicator_of_notMem hx]
      have hd : 0 < Metric.infDist x K := (hK.notMem_iff_infDist_pos hne).1 hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x K)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h2 : 1 ≤ (n : ℝ) * Metric.infDist x K := by
        rw [div_lt_iff₀ hd] at hN
        exact hN.le.trans (by gcongr)
      exact (max_eq_right (by linarith)).symm
  have hlt : ∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂p.meas < 1 / 2 := by
    rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul, mul_one, Measure.real]
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp)).2 hp
    simpa using this
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
  refine ⟨f n, n, fl n, fun q hq => ?_⟩
  have h3 : ∫ x, f n x ∂q.meas = 1 := by
    have h4 : ∀ᵐ x ∂q.meas, x ∈ K := (prob_compl_eq_zero_iff hK.measurableSet).2 hq
    rw [integral_congr_ae (h4.mono fun x hx => fK n hx)]; simp
  rw [gap, h3]; linarith

/-- **l. 698–701** for the counterexample of Corollary 5.4 (l. 6068–6073, l. 506–512) on a closed ball, with a smooth initial density supported in the interior -/
theorem ball_kept [Nontrivial V] (ε : Coeff) {m L : ℝ} (hm : 0 < m) (hmL : m < L) {ps : PTwo V} (hps : ps ∈ targetClass ⊤ m L) {n : ℕ} {z : Fin n → V}
    {a : Weights n} {κ : ℝ} (hs : IsStrictEquilibrium ε ps z a.1 (discrete a z) κ) :
    ∃ R > 0, ∃ pR q₀ : PTwo V, pR.meas = ps.meas[|Metric.closedBall 0 R] ∧
      (∃ ρ : V → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Metric.ball 0 R ∧
        q₀.meas = volume.withDensity fun x => ENNReal.ofReal (ρ x)) ∧ KeptThenConverges ε pR q₀ := by
  obtain ⟨R, hR, pR, q₀, h1, h2, ⟨q', hq', hq0⟩, -, K, hK, -, hKp, hKq⟩ := ball_counterexample ε hm hmL hps hs
  have hne : K.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    simpa [h0] using hKq q' hq' hq0 0 le_rfl
  obtain ⟨φ, k, hφ, hgap⟩ := exists_lipschitz_gap hK.isClosed hne hKp
  have hG : HasGaussianMoment pR.meas := by
    refine hasGaussianMoment_of_ae_norm_le (R := R) ?_
    rw [h1]
    filter_upwards [ae_cond_mem (μ := ps.meas) (s := Metric.closedBall (0 : V) R) measurableSet_closedBall] with x hx
    simpa using hx
  have hac : q₀.meas ≪ volume := by obtain ⟨ρ, -, -, -, -, h⟩ := h2; rw [h]; exact withDensity_absolutelyContinuous _ _
  exact ⟨R, hR, pR, q₀, h1, h2, kept_of_gap ε hG hac hφ (by norm_num) fun q hf h0 t ht => hgap _ (hKq q hf h0 t ht)⟩

theorem W1_le_dist (q p : PTwo V) : W1 q p ≤ dist q p := by
  rw [W1, WassersteinSpace.dist_def]
  exact ENNReal.toReal_mono (WassersteinSpace.wassersteinEDist_ne_top measurable_edist q p) (wassersteinEDist_mono_exponent (by norm_num) _ _)

theorem exists_sharpRate_pos {m : ℝ} (hm : 0 < m) {e : ℕ → Coeff} (he : Tendsto (fun j => (e j).1) atTop (𝓝 0)) :
    ∃ J : ℕ, ∀ j ≥ J, 0 < sharpRate m (e j).1 := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (show 0 < 1 / m by positivity)))
  refine ⟨J, fun j hj => Real.sqrt_pos.2 ?_⟩
  have h0 := (e j).2
  have h1 : m * (e j).1 < 1 := by have := hJ j hj; rwa [lt_div_iff₀ hm, mul_comm] at this
  have h2 : 0 ≤ Real.log (1 / (m * (e j).1)) := Real.log_nonneg ((one_le_div (by positivity)).2 h1.le)
  positivity

/-- **l. 698–701** for the counterexamples of Theorem 2.14: one target, a subsequence of the prescribed coefficients, and all absolutely continuous initial measures
in a ball which may depend on `j` -/
theorem single_kept {d : ℕ} (hd : 3 ≤ d) (Λ : ℝ) :
    (∀ k : ℕ, 2 ≤ k → ∃ c > 0, ∀ m L : ℝ, 0 < m → m < L → L / m = Λ → ∀ ε : ℕ → Coeff, Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
      ∃ p ∈ targetClass (V := E d) k m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, 0 < c * sharpRate m (ε (σ j)).1 ∧ ∃ B : Set (PTwo (E d)), IsGoodBall B ∧
        (∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B → ∀ t ≥ 0, c * sharpRate m (ε (σ j)).1 ≤ W1 (q t) p) ∧
        ∀ q₀ ∈ B, q₀.meas ≪ volume → KeptThenConverges (ε (σ j)) p q₀) ∧
    ∀ m L : ℝ, 0 < m → m < L → ∀ ε : ℕ → Coeff, Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
      ∀ om : ℝ → ℝ, (∀ e > 0, 0 < om e) → Tendsto om (𝓝[>] 0) (𝓝 0) →
      ∃ p ∈ targetClass (V := E d) ⊤ m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, 0 < om (ε (σ j)).1 * sharpRate m (ε (σ j)).1 ∧
        ∃ B : Set (PTwo (E d)), IsGoodBall B ∧
        (∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B → ∀ t ≥ 0, om (ε (σ j)).1 * sharpRate m (ε (σ j)).1 ≤ W1 (q t) p) ∧
        ∀ q₀ ∈ B, q₀.meas ≪ volume → KeptThenConverges (ε (σ j)) p q₀ := by
  have key {e : Coeff} {p : PTwo (E d)} (hp : HasGaussianMoment p.meas) {b : ℝ} (hb : 0 < b) {B : Set (PTwo (E d))}
      (h : ∀ q, IsFlow (fun _ => e) p q → q 0 ∈ B → ∀ t ≥ 0, b ≤ W1 (q t) p) (q₀ : PTwo (E d)) (hq : q₀ ∈ B) (hac : q₀.meas ≪ volume) :
      KeptThenConverges e p q₀ :=
    kept_of_dist e hp hac hb fun q hf h0 t ht => (h q hf (h0 ▸ hq) t ht).trans (W1_le_dist _ _)
  have shift {σ : ℕ → ℕ} (hσ : StrictMono σ) (J : ℕ) : StrictMono fun j => σ (j + J) := fun a b hab => hσ (by omega)
  obtain ⟨H1, H2⟩ := single_target hd Λ
  refine ⟨fun k hk => ?_, fun m L hm hmL ε hε om hom hom' => ?_⟩
  · obtain ⟨c, hc, H⟩ := H1 k hk
    refine ⟨c, hc, fun m L hm hmL hL ε hε => ?_⟩
    obtain ⟨p, hp, σ, hσ, h⟩ := H m L hm hmL hL ε hε
    obtain ⟨J, hJ⟩ := exists_sharpRate_pos hm (hε.comp hσ.tendsto_atTop)
    have hG : HasGaussianMoment p.meas := by
      obtain ⟨U, u1, u2, -, u4⟩ := hp
      exact IsStronglyLogConcave.hasGaussianMoment hm ⟨U, u1.of_le (by exact WithTop.coe_le_coe.2 (Nat.cast_le.2 hk)), u2, u4⟩
    refine ⟨p, hp, _, shift hσ J, fun j => ?_⟩
    have hb := mul_pos hc (hJ (j + J) (Nat.le_add_left _ _))
    obtain ⟨B, hB, hf⟩ := h (j + J)
    exact ⟨hb, B, hB, hf, key hG hb hf⟩
  · obtain ⟨p, hp, σ, hσ, h⟩ := H2 m L hm hmL ε hε om hom hom'
    obtain ⟨J, hJ⟩ := exists_sharpRate_pos hm (hε.comp hσ.tendsto_atTop)
    refine ⟨p, hp, _, shift hσ J, fun j => ?_⟩
    have hb := mul_pos (hom _ (ε (σ (j + J))).2) (hJ (j + J) (Nat.le_add_left _ _))
    obtain ⟨B, hB, hf⟩ := h (j + J)
    exact ⟨hb, B, hB, hf, key (Lin.hasGaussianMoment_of_mem hm hp) hb hf⟩

end SGF

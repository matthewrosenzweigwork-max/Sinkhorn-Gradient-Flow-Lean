module
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.Strict.MomentCompact
import SinkhornGradientFlow.Iteration.CommonMoment
import SinkhornGradientFlow.Iteration.Growth
import SinkhornGradientFlow.Iteration.Indices
import SinkhornGradientFlow.Iteration.Speed
import SinkhornGradientFlow.Iteration.Volume
import SinkhornGradientFlow.Iteration.DivAverage
import SinkhornGradientFlow.Iteration.DivProduct
import SinkhornGradientFlow.Flow.MeanDivergence
import SinkhornGradientFlow.Flow.Consistency
import SinkhornGradientFlow.Flow.StationaryDensity
import SinkhornGradientFlow.Terminal.OneLabel

/-! # A late population iterate with small discrepancy

Manuscript, Section 7.2, lines 8872–8888 (reduction to a single index) and 9157–9207. The compactness argument is used once, on
the class (ng:mom), in place of a sequence `h_l ↓ 0`: on the laws of the class with discrepancy at least `c > m_φ(p)`, one of
`∫ |V|² dq`, `∫ div V dq` is at least a fixed `τ > 0`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- l. 9197–9207: small speed and small divergence give a discrepancy below `c` -/
theorem exists_gap_lt (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) {a : ℝ} (ha : 0 < a) (M : ℝ≥0) {φ : V → ℝ}
    (hφ : IsTest φ) {μ c : ℝ} (hμ : IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ) (hc : μ < c) :
    ∃ τ > 0, ∀ q ∈ gaussianSet V a M, ∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas < τ →
      ∫ x, divergence (velocity ε q p) x ∂q.meas < τ → gap φ q p < c := by
  set F : PTwo V → ℝ := fun q => max (∫ x, ‖velocity ε q p x‖ ^ 2 ∂q.meas) (∫ x, divergence (velocity ε q p) x ∂q.meas) with hF
  have hFc : Continuous F := (continuous_integral_norm_velocity_sq ε p).max (continuous_integral_divergence ε hp)
  set S := gaussianSet V a M ∩ {q | c ≤ gap φ q p} with hS
  have hSc : IsCompact S := (isCompact_gaussianSet ha ENNReal.coe_ne_top).inter_right
    (isClosed_le continuous_const (hφ.continuous_gap p))
  have hpos : ∀ q ∈ S, 0 < F q := by
    intro q hq
    by_contra hn
    obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 hn)
    have h3 : IsStationary ε q p := (integral_norm_velocity_sq_eq_zero_iff ε hp q).1
      (le_antisymm h1 (integral_nonneg fun _ => sq_nonneg _))
    have h4 := h3.integral_divergence_eq hp
    have h5 : ε.1 * ∫ x, divergence (velocity ε q p) x ∂q.meas ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ε.2.le h2
    have h6 := hμ.2 ⟨q, ⟨h3, by linarith⟩, rfl⟩
    exact absurd (hq.2.trans h6) (not_le.2 hc)
  rcases S.eq_empty_or_nonempty with hE | hE
  · refine ⟨1, one_pos, fun q hq _ _ => ?_⟩
    by_contra hn
    have : q ∈ S := ⟨hq, not_lt.1 hn⟩
    rw [hE] at this
    exact this
  · obtain ⟨q₀, hq₀, hmin⟩ := hSc.exists_isMinOn hE hFc.continuousOn
    refine ⟨F q₀, hpos q₀ hq₀, fun q hq h1 h2 => ?_⟩
    by_contra hn
    exact absurd (hmin (show q ∈ S from ⟨hq, not_lt.1 hn⟩)) (not_le.2 (max_lt h1 h2))

/-- the distance of the particle law from a fixed law is a random variable -/
theorem aemeasurable_edist_particleLaw (ε : Coeff) {q₀ p : PTwo V} (h : ℕ → ℝ) (j : ℕ) (Q : PTwo V) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ ζ : ℕ → Ω → V} (hs : IsSampling P q₀ p ξ ζ) (N M : ℕ) [NeZero N] [NeZero M] :
    AEMeasurable (fun w => edist (particleLaw ε h ξ ζ N M j w) Q) P := by
  set G : (Fin M → V) × (Fin N → V) → ℝ≥0∞ := fun z => edist (iterate ε (empirical z.1) h (empirical z.2) j) Q with hG
  have h0 : Continuous fun z : (Fin M → V) × (Fin N → V) => (empirical z.1, empirical z.2) :=
    (continuous_empirical.comp continuous_fst).prodMk (continuous_empirical.comp continuous_snd)
  have h1 : Continuous G := ((continuous_iterate ε h j).comp h0).edist continuous_const
  have m1 : AEMeasurable (fun w => fun i : Fin M => ζ i w) P :=
    aemeasurable_pi_iff.2 fun i => (hs.hasLaw_target i).aemeasurable
  have m2 : AEMeasurable (fun w => fun i : Fin N => ξ i w) P :=
    aemeasurable_pi_iff.2 fun i => (hs.hasLaw_init i).aemeasurable
  have h3 : AEMeasurable (G ∘ fun w => ((fun i : Fin M => ζ i w), fun i : Fin N => ξ i w)) P :=
    h1.measurable.comp_aemeasurable (m1.prodMk m2)
  exact h3

/-- (ng:oneindex), l. 8872–8888: one population iterate below `c` suffices -/
theorem small_of_index (ε : Coeff) {q₀ p : PTwo V} {φ : V → ℝ} (hφ : IsTest φ) {c : ℝ} (h : ℕ → ℝ) {K j : ℕ} (hj : K ≤ j)
    (hc : gap φ (iterate ε p h q₀ j) p < c) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ ζ : ℕ → Ω → V} (hs : IsSampling P q₀ p ξ ζ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (N M : ℕ) [NeZero N] [NeZero M], n₀ ≤ N → n₀ ≤ M →
      P {w | ∀ k ≥ K, c ≤ gap φ (particleLaw ε h ξ ζ N M k w) p} ≤ ENNReal.ofReal δ := by
  set Q := iterate ε p h q₀ j with hQ
  set η := c - gap φ Q p with hη
  have hη0 : 0 < η := sub_pos.2 hc
  by_contra hn
  push Not at hn
  choose N M iN iM hN hM hP using hn
  -- along such samples the particle laws converge in measure
  have hae : ∀ᵐ w ∂P, Tendsto (fun n => particleLaw ε h ξ ζ (N n) (M n) j w) atTop (𝓝 Q) := by
    filter_upwards [ae_forall_exists_dist_particleLaw_le ε h hs] with w hw
    refine Metric.tendsto_atTop.2 fun r hr => ?_
    obtain ⟨n₀, hn₀⟩ := hw j (r / 2) (half_pos hr)
    exact ⟨n₀, fun n hn => (hn₀ (N n) (M n) (hn.trans (hN n)) (hn.trans (hM n))).trans_lt (half_lt_self hr)⟩
  have hme (n : ℕ) : AEMeasurable (fun w => edist (particleLaw ε h ξ ζ (N n) (M n) j w) Q) P :=
    aemeasurable_edist_particleLaw ε h j Q hs (N n) (M n)
  have hT := tendstoInMeasure_of_tendsto_ae_of_measurable_edist (g := fun _ => Q) hme hae (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη0)
  obtain ⟨n, hn⟩ := (hT.eventually_lt_const (ENNReal.ofReal_pos.2 hδ)).exists
  refine absurd (hP n) (not_lt.2 (le_trans (measure_mono fun w hw => ?_) hn.le))
  have h1 := hw j hj
  have h2 := (abs_le.1 (hφ.abs_gap_sub_le (particleLaw ε h ξ ζ (N n) (M n) j w) Q p)).2
  change ENNReal.ofReal η ≤ edist _ _
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end general

/-- l. 9157–9207 for the population iteration: a late index with discrepancy below `c`, for `K ≤ e^{b/(2h)}` in general and for
every `K` in the product case -/
theorem exists_late_index {d : ℕ} [NeZero d] {ε : Coeff} {γ p : PTwo (E d)} (hγ : γ.meas = stdGaussian (E d)) {U : E d → ℝ}
    (hU : IsMatchedTarget ε p U) {φ : E d → ℝ} (hφ : IsTest φ) {μ c : ℝ}
    (hμ : IsGreatest ((fun s => gap φ s p) '' stationaryAbove ε p) μ) (hc : μ < c) :
    ∃ b h₀ : ℝ, 0 < b ∧ 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ K : ℕ,
      ((K : ℝ) ≤ Real.exp (b / (2 * h)) ∨ IsProductOfLineOrRadial p) →
        ∃ j, K ≤ j ∧ gap φ (iterate ε p (fun _ => h) γ j) p < c := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨a, M, ha, H⟩ := common_gaussian_moment d ε
  obtain ⟨hp, hQ, -⟩ := H p U hU
  have hG := hasGaussianMoment_of_mem_gaussianSet ha hp
  obtain ⟨τ, hτ, hgap⟩ := exists_gap_lt ε hG ha M hφ hμ hc
  obtain ⟨C₀, hC₀, H₀⟩ := exists_divergence_bound (E d) ε ha M
  obtain ⟨κ, hκ, hidx⟩ := exists_index_lt hC₀.le hτ
  obtain ⟨c₁, C₁, h₁, hc₁, hC₁, hh₁, hh₁', S⟩ := iteration_descent_speed d ε
  obtain ⟨a₂, C₂, η₂, ha₂, hC₂, hη₂, -, G⟩ := divergence_average d ε
  obtain ⟨a₃, C₃, η₃, ha₃, hC₃, hη₃, -, P⟩ := divergence_average_product d ε
  have hS0 : 0 ≤ sinkhornDiv ε γ p := sinkhornDiv_nonneg ε γ p
  set b := a₂ * √η₂ ^ 2 / 2 with hb
  have hb0 : 0 < b := by positivity
  set k₂ := a₂ * √η₂ ^ 2 / 4 with hk₂
  have hk₂0 : 0 < k₂ := by positivity
  set k₃ := a₃ * √η₃ ^ 2 / (8 * d) with hk₃
  have hk₃0 : 0 < k₃ := by positivity
  have hexp (k h : ℝ) (hk : 0 < k) (h0 : 0 < h) : Real.exp (-k / h) ≤ 1 / k * h := by
    have k1 := Real.add_one_le_exp (k / h)
    rw [neg_div, Real.exp_neg, one_div_mul_eq_div]
    calc (Real.exp (k / h))⁻¹ ≤ (k / h)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = h / k := inv_div _ _
  -- the three averages are of order `h` for a suitable number of steps
  set A := 1 + 4 / b + 4 / b ^ 2 with hA
  have hA1 : 1 ≤ A := by rw [hA]; have : 0 < 4 / b + 4 / b ^ 2 := by positivity
                         linarith
  set B := A + (2 * sinkhornDiv ε γ p * A + C₁) + C₂ * (A + 1 + 1 / k₂) + C₃ * (A + 1 + 1 / k₃) with hB
  have hB0 : 0 < B := by positivity
  set h₀ := min (min h₁ (κ / B)) (min (min η₂ η₃) (min (η₃ / d) (b / 2))) with hh₀
  refine ⟨b, h₀, hb0, by positivity, fun h h0 hh K hK => ?_⟩
  have g1 : h ≤ h₁ := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : B * h ≤ κ := by
    have : h ≤ κ / B := hh.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hB0] at this; linarith
  have g3 : h ≤ η₂ := hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have g4 : h ≤ η₃ := hh.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have g5 : d * h ≤ √η₃ ^ 2 := by
    have : h ≤ η₃ / d := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ hd] at this
    rw [Real.sq_sqrt hη₃.le]; linarith
  have g6 : h ≤ b / 2 := hh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hh1 : h ≤ 1 := g1.trans hh₁'
  have hQ := hQ γ hγ (fun _ => h) fun _ => ⟨h0.le, hh1⟩
  set Q := iterate ε p (fun _ => h) γ with hQd
  have fin (n : ℕ) (hn : 1 ≤ n) (e1 : (K : ℝ) / n ≤ A * h) (e2 : 1 / (n * h) ≤ A * h)
      (e3 : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ x, divergence (velocity ε (Q j) p) x ∂(Q j).meas ≤ B * h) :
      ∃ j, K ≤ j ∧ gap φ (Q j) p < c := by
    have s1 := (S γ p U hγ hU h ⟨h0, g1⟩).2 n hn
    have s2 : 2 * sinkhornDiv ε γ p / (n * h) + C₁ * h * Real.exp (-c₁ / h) ≤ (2 * sinkhornDiv ε γ p * A + C₁) * h := by
      have : Real.exp (-c₁ / h) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
      calc _ = 2 * sinkhornDiv ε γ p * (1 / (n * h)) + C₁ * h * Real.exp (-c₁ / h) := by ring
        _ ≤ 2 * sinkhornDiv ε γ p * (A * h) + C₁ * h * 1 := by gcongr
        _ = _ := by ring
    have t1 : 0 ≤ (2 * sinkhornDiv ε γ p * A + C₁) * h := by positivity
    have t2 : 0 ≤ A * h := by positivity
    have t3 : 0 ≤ C₂ * (A + 1 + 1 / k₂) * h := by positivity
    have t4 : 0 ≤ C₃ * (A + 1 + 1 / k₃) * h := by positivity
    have t5 : B * h = A * h + (2 * sinkhornDiv ε γ p * A + C₁) * h + C₂ * (A + 1 + 1 / k₂) * h + C₃ * (A + 1 + 1 / k₃) * h := by
      rw [hB]; ring
    obtain ⟨j, hj, j1, j2⟩ := hidx (fun j => ∫ x, ‖velocity ε (Q j) p x‖ ^ 2 ∂(Q j).meas)
      (fun j => ∫ x, divergence (velocity ε (Q j) p) x ∂(Q j).meas) (fun j => integral_nonneg fun _ => sq_nonneg _)
      (fun j => (H₀ _ (hQ j) p hp).2.2.1) n K hn (by linarith) ((s1.trans s2).trans (by linarith)) (e3.trans g2)
    exact ⟨j, hj, hgap _ (hQ j) j1 j2⟩
  have avg (C k : ℝ) (n : ℕ) (hC : 0 < C) (hk : 0 < k) (e2 : 1 / (n * h) ≤ A * h) :
      C * (1 / (n * h) + h + Real.exp (-k / h)) ≤ C * (A + 1 + 1 / k) * h := by
    have := hexp k h hk h0
    calc _ ≤ C * (A * h + h + 1 / k * h) := by gcongr
      _ = _ := by ring
  rcases hK with hK | hK
  · -- `n = ⌊e^{b/h}⌋`
    set y := b / h with hy
    have hy0 : 0 < y := by positivity
    have hy2 : 2 ≤ y := by rw [hy, le_div_iff₀ h0]; linarith
    have x1 : 1 ≤ Real.exp y := Real.one_le_exp hy0.le
    set n := ⌊Real.exp y⌋₊ with hn
    have n1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 x1
    have n2 : (n : ℝ) ≤ Real.exp y := Nat.floor_le (Real.exp_pos _).le
    have n3 : Real.exp y / 2 ≤ n := by
      have := Nat.lt_floor_add_one (Real.exp y)
      have : (1 : ℝ) ≤ n := by exact_mod_cast n1
      linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n1
    have x2 : y ^ 2 / 2 ≤ Real.exp y := by have := Real.quadratic_le_exp_of_nonneg hy0.le; linarith
    have x3 : Real.exp (b / (2 * h)) * (y / 2) ≤ Real.exp y := by
      have e : Real.exp y = Real.exp (b / (2 * h)) * Real.exp (y / 2) := by
        rw [← Real.exp_add]; congr 1; rw [hy]; field_simp; norm_num
      rw [e]
      gcongr
      linarith [Real.add_one_le_exp (y / 2)]
    have e1 : (K : ℝ) / n ≤ A * h := by
      have : (K : ℝ) / n ≤ 4 / b * h := by
        rw [div_le_iff₀ hn0]
        have hb' : 4 / b * h = 4 / y := by rw [hy]; field_simp
        rw [hb', div_mul_eq_mul_div, le_div_iff₀ hy0]
        have := mul_le_mul_of_nonneg_right hK hy0.le
        linarith
      refine this.trans ?_
      gcongr
      rw [hA]
      have : 0 < 4 / b ^ 2 := by positivity
      linarith
    have e2 : 1 / (n * h) ≤ A * h := by
      have : 1 / (n * h) ≤ 4 / b ^ 2 * h := by
        have hb' : 4 / b ^ 2 * h = 4 / (y ^ 2 * h) := by rw [hy]; field_simp
        rw [hb', div_le_div_iff₀ (by positivity) (by positivity)]
        have : y ^ 2 ≤ 4 * n := by linarith
        nlinarith
      refine this.trans ?_
      gcongr
      rw [hA]
      have : 0 < 4 / b := by positivity
      linarith
    have hs : √η₂ ^ 2 = η₂ := Real.sq_sqrt hη₂.le
    have m := (G γ p U hγ hU h (√η₂) h0 g3 (Real.sqrt_pos.2 hη₂) hs.le n n2).2 n1
    refine fin n n1 e1 e2 ((m.trans (avg C₂ k₂ n hC₂ hk₂0 e2)).trans ?_)
    gcongr
    rw [hB]
    have : 0 ≤ C₃ * (A + 1 + 1 / k₃) := by positivity
    have : 0 ≤ 2 * sinkhornDiv ε γ p * A := by positivity
    linarith
  · -- any number of steps
    set n := ⌈(K + 1 / h) / h⌉₊ with hn
    have hx : 0 < (K + 1 / h) / h := by positivity
    have n1 : 1 ≤ n := Nat.one_le_ceil_iff.2 hx
    have n2 : (K + 1 / h) / h ≤ n := Nat.le_ceil _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n1
    rw [div_le_iff₀ h0] at n2
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h1h : 0 < 1 / h := by positivity
    have e1 : (K : ℝ) / n ≤ A * h := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hA1 h0.le)
      rw [div_le_iff₀ hn0]; linarith
    have e2 : 1 / (n * h) ≤ A * h := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hA1 h0.le)
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) = h * (1 / h) := by field_simp
        _ ≤ h * (n * h) := by gcongr; linarith
        _ = _ := by ring
    have hs : √η₃ ^ 2 = η₃ := Real.sq_sqrt hη₃.le
    have m := (P γ p U hγ hU hK h (√η₃) h0 g4 (Real.sqrt_pos.2 hη₃) hs.le g5 n).2 n1
    refine fin n n1 e1 e2 ((m.trans (avg C₃ k₃ n hC₃ hk₃0 e2)).trans ?_)
    gcongr
    rw [hB]
    have : 0 ≤ C₂ * (A + 1 + 1 / k₂) := by positivity
    have : 0 ≤ 2 * sinkhornDiv ε γ p * A := by positivity
    linarith

end SGF

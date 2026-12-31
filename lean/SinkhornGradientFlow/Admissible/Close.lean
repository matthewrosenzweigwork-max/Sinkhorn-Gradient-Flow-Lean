module
public import SinkhornGradientFlow.Admissible.DenseRight
public import SinkhornGradientFlow.Admissible.SpillCount

/-! # The cross mean of the update, for the population and for the samples

Manuscript, Appendix B, lines 13773–13789 and 13863–13919: (sc:crossbound), (sc:denseright) and (sc:spill) for the conditional mean `𝖢 = B_{q,ν}` of the
iteration, on the range of (sc:approxC) for the samples. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the two cases of l. 12152 for `𝖢 = B_{q,ν}`: the population, `ν = P`; the particles, on the event (sc:approxC), for an input `q` with the
Gaussian moment bound of l. 12246. `R_τ = τ^{-10}` -/
@[expose] def CloseCross (S : RankData) (a₀ C₀ : ℝ) (q ν : PTwo ℝ) : Prop :=
  ν = S.P ∨ HasGaussianMoment ν.meas ∧ GaussianMomentLE (a₀ * S.τ ^ 2) C₀ q.meas ∧
    ∀ x ∈ Icc (-(1 / S.τ ^ 10)) (1 / S.τ ^ 10), ∀ y ∈ Icc (-(1 / S.τ ^ 10)) (1 / S.τ ^ 10),
    |condMean unitCoeff q ν x - condMean unitCoeff q S.P x| + |deriv (condMean unitCoeff q ν) y - deriv (condMean unitCoeff q S.P) y| ≤
      Real.exp (-(1 / S.τ ^ 40))

/-- the range of (sc:approxC): no restriction for the population, l. 13789 -/
@[expose] def InRange (S : RankData) (ν : PTwo ℝ) (x : ℝ) : Prop := ν = S.P ∨ |x| ≤ 1 / S.τ ^ 10

theorem Valid.hasGaussianMoment {S : RankData} (hS : S.Valid) : HasGaussianMoment S.P.meas := by
  have ht := hS.tau_pos
  exact (hS.target.isStronglyLogConcave ht hS.rescaled).hasGaussianMoment (by positivity)

theorem CloseCross.hasGaussianMoment {S : RankData} (hS : S.Valid) {a₀ C₀ : ℝ} {q ν : PTwo ℝ} (h : S.CloseCross a₀ C₀ q ν) : HasGaussianMoment ν.meas := by
  rcases h with rfl | h
  · exact hS.hasGaussianMoment
  · exact h.1

/-- `L(s) ≤ C/τ` -/
theorem CellScales.L_le {S : RankData} {C : ℝ} (hc : S.CellScales C) (hS : S.Valid) (s : ℝ) : S.L s ≤ C * S.τ⁻¹ := by
  have h1 := hc.inv_nq_le hS s
  have ht := hS.tau_pos
  rw [← hS.tau_mul_L] at h1
  rw [← div_eq_mul_inv, le_div_iff₀ ht]; linarith

/-- lines 13780–13782: the error in passing from `𝖢°` to `𝖢` is below every power of `1/L(s)` -/
theorem cross_transfer (a₀ C₀ : ℝ) (m : ℕ) : ∀ᶠ S in big, ∀ q ν : PTwo ℝ, CloseCross S a₀ C₀ q ν → ∀ x, InRange S ν x → ∀ s : ℝ,
    |condMean unitCoeff q ν x - condMean unitCoeff q S.P x| ≤ (S.L s ^ m)⁻¹ := by
  have c1 := one_le_cellConst
  have lim : Tendsto (fun u : ℝ => cellConst ^ m * (u ^ m * Real.exp (-u))) atTop (𝓝 0) := by
    have e := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (cellConst ^ m)
    rwa [mul_zero] at e
  filter_upwards [big_cells, tendsto_inv_tau.eventually (lim.eventually (gt_mem_nhds one_pos)), tendsto_inv_tau.eventually_ge_atTop 1] with S hc hl hu q ν h x hx s
  obtain ⟨hS, hc⟩ := hc
  have ht := hS.tau_pos
  have l0 := hS.L_pos s
  rcases h with rfl | ⟨-, -, h⟩
  · simp only [sub_self, abs_zero]; positivity
  rcases hx with rfl | hx
  · simp only [sub_self, abs_zero]; positivity
  have hx' := abs_le.1 hx
  refine ((le_add_of_nonneg_right (abs_nonneg _)).trans (h x hx' x hx')).trans ?_
  rw [le_inv_comm₀ (Real.exp_pos _) (by positivity), ← Real.exp_neg, neg_neg]
  have k1 : S.L s ^ m ≤ (cellConst * S.τ⁻¹) ^ m := pow_le_pow_left₀ l0.le (hc.L_le hS s) m
  have k2 : (cellConst * S.τ⁻¹) ^ m ≤ Real.exp S.τ⁻¹ := by
    rw [Real.exp_neg, ← mul_assoc, ← mul_pow, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hl
    exact hl.le
  refine k1.trans (k2.trans (Real.exp_le_exp.2 ?_))
  rw [one_div, ← inv_pow]
  exact le_self_pow₀ hu (by norm_num)

/-- **(sc:crossbound)** for `h ≤ 1/2` and the cross mean of the update -/
theorem cross_bound_low : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big, ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ →
    S.TestLow b₀ q.meas → CloseCross S a₀ C₀ q ν → ∀ x s, IsRank q.meas x s → InRange S ν x →
    (s < 1 → condMean unitCoeff q ν x ≤ S.A s + C / √(S.L s)) ∧ (0 < s → S.Am s - C / √(S.L s) ≤ condMean unitCoeff q ν x) := by
  obtain ⟨C, hC, h⟩ := crossbound_low
  refine ⟨C + 1, by linarith, fun a₀ C₀ => ?_⟩
  filter_upwards [h, cross_transfer a₀ C₀ 1, big_valid, eventually_L (eventually_ge_atTop 1)] with S h h' hS hL q ν b₀ hb ht hc x s hx hr
  have k := abs_le.1 (h' q ν hc x hr s)
  have l1 := hL s
  have e : (S.L s ^ 1)⁻¹ ≤ 1 / √(S.L s) := by
    rw [pow_one, one_div]
    refine inv_anti₀ (Real.sqrt_pos.2 (by linarith)) ?_
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  obtain ⟨h1, h2⟩ := h q b₀ hb ht x s hx
  rw [add_div]
  exact ⟨fun hs => by linarith [h1 hs], fun hs => by linarith [h2 hs]⟩

/-- **(sc:crossbound)** for `h > 1/2` and the cross mean of the update -/
theorem cross_bound_high {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 5 ≤ P₂) : ∃ C : ℝ, 0 < C ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big, ∀ q ν : PTwo ℝ,
    S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → ∀ x s, IsRank q.meas x s → InRange S ν x →
    (s < 1 → condMean unitCoeff q ν x ≤ S.A s + C / S.L s) ∧ (0 < s → S.Am s - C / S.L s ≤ condMean unitCoeff q ν x) := by
  obtain ⟨C, hC, h⟩ := crossbound_high hR hP
  refine ⟨C + 1, by linarith, fun a₀ C₀ => ?_⟩
  filter_upwards [h, cross_transfer a₀ C₀ 1] with S h h' q ν ht hc x s hx hr
  have k := abs_le.1 (h' q ν hc x hr s)
  rw [pow_one, ← one_div] at k
  obtain ⟨h1, h2⟩ := h q ht x s hx
  rw [add_div]
  exact ⟨fun hs => by linarith [h1 hs], fun hs => by linarith [h2 hs]⟩

/-- **(sc:denseright)** with its reflection, for the cross mean of the update -/
theorem dense_right {α : ℝ} (hα : 0 < α) : ∃ η κ D₀ : ℝ, 0 < η ∧ 0 < κ ∧ 0 < D₀ ∧ ∀ a₀ C₀ : ℝ, ∀ᶠ S in big, ∀ q ν : PTwo ℝ,
    CloseCross S a₀ C₀ q ν → ∀ x s, IsRank q.meas x s → S.Interior α s → InRange S ν x →
    (S.A s - η * S.L s ≤ condMean unitCoeff q ν x → κ * S.mu s ≤ q.meas.real (Iic (x + D₀ / S.L s)) - s) ∧
    (condMean unitCoeff q ν x ≤ S.Am s + η * S.L s → κ * S.mu s ≤ s - q.meas.real (Iio (x - D₀ / S.L s))) := by
  obtain ⟨η, κ, D₀, h1, h2, h3, h⟩ := dense_sides hα
  refine ⟨η / 2, κ, D₀, by positivity, h2, h3, fun a₀ C₀ => ?_⟩
  filter_upwards [h, cross_transfer a₀ C₀ 0, eventually_L (eventually_ge_atTop (2 / η))] with S h h' hL q ν hc x s hx hi hr
  have k := abs_le.1 (h' q ν hc x hr s)
  rw [pow_zero, inv_one] at k
  have l1 := hL s
  rw [div_le_iff₀ h1] at l1
  obtain ⟨a, b⟩ := h q x s hx hi
  exact ⟨fun hs => a (by linarith), fun hs => b (by linarith)⟩

/-- the interior ranks belong to positions in the range of (sc:approxC) -/
theorem interior_inRange {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) {α : ℝ} (hα : 0 < α) : ∀ᶠ S in big, ∀ q ν : PTwo ℝ, CloseCross S a₀ C₀ q ν →
    ∀ x s, IsRank q.meas x s → S.Interior α s → InRange S ν x := by
  obtain ⟨-, -, -, -, -, h⟩ := interior_tail ha C₀
  filter_upwards [h α hα, big_valid] with S h hS q ν hc x s hx hi
  rcases hc with rfl | ⟨-, hq, -⟩
  · exact Or.inl rfl
  · have ht := hS.tau_pos
    have : 0 < 1 / S.τ ^ 10 := by positivity
    exact Or.inr (by linarith [h q hq x s hx hi])

/-- the comparison with a constant error at the interior ranks -/
theorem close_crossNear {α η : ℝ} (hα : 0 < α) (hη : 0 < η) {a₀ : ℝ} (ha : 0 < a₀) (C₀ : ℝ) {R₀ : ℝ} (hR : 0 < R₀) {P₂ : ℕ} (hP : 5 ≤ P₂) : ∀ᶠ S in big,
    ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν → S.CrossNear α q ν fun _ => η := by
  obtain ⟨C, hC, h1⟩ := cross_bound_low
  obtain ⟨C', hC', h2⟩ := cross_bound_high hR hP
  filter_upwards [big_valid, h1 a₀ C₀, h2 a₀ C₀, interior_inRange ha C₀ hα, eventually_L (eventually_ge_atTop ((C / η) ^ 2 + C' / η))] with S hS h1 h2 h3 hL
    q ν b₀ hb ht hc x s hx hi
  have ms := hS.mu_pos s
  have p : 0 < α * S.mu s := by positivity
  have i1 := hi.trans (min_le_left _ _)
  have i2 := hi.trans (min_le_right _ _)
  have l1 := hL s
  have l0 := hS.L_pos s
  have q1 : 0 < C' / η := by positivity
  have q2 : 0 < C / η := by positivity
  have hr := h3 q ν hc x s hx hi
  rcases ht with ht | ht
  · obtain ⟨a, b⟩ := h1 q ν b₀ hb ht hc x s hx hr
    have e : C / √(S.L s) ≤ η := by
      rw [div_le_comm₀ (Real.sqrt_pos.2 l0) hη]
      exact Real.le_sqrt_of_sq_le (by linarith)
    exact ⟨(a (by linarith)).trans (by linarith), le_trans (by linarith) (b (by linarith))⟩
  · obtain ⟨a, b⟩ := h2 q ν ht hc x s hx hr
    have e : C' / S.L s ≤ η := by
      rw [div_le_comm₀ l0 hη]; nlinarith [sq_nonneg (C / η)]
    exact ⟨(a (by linarith)).trans (by linarith), le_trans (by linarith) (b (by linarith))⟩

/-- lines 13889–13909: the separation of the cross means of positions whose ranks lie at least six cells apart -/
theorem cross_separation : ∃ c : ℝ, 0 < c ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ᶠ S in big,
    ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ (x z s t : ℝ) (i j : ℕ), IsRank q.meas x s → IsRank q.meas z t → S.InCell i s → S.InCell (i + j) t → 6 ≤ j →
      condMean unitCoeff q ν x ≤ S.P.meas.quantile (S.cut (i + 2)) + 1 ∧
      S.P.meas.quantile (S.cut (i + j - 1)) - 1 ≤ condMean unitCoeff q ν z ∧
      c * (j - 4) * S.K ≤ condMean unitCoeff q ν z - condMean unitCoeff q ν x := by
  obtain ⟨α, hα, h1⟩ := middle_interior
  obtain ⟨a, ha, h2⟩ := cuts_apart
  refine ⟨a, ha, fun a₀ C₀ R₀ ha₀ hR P₂ hP => ?_⟩
  filter_upwards [big_valid, h1, h2, close_crossNear hα one_pos ha₀ C₀ hR hP, tendsto_K.eventually_ge_atTop (2 / a)] with S hS h1 h2 h3 hK q ν b₀ hb ht hc x z s t i j hx hz hi hj h6
  have hν := hc.hasGaussianMoment hS
  have hcr := h3 q ν b₀ hb ht hc
  have hn := hj.1
  have k1 := cross_le_cut hS h1 hν hcr hx hi (by omega)
  have k2 := cut_le_cross hS h1 hν hcr hz (l := i + j - 1) (by rwa [show i + j - 1 + 1 = i + j by omega]) (by omega)
  refine ⟨k1, k2, ?_⟩
  have k3 := h2 (i + 2) (i + j - 1) (by omega) (by omega) (by omega)
  rw [Nat.cast_sub (by omega)] at k3
  push_cast at k3
  rw [div_le_iff₀ ha] at hK
  have : a * S.K * (i + j - 1 - (i + 2)) = a * (j - 4) * S.K + S.K * a := by ring
  linarith

/-- **(sc:spill)**, lines 13864–13919 -/
theorem spill : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a₀ C₀ R₀ : ℝ, 0 < a₀ → 0 < R₀ → ∀ P₂ : ℕ, 5 ≤ P₂ → ∀ᶠ S in big,
    ∀ (q ν : PTwo ℝ) (b₀ : ℝ), 1 / 2 ≤ b₀ → S.TestLow b₀ q.meas ∨ S.TestHigh R₀ P₂ q.meas → CloseCross S a₀ C₀ q ν →
    ∀ h ∈ Ioc (0 : ℝ) 1, ∀ x s D : ℝ, IsRank q.meas x s → 0 ≤ D →
      volume.real {t ∈ Ioo 0 s | mapH q ν h x + h * D ≤ mapT q ν h (q.meas.quantile t)} +
        volume.real {t ∈ Ioo s 1 | mapT q ν h (q.meas.quantile t) ≤ mapH q ν h x - h * D} ≤ C * S.mu s * Real.exp (-c * D ^ 2) := by
  obtain ⟨α, C, hα, hC, H⟩ := spill_count
  refine ⟨1 / 4, C, by norm_num, hC, fun a₀ C₀ R₀ ha₀ hR P₂ hP => ?_⟩
  filter_upwards [big_valid, H, close_crossNear hα one_pos ha₀ C₀ hR hP, spread_high hR (by omega : 2 ≤ P₂)] with S hS H h3 hsp q ν b₀ hb ht hc h hh x s D hx hD
  have hq : S.Spread q.meas 3 := by
    rcases ht with ht | ht
    · exact spread_low S hS q.meas hb ht
    · exact hsp q.meas ht
  have := H q ν hq (hc.hasGaussianMoment hS) (h3 q ν b₀ hb ht hc) h hh x s D hx hD
  rwa [show -(1 / 4) * D ^ 2 = -D ^ 2 / 4 by ring]

end RankData
end SGF

module
public import SinkhornGradientFlow.Independent.LooseCells
import SinkhornGradientFlow.Quantizer.Balanced

/-! # N300: the cuts and the second end converge with the target (manuscript, l. 13514–13530)

Optimal partitions converge by compactness and uniqueness. Hence the residuals converge at fixed ends, and their strict signs on the two sides of `b(a)`
enclose `b⁽ⁱ⁾(aᵢ)`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText
open SGF.RankData

namespace Conv

variable {U : ℕ → ℝ → ℝ} {p : ℕ → PTwo ℝ} {U₀ : ℝ → ℝ} {p₀ : PTwo ℝ} (h : Conv U p U₀ p₀)
include h

/-- optimal partitions converge if the endpoints do -/
theorem tendsto_cuts {a' b' : ℕ → EReal} {a b : EReal} (ha : Tendsto a' atTop (𝓝 a)) (hb : Tendsto b' atTop (𝓝 b)) (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {X : ℕ → ℕ → EReal} (hX : ∀ᶠ i in atTop, IsOptimalPartition (p i).meas (a' i) (b' i) N (X i)) {x : ℕ → EReal}
    (hx : IsOptimalPartition p₀.meas a b N x) : ∀ j ≤ N, Tendsto (fun i => X i j) atTop (𝓝 (x j)) :=
  tendsto_cuts_of_cellError (p' := fun i => (p i).meas) (p := p₀.meas) (fun _ hg _ _ _ _ hu hv huv h0 => h.tendsto_cellError hg hu hv huv h0) ha hb hab hN hX
    fun _ hy => h.limit.potential.lloyd_unique h.limit.strictConvexOn (h.limit.potential.optimal_isLloyd hab hy) (h.limit.potential.optimal_isLloyd hab hx)

theorem tendsto_residMin {N : ℕ} (hN : 2 ≤ N) {a : ℕ → ℝ} {a₀ b : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (hab : a₀ < b) :
    Tendsto (fun i => residMin (p i).meas N (a i) b) atTop (𝓝 (residMin p₀.meas N a₀ b)) := by
  have ha' : Tendsto (fun i => (a i : EReal)) atTop (𝓝 (a₀ : EReal)) := (continuous_coe_real_ereal.tendsto a₀).comp ha
  have hab' : (a₀ : EReal) < b := EReal.coe_lt_coe_iff.2 hab
  have hlt : ∀ᶠ i in atTop, (a i : EReal) < b := ha'.eventually (gt_mem_nhds hab')
  have hp := h.limit.potential
  have k := h.tendsto_cuts ha' (tendsto_const_nhds (x := (b : EReal))) hab' (by omega : 1 ≤ N)
    (hlt.mono fun i hi => (h.loose i).potential.optCuts_optimal hi.le (by omega)) (hp.optCuts_optimal hab'.le (by omega))
  have l0 := hp.optCuts_lloyd hab' (by omega : 1 ≤ N)
  have l1 : (a₀ : EReal) < optCuts p₀.meas N a₀ b 1 := by have := l0.2.2.1 0 (by omega); rwa [l0.1] at this
  have l2 : optCuts p₀.meas N a₀ b (N - 1) < b := by
    have := l0.2.2.1 (N - 1) (by omega); rwa [Nat.sub_add_cancel (by omega), l0.2.1] at this
  have m1 : ∀ᶠ i in atTop, (a i : EReal) ≤ optCuts (p i).meas N (a i) b 1 := hlt.mono fun i hi => by
    have l := (h.loose i).potential.optCuts_lloyd hi (by omega : 1 ≤ N)
    have := l.2.2.1 0 (by omega); rw [l.1] at this; exact this.le
  have m2 : ∀ᶠ i in atTop, optCuts (p i).meas N (a i) b (N - 1) ≤ b := hlt.mono fun i hi => by
    have l := (h.loose i).potential.optCuts_lloyd hi (by omega : 1 ≤ N)
    have := l.2.2.1 (N - 1) (by omega); rw [Nat.sub_add_cancel (by omega), l.2.1] at this; exact this.le
  have c1 := h.tendsto_cellMean le_rfl tendsto_const_nhds ha' (.of_forall fun _ => bot_le) (EReal.bot_lt_coe a₀)
  have c2 := h.tendsto_cellMean le_rfl ha' (k 1 (by omega)) m1 l1
  have c3 := h.tendsto_cellMean le_rfl (k (N - 1) (by omega)) tendsto_const_nhds m2 l2
  have c4 := h.tendsto_cellMean le_rfl (tendsto_const_nhds (x := (b : EReal))) tendsto_const_nhds (.of_forall fun _ => le_top) (EReal.coe_lt_top b)
  exact ((c1.add c2).sub (ha.const_mul 2)).min ((c3.add c4).sub_const (2 * b)).neg

end Conv

/-- **l. 13515–13521**: the cuts and their ranks -/
theorem cuts_converge {U : ℕ → ℝ → ℝ} {p : ℕ → PTwo ℝ} {U₀ : ℝ → ℝ} {p₀ : PTwo ℝ} (h : Conv U p U₀ p₀) {n : ℕ} (hn : 3 ≤ n) {z : ℕ → ℕ → EReal} {z₀ : ℕ → EReal}
    (hz : ∀ i, IsOptimalPartition (p i).meas ⊥ ⊤ n (z i)) (hz₀ : IsOptimalPartition p₀.meas ⊥ ⊤ n z₀) : ∀ j ≤ n,
      Tendsto (fun i => z i j) atTop (𝓝 (z₀ j)) ∧ Tendsto (fun i => rankOf (p i).meas (z i j)) atTop (𝓝 (rankOf p₀.meas (z₀ j))) := by
  have k := h.tendsto_cuts tendsto_const_nhds tendsto_const_nhds bot_lt_top (by omega) (.of_forall hz) hz₀
  exact fun j hj => ⟨k j hj, h.tendsto_rankOf le_rfl (k j hj)⟩

theorem rankOf_first_mem {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U) {n : ℕ} (hn : 3 ≤ n) {z : ℕ → EReal} (hz : IsOptimalPartition p.meas ⊥ ⊤ n z) :
    rankOf p.meas (z 1) ∈ Ioo (0 : ℝ) 1 := by
  have l := hp.optimal_isLloyd bot_lt_top hz
  have k1 := l.2.2.1 0 (by omega)
  have k2 := l.2.2.1 1 (by omega)
  constructor
  · rw [← rankOf_bot p.meas]; rw [l.1] at k1; exact hp.strictMono_rankOf k1
  · rw [← rankOf_top p.meas]; exact hp.strictMono_rankOf (k2.trans_le le_top)

/-- **l. 13522–13530**: `b(a)` is the zero of `min(𝓡₁(a,·), -𝓡₂(a,·))`, with the strict signs on both sides, and depends continuously on the target -/
theorem second_end_converge {U : ℕ → ℝ → ℝ} {p : ℕ → PTwo ℝ} {U₀ : ℝ → ℝ} {p₀ : PTwo ℝ} (h : Conv U p U₀ p₀) {n : ℕ} (hn : 3 ≤ n) {z : ℕ → ℕ → EReal} {z₀ : ℕ → EReal}
    (hz : ∀ i, IsOptimalPartition (p i).meas ⊥ ⊤ n (z i)) (hz₀ : IsOptimalPartition p₀.meas ⊥ ⊤ n z₀) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : ∀ i, a i = (p i).meas.quantile (θ * rankOf (p i).meas (z i 1))) (ha₀ : a₀ = p₀.meas.quantile (θ * rankOf p₀.meas (z₀ 1)))
    (hb : ∀ i, IsLeast {b' : ℝ | z i (n - 1) ≤ b' ∧ ∃ x, ResidualsHold (p i).meas n (a i) b' x} (b i))
    (hb₀ : IsLeast {b' : ℝ | z₀ (n - 1) ≤ b' ∧ ∃ x, ResidualsHold p₀.meas n a₀ b' x} b₀) :
    Tendsto a atTop (𝓝 a₀) ∧
    (∀ b' : ℝ, z₀ (n - 1) < b' → b' < b₀ → residMin p₀.meas (n - 1) a₀ b' < 0) ∧ (∀ b' : ℝ, b₀ < b' → 0 < residMin p₀.meas (n - 1) a₀ b') ∧
    Tendsto b atTop (𝓝 b₀) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hN : 2 ≤ N := by omega
  simp only [Nat.add_sub_cancel] at *
  have hc := cuts_converge h hn hz hz₀
  -- the first end
  have fst {q : PTwo ℝ} {V : ℝ → ℝ} (hq : IsLoose V q) {w : ℕ → EReal} (hw : IsOptimalPartition q.meas ⊥ ⊤ (N + 1) w) {x : ℝ}
      (hx : x = q.meas.quantile (θ * rankOf q.meas (w 1))) : rankOf q.meas x = θ * rankOf q.meas (w 1) ∧ (x : EReal) < w 1 := by
    have r := rankOf_first_mem hq.potential hn hw
    have e : rankOf q.meas x = θ * rankOf q.meas (w 1) := by
      rw [hx]; exact hq.potential.rankOf_quantile (mul_pos hθ.1 r.1) (by nlinarith [hθ.1, hθ.2, r.1, r.2])
    refine ⟨e, hq.potential.strictMono_rankOf.lt_iff_lt.1 ?_⟩
    rw [e]; nlinarith [hθ.1, hθ.2, r.1, r.2]
  have f0 := fst h.limit hz₀ ha₀
  have fi (i : ℕ) := fst (h.loose i) (hz i) (ha i)
  have la : Tendsto a atTop (𝓝 a₀) := by
    have k : Tendsto (fun i => rankOf (p i).meas (a i)) atTop (𝓝 (rankOf p₀.meas a₀)) := by
      rw [f0.1]; exact ((hc 1 (by omega)).2.const_mul θ).congr fun i => (fi i).1.symm
    exact EReal.isEmbedding_coe.tendsto_nhds_iff.2 (h.tendsto_of_rankOf k)
  -- the zero of the residuals
  have zer {q : PTwo ℝ} {V : ℝ → ℝ} (hq : IsLoose V q) {w : ℕ → EReal} (hw : IsOptimalPartition q.meas ⊥ ⊤ (N + 1) w) {x y : ℝ}
      (hx : (x : EReal) < w 1) (hy : IsLeast {b' : ℝ | w N ≤ b' ∧ ∃ x', ResidualsHold q.meas (N + 1) x b' x'} y) :
      w N < y ∧ residMin q.meas N x y = 0 := by
    obtain ⟨⟨h1, x', h2⟩, h3⟩ := hy
    exact hq.potential.residMin_eq_zero_of_least hq.strictConvexOn hN (hq.potential.optimal_isLloyd bot_lt_top hw) hx h1 h2
      fun b' x'' h4 h5 => h3 ⟨h4, x'', h5⟩
  have mid {q : PTwo ℝ} {V : ℝ → ℝ} (hq : IsLoose V q) {w : ℕ → EReal} (hw : IsOptimalPartition q.meas ⊥ ⊤ (N + 1) w) : w 1 ≤ w N := by
    have k (j : ℕ) (hj : 1 ≤ j) : j ≤ N → w 1 ≤ w j := by
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih => exact fun hj => (ih (by omega)).trans (hw.1.2.2 j (by omega))
    exact k N (by omega) le_rfl
  have z0 := zer h.limit hz₀ f0.2 hb₀
  have lt0 : (a₀ : EReal) < z₀ N := f0.2.trans_le (mid h.limit hz₀)
  have s1 (b' : ℝ) (h1 : z₀ N < b') (h2 : b' < b₀) : residMin p₀.meas N a₀ b' < 0 := by
    rw [← z0.2]
    exact h.limit.potential.residMin_mono h.limit.strictConvexOn hN (EReal.coe_lt_coe_iff.1 (lt0.trans h1)) h2
  have s2 (b' : ℝ) (h2 : b₀ < b') : 0 < residMin p₀.meas N a₀ b' := by
    rw [← z0.2]
    exact h.limit.potential.residMin_mono h.limit.strictConvexOn hN (EReal.coe_lt_coe_iff.1 (lt0.trans z0.1)) h2
  refine ⟨la, s1, s2, ?_⟩
  have lz := (hc N (by omega)).1
  refine tendsto_order.2 ⟨fun c hcb => ?_, fun c hcb => ?_⟩
  · obtain ⟨d, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt z0.1 (EReal.coe_lt_coe_iff.2 hcb))
    have hd1 := (le_max_left _ _).trans_lt h1
    have hd2 := EReal.coe_lt_coe_iff.1 ((le_max_right _ _).trans_lt h1)
    have hd3 := EReal.coe_lt_coe_iff.1 h2
    have k := h.tendsto_residMin hN la (EReal.coe_lt_coe_iff.1 (lt0.trans hd1))
    filter_upwards [k.eventually (gt_mem_nhds (s1 d hd1 hd3))] with i hi
    by_contra hn
    have zi := zer (h.loose i) (hz i) (fi i).2 (hb i)
    have hab : a i < b i := EReal.coe_lt_coe_iff.1 (((fi i).2.trans_le (mid (h.loose i) (hz i))).trans zi.1)
    have := (h.loose i).potential.residMin_mono (h.loose i).strictConvexOn hN hab (show b i < d by linarith)
    linarith [zi.2]
  · obtain ⟨d, h1, h2⟩ := exists_between hcb
    have k := h.tendsto_residMin hN la (EReal.coe_lt_coe_iff.1 (lt0.trans (z0.1.trans (EReal.coe_lt_coe_iff.2 h1))))
    have ad : a₀ < d := EReal.coe_lt_coe_iff.1 (lt0.trans (z0.1.trans (EReal.coe_lt_coe_iff.2 h1)))
    filter_upwards [k.eventually (lt_mem_nhds (s2 d h1)), la.eventually (gt_mem_nhds ad)] with i hi hab
    by_contra hn
    have zi := zer (h.loose i) (hz i) (fi i).2 (hb i)
    have := (h.loose i).potential.residMin_mono (h.loose i).strictConvexOn hN hab (show d < b i by linarith)
    linarith [zi.2]

end SGF.LimitText

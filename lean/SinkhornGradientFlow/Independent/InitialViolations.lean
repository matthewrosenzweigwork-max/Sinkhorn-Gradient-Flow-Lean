module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Independent.OrbitLimit
import SinkhornGradientFlow.Independent.InitialGaps

/-! # N301: violations cannot persist along a convergent subsequence (manuscript, l. 13576–13623)

The particle and population laws converge to the same law. The population satisfies (sc:test) and (sc:terminal-ranks) with the same data and
twice the slack, so each kind of violation by the particles happens only finitely often -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.SampleText
open SGF.RankData SGF.OrbitLimit

/-- the violations of the short intervals at `h ≤ 1/2` cannot persist -/
theorem no_low {q qp : ℕ → PTwo ℝ} {r : PTwo ℝ} (hq : Tendsto (fun i => (q i : ProbabilityMeasure ℝ)) atTop (𝓝 r))
    (hp : Tendsto (fun i => (qp i : ProbabilityMeasure ℝ)) atTop (𝓝 r)) [NullSingletonClass r.meas] [r.meas.IsOpenPosMeasure]
    (S : ℕ → RankData) {c0 ρ : ℝ} {P₁ : ℕ} (hc0 : 0 < c0)
    (gap1 : ∀ i, ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → v ≤ 1 → (S i).F u < v → c0 ≤ v - u)
    (gap2 : ∀ i, ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → 0 ≤ v → u < (S i).Fm v → c0 ≤ v - u)
    (pop : ∀ i, (S i).ShortIntervals False 1 ρ (P₁ + 1) (qp i).meas)
    (bad : ∀ i, ¬(S i).ShortIntervals False (1 / 2) (ρ / 2) P₁ (q i).meas) : False := by
  have w (i : ℕ) : ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
      Metric.ediam ((q i).meas.quantile '' Ioo u v) ≤ ENNReal.ofReal (1 / 2) ∧ ¬(v ≤ (S i).F u ∧ (S i).Fm v ≤ u) := by
    have := bad i
    simp only [ShortIntervals, not_forall] at this
    obtain ⟨u, v, u0, uv, v1, w, w0, hw, k⟩ := this
    have k1 : w ≤ 1 / 2 ∧ ¬(v ≤ (S i).F u ∧ (S i).Fm v ≤ u) := by
      by_contra hc
      exact k ⟨fun _ h => by_contra fun h' => hc ⟨h, h'⟩, fun h => h.elim⟩
    exact ⟨u, v, u0, uv, v1, hw ▸ ENNReal.ofReal_le_ofReal k1.1, k1.2⟩
  choose u v u0 uv v1 hd hbad using w
  have gap (i : ℕ) : c0 ≤ v i - u i := by
    rcases not_and_or.1 (hbad i) with k | k
    · exact gap1 i _ _ (u0 i) ((uv i).le.trans (v1 i)) (v1 i) (not_le.1 k)
    · exact gap2 i _ _ (u0 i) (v1 i) ((u0 i).trans (uv i).le) (not_le.1 k)
  obtain ⟨φ, φm, d, d0, h⟩ := interval_limit hq hp hc0 (by norm_num) u0 v1 gap hd
  obtain ⟨i, i1, i2⟩ := (h (1 / 4) (by norm_num)).exists
  have d12 : d - 1 / 4 ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 (i1.trans (hd _))
  have fin : Metric.ediam ((qp (φ i)).meas.quantile '' Ioo (u (φ i)) (v (φ i))) ≠ ⊤ :=
    (i2.trans_lt ENNReal.ofReal_lt_top).ne
  have w1 : (Metric.ediam ((qp (φ i)).meas.quantile '' Ioo (u (φ i)) (v (φ i)))).toReal ≤ 1 :=
    (ENNReal.toReal_le_of_le_ofReal (by linarith) i2).trans (by linarith)
  exact hbad (φ i) (((pop (φ i)) _ _ (u0 _) (uv _) (v1 _) _ ENNReal.toReal_nonneg (ENNReal.ofReal_toReal fin).symm).1
    not_false w1)

/-- the violations of the short intervals at `h > 1/2` cannot persist -/
theorem no_high {q qp : ℕ → PTwo ℝ} {r : PTwo ℝ} (hq : Tendsto (fun i => (q i : ProbabilityMeasure ℝ)) atTop (𝓝 r))
    (hp : Tendsto (fun i => (qp i : ProbabilityMeasure ℝ)) atTop (𝓝 r)) [NullSingletonClass r.meas] [r.meas.IsOpenPosMeasure]
    (S : ℕ → RankData) (hS : ∀ i, (S i).Valid) {c0 ρ Lmax : ℝ} {P₁ : ℕ} (hc0 : 0 < c0) (ρ0 : 0 < ρ) (L8 : 8 ≤ Lmax)
    (hL : ∀ i s, 8 ≤ (S i).L s ∧ (S i).L s ≤ Lmax)
    (gap1 : ∀ i, ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → v ≤ 1 → (S i).F u < v → c0 ≤ v - u)
    (gap2 : ∀ i, ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → 0 ≤ v → u < (S i).Fm v → c0 ≤ v - u)
    (pop : ∀ i, (S i).ShortIntervals True 1 ρ (P₁ + 1) (qp i).meas)
    (bad : ∀ i, ¬(S i).ShortIntervals True (1 / 2) (ρ / 2) P₁ (q i).meas) : False := by
  have w (i : ℕ) : ∃ u v w : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ 0 ≤ w ∧
      Metric.ediam ((q i).meas.quantile '' Ioo u v) = ENNReal.ofReal w ∧
      ((w ≤ ρ / 2 * (S i).L u ∧ (S i).F u + (S i).mu u * (S i).L u ^ (-(P₁ : ℤ)) * w < v) ∨
        (w ≤ ρ / 2 * (S i).L v ∧ u < (S i).Fm v - (S i).mu v * (S i).L v ^ (-(P₁ : ℤ)) * w)) := by
    have := bad i
    simp only [ShortIntervals, not_forall] at this
    obtain ⟨u, v, u0, uv, v1, w, w0, hw, k⟩ := this
    refine ⟨u, v, w, u0, uv, v1, w0, hw, ?_⟩
    by_contra hc
    rw [not_or, not_and, not_and, not_lt, not_lt] at hc
    exact k ⟨fun h => absurd trivial h, fun _ => hc⟩
  choose u v w u0 uv v1 w0 hw hbad using w
  have nn (i : ℕ) (s : ℝ) (k : ℕ) : 0 ≤ (S i).mu s * (S i).L s ^ (-(k : ℤ)) * w i :=
    mul_nonneg (mul_nonneg ((hS i).mu_pos s).le (zpow_nonneg ((hS i).L_pos s).le _)) (w0 i)
  have gap (i : ℕ) : c0 ≤ v i - u i := by
    rcases hbad i with ⟨-, k⟩ | ⟨-, k⟩
    · exact gap1 i _ _ (u0 i) ((uv i).le.trans (v1 i)) (v1 i) (by linarith [nn i (u i) P₁])
    · exact gap2 i _ _ (u0 i) (v1 i) ((u0 i).trans (uv i).le) (by linarith [nn i (v i) P₁])
  have wR (i : ℕ) : w i ≤ ρ / 2 * Lmax := by
    rcases hbad i with ⟨k, -⟩ | ⟨k, -⟩
    · exact k.trans (mul_le_mul_of_nonneg_left (hL i _).2 (by linarith))
    · exact k.trans (mul_le_mul_of_nonneg_left (hL i _).2 (by linarith))
  have R0 : 0 ≤ ρ / 2 * Lmax := by
    have : 0 ≤ Lmax := by linarith
    positivity
  obtain ⟨φ, φm, d, d0, h⟩ := interval_limit hq hp hc0 R0 u0 v1 gap
    fun i => (hw i).trans_le (ENNReal.ofReal_le_ofReal (wR i))
  obtain ⟨i, i1, i2⟩ := (h (d / 4) (by linarith)).exists
  set k := φ i with hk
  rw [hw] at i1
  have wl : d - d / 4 ≤ w k := (ENNReal.ofReal_le_ofReal_iff (w0 k)).1 i1
  have fin : Metric.ediam ((qp k).meas.quantile '' Ioo (u k) (v k)) ≠ ⊤ := (i2.trans_lt ENNReal.ofReal_lt_top).ne
  set w' := (Metric.ediam ((qp k).meas.quantile '' Ioo (u k) (v k))).toReal with hw'
  have wu : w' ≤ d + d / 4 := ENNReal.toReal_le_of_le_ofReal (by linarith) i2
  have P := ((pop k) _ _ (u0 _) (uv _) (v1 _) w' ENNReal.toReal_nonneg (ENNReal.ofReal_toReal fin).symm).2 trivial
  have pw (s : ℝ) : (S k).mu s * (S k).L s ^ (-((P₁ + 1 : ℕ) : ℤ)) * w' =
      (S k).mu s * (S k).L s ^ (-(P₁ : ℤ)) * (w' / (S k).L s) := by
    have L0 := ((hS k).L_pos s).ne'
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ L0, zpow_neg_one]
    ring
  have key (s : ℝ) : w' / (S k).L s ≤ w k := by
    have L8' := (hL k s).1
    rw [div_le_iff₀ ((hS k).L_pos s)]
    have := mul_le_mul_of_nonneg_left L8' (w0 k)
    linarith
  have le (s : ℝ) : (S k).mu s * (S k).L s ^ (-((P₁ + 1 : ℕ) : ℤ)) * w' ≤ (S k).mu s * (S k).L s ^ (-(P₁ : ℤ)) * w k := by
    rw [pw]
    exact mul_le_mul_of_nonneg_left (key s)
      (mul_nonneg ((hS k).mu_pos s).le (zpow_nonneg ((hS k).L_pos s).le _))
  have fits (s : ℝ) (hs : w k ≤ ρ / 2 * (S k).L s) : w' ≤ ρ * (S k).L s := by
    have e : ρ / 2 * (S k).L s = ρ * (S k).L s / 2 := by ring
    linarith
  rcases hbad k with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have := P.1 (fits _ k1)
    linarith [le (u k)]
  · have := P.2 (fits _ k1)
    linarith [le (v k)]

/-- the violations of (sc:terminal-ranks) at the top end cannot persist -/
theorem no_top {q qp : ℕ → PTwo ℝ} {r : PTwo ℝ} (hq : Tendsto (fun i => (q i : ProbabilityMeasure ℝ)) atTop (𝓝 r))
    (hp : Tendsto (fun i => (qp i : ProbabilityMeasure ℝ)) atTop (𝓝 r)) [NullSingletonClass r.meas] [r.meas.IsOpenPosMeasure]
    (a l : ℕ → ℝ) (A : ℕ → ℝ) {c0 Lmax κ₀ : ℝ} {H₁ : ℕ} (hc0 : 0 < c0) (κ0 : 0 < κ₀) (H1 : 1 ≤ H₁)
    (ha : ∀ i, c0 ≤ a i ∧ c0 ≤ 1 - a i) (hl : ∀ i, 8 ≤ l i ∧ l i ≤ Lmax)
    (pop : ∀ i, ¬(Metric.ediam ((qp i).meas.quantile '' Ioo (a i) (1 - 4 * ((1 - a i) * l i ^ (-(H₁ : ℤ))))) ≤
        ENNReal.ofReal (2 / l i) ∧ (qp i).meas.quantile (1 - (1 - a i) * l i ^ (-(H₁ : ℤ))) ≤ A i + 2 * κ₀ * l i))
    (bad : ∀ i, Metric.ediam ((q i).meas.quantile '' Ioo (a i) (1 - 4 * ((1 - a i) * l i ^ (-(H₁ : ℤ))))) ≤
        ENNReal.ofReal (1 / l i) ∧ (q i).meas.quantile (1 - (1 - a i) * l i ^ (-(H₁ : ℤ))) ≤ A i + 1 * κ₀ * l i) : False := by
  obtain ⟨⟨a0, l0⟩, hmem, φ, φm, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun i => (a i, l i))
    (s := Icc c0 (1 - c0) ×ˢ Icc 8 Lmax) fun i => ⟨⟨(ha i).1, by linarith [(ha i).2]⟩, ⟨(hl i).1, (hl i).2⟩⟩
  have ta : Tendsto (fun i => a (φ i)) atTop (𝓝 a0) := hlim.fst_nhds
  have tl : Tendsto (fun i => l (φ i)) atTop (𝓝 l0) := hlim.snd_nhds
  have l8 : 8 ≤ l0 := hmem.2.1
  have l00 : 0 < l0 := by linarith
  set η : ℕ → ℝ := fun i => (1 - a i) * l i ^ (-(H₁ : ℤ)) with hη
  set η0 := (1 - a0) * l0 ^ (-(H₁ : ℤ)) with hη0
  have tη : Tendsto (fun i => η (φ i)) atTop (𝓝 η0) :=
    (ta.const_sub 1).mul (tl.zpow₀ _ (Or.inl l00.ne'))
  have zp (x : ℝ) (hx : 8 ≤ x) : 0 < x ^ (-(H₁ : ℤ)) ∧ x ^ (-(H₁ : ℤ)) ≤ 1 / 8 := by
    have x0 : 0 < x := by linarith
    refine ⟨zpow_pos x0 _, ?_⟩
    rw [zpow_neg, zpow_natCast, one_div]
    refine inv_anti₀ (by norm_num) (hx.trans ?_)
    exact le_self_pow₀ (by linarith) (by omega)
  have ηb (i : ℕ) : 0 < η i ∧ η i ≤ (1 - a i) / 8 := by
    have z := zp _ (hl i).1
    have p : 0 < 1 - a i := by linarith [(ha i).2]
    exact ⟨mul_pos p z.1, (mul_le_mul_of_nonneg_left z.2 p.le).trans (le_of_eq (by ring))⟩
  have gap (i : ℕ) : c0 / 2 ≤ 1 - 4 * η (φ i) - a (φ i) := by
    linarith [(ηb (φ i)).2, (ha (φ i)).2]
  obtain ⟨ψ, ψm, d, d0, h⟩ := interval_limit (hq.comp φm.tendsto_atTop) (hp.comp φm.tendsto_atTop) (u := fun i => a (φ i))
    (v := fun i => 1 - 4 * η (φ i)) (c0 := c0 / 2) (R := 1 / 8) (by positivity) (by norm_num)
    (fun i => by linarith [(ha (φ i)).1]) (fun i => by linarith [(ηb (φ i)).1]) gap
    fun i => (bad (φ i)).1.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by norm_num) (hl _).1))
  have tl' := tl.comp ψm.tendsto_atTop
  have dl : d ≤ 1 / l0 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    have t1 : Tendsto (fun i => 1 / l (φ (ψ i))) atTop (𝓝 (1 / l0)) := tendsto_const_nhds.div tl' l00.ne'
    obtain ⟨i, i1, i2⟩ := ((h (e / 2) (by linarith)).and
      (t1.eventually_lt_const (show 1 / l0 < 1 / l0 + e / 2 by linarith))).exists
    have p : 0 < l (φ (ψ i)) := by linarith [(hl (φ (ψ i))).1]
    have := (ENNReal.ofReal_le_ofReal_iff (one_div_pos.2 p).le).1 (i1.1.trans (bad _).1)
    linarith
  -- the two quantiles at `1 - η` have the same limit
  have η00 : η0 ∈ Ioo (0 : ℝ) 1 := by
    have z := zp _ l8
    have p : 0 < 1 - a0 := by linarith [hmem.1.2]
    refine ⟨mul_pos p z.1, ?_⟩
    have k1 := mul_le_mul_of_nonneg_left z.2 p.le
    have k2 : (1 - a0) * (1 / 8) < 1 := by linarith [hmem.1.1]
    exact k1.trans_lt k2
  have m1 : 1 - η0 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [η00.2], by linarith [η00.1]⟩
  have tη' := (tη.comp ψm.tendsto_atTop).const_sub 1
  have A1 := (tendsto_quantiles ((hq.comp φm.tendsto_atTop).comp ψm.tendsto_atTop) tη' m1).1
  have B1 := (tendsto_quantiles ((hp.comp φm.tendsto_atTop).comp ψm.tendsto_atTop) tη' m1).1
  have dq := B1.sub A1
  rw [sub_self] at dq
  have t2 : Tendsto (fun i => 2 / l (φ (ψ i))) atTop (𝓝 (2 / l0)) := tendsto_const_nhds.div tl' l00.ne'
  set e := 1 / l0 / 4 with he
  have e0 : 0 < e := by positivity
  have e2 : d + e < 2 / l0 := by
    have k1 : 2 / l0 = 1 / l0 + 1 / l0 := by ring
    have k2 : 0 < 1 / l0 := one_div_pos.2 l00
    rw [k1, he]; linarith
  obtain ⟨i, i1, i2, i3⟩ := ((h e e0).and ((t2.eventually_const_lt e2).and
    (dq.eventually_lt_const (show (0 : ℝ) < 8 * κ₀ by positivity)))).exists
  refine pop (φ (ψ i)) ⟨i1.2.trans (ENNReal.ofReal_le_ofReal i2.le), ?_⟩
  have b := (bad (φ (ψ i))).2
  have k := mul_le_mul_of_nonneg_left (hl (φ (ψ i))).1 κ0.le
  have j3 : (qp (φ (ψ i))).meas.quantile (1 - η (φ (ψ i))) - (q (φ (ψ i))).meas.quantile (1 - η (φ (ψ i))) < 8 * κ₀ := i3
  have b' : (q (φ (ψ i))).meas.quantile (1 - η (φ (ψ i))) ≤ A (φ (ψ i)) + 1 * κ₀ * l (φ (ψ i)) := b
  change (qp (φ (ψ i))).meas.quantile (1 - η (φ (ψ i))) ≤ A (φ (ψ i)) + 2 * κ₀ * l (φ (ψ i))
  linarith

/-- the violations of (sc:terminal-ranks) at the bottom end cannot persist -/
theorem no_bot {q qp : ℕ → PTwo ℝ} {r : PTwo ℝ} (hq : Tendsto (fun i => (q i : ProbabilityMeasure ℝ)) atTop (𝓝 r))
    (hp : Tendsto (fun i => (qp i : ProbabilityMeasure ℝ)) atTop (𝓝 r)) [NullSingletonClass r.meas] [r.meas.IsOpenPosMeasure]
    (a l : ℕ → ℝ) (A : ℕ → ℝ) {c0 Lmax κ₀ : ℝ} {H₁ : ℕ} (hc0 : 0 < c0) (κ0 : 0 < κ₀) (H1 : 1 ≤ H₁)
    (ha : ∀ i, c0 ≤ a i ∧ c0 ≤ 1 - a i) (hl : ∀ i, 8 ≤ l i ∧ l i ≤ Lmax)
    (pop : ∀ i, ¬(Metric.ediam ((qp i).meas.quantile '' Ioo (4 * (a i * l i ^ (-(H₁ : ℤ)))) (a i)) ≤
        ENNReal.ofReal (2 / l i) ∧ A i - 2 * κ₀ * l i ≤ (qp i).meas.upperQuantile (a i * l i ^ (-(H₁ : ℤ)))))
    (bad : ∀ i, Metric.ediam ((q i).meas.quantile '' Ioo (4 * (a i * l i ^ (-(H₁ : ℤ)))) (a i)) ≤
        ENNReal.ofReal (1 / l i) ∧ A i - 1 * κ₀ * l i ≤ (q i).meas.upperQuantile (a i * l i ^ (-(H₁ : ℤ)))) : False := by
  obtain ⟨⟨a0, l0⟩, hmem, φ, φm, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun i => (a i, l i))
    (s := Icc c0 (1 - c0) ×ˢ Icc 8 Lmax) fun i => ⟨⟨(ha i).1, by linarith [(ha i).2]⟩, ⟨(hl i).1, (hl i).2⟩⟩
  have ta : Tendsto (fun i => a (φ i)) atTop (𝓝 a0) := hlim.fst_nhds
  have tl : Tendsto (fun i => l (φ i)) atTop (𝓝 l0) := hlim.snd_nhds
  have l8 : 8 ≤ l0 := hmem.2.1
  have l00 : 0 < l0 := by linarith
  set η : ℕ → ℝ := fun i => a i * l i ^ (-(H₁ : ℤ)) with hη
  set η0 := a0 * l0 ^ (-(H₁ : ℤ)) with hη0
  have tη : Tendsto (fun i => η (φ i)) atTop (𝓝 η0) := ta.mul (tl.zpow₀ _ (Or.inl l00.ne'))
  have zp (x : ℝ) (hx : 8 ≤ x) : 0 < x ^ (-(H₁ : ℤ)) ∧ x ^ (-(H₁ : ℤ)) ≤ 1 / 8 := by
    have x0 : 0 < x := by linarith
    refine ⟨zpow_pos x0 _, ?_⟩
    rw [zpow_neg, zpow_natCast, one_div]
    refine inv_anti₀ (by norm_num) (hx.trans ?_)
    exact le_self_pow₀ (by linarith) (by omega)
  have ηb (i : ℕ) : 0 < η i ∧ η i ≤ a i / 8 := by
    have z := zp _ (hl i).1
    have p : 0 < a i := hc0.trans_le (ha i).1
    exact ⟨mul_pos p z.1, (mul_le_mul_of_nonneg_left z.2 p.le).trans (le_of_eq (by ring))⟩
  have gap (i : ℕ) : c0 / 2 ≤ a (φ i) - 4 * η (φ i) := by
    linarith [(ηb (φ i)).2, (ha (φ i)).1]
  obtain ⟨ψ, ψm, d, d0, h⟩ := interval_limit (hq.comp φm.tendsto_atTop) (hp.comp φm.tendsto_atTop)
    (u := fun i => 4 * η (φ i)) (v := fun i => a (φ i)) (c0 := c0 / 2) (R := 1 / 8) (by positivity) (by norm_num)
    (fun i => by linarith [(ηb (φ i)).1]) (fun i => by linarith [(ha (φ i)).2]) gap
    fun i => (bad (φ i)).1.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by norm_num) (hl _).1))
  have tl' := tl.comp ψm.tendsto_atTop
  have dl : d ≤ 1 / l0 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    have t1 : Tendsto (fun i => 1 / l (φ (ψ i))) atTop (𝓝 (1 / l0)) := tendsto_const_nhds.div tl' l00.ne'
    obtain ⟨i, i1, i2⟩ := ((h (e / 2) (by linarith)).and
      (t1.eventually_lt_const (show 1 / l0 < 1 / l0 + e / 2 by linarith))).exists
    have p : 0 < l (φ (ψ i)) := by linarith [(hl (φ (ψ i))).1]
    have := (ENNReal.ofReal_le_ofReal_iff (one_div_pos.2 p).le).1 (i1.1.trans (bad _).1)
    linarith
  have η00 : η0 ∈ Ioo (0 : ℝ) 1 := by
    have z := zp _ l8
    have p : 0 < a0 := hc0.trans_le hmem.1.1
    refine ⟨mul_pos p z.1, ?_⟩
    have k1 := mul_le_mul_of_nonneg_left z.2 p.le
    have k2 : a0 * (1 / 8) < 1 := by linarith [hmem.1.2]
    exact k1.trans_lt k2
  have tη' := tη.comp ψm.tendsto_atTop
  have A1 := (tendsto_quantiles ((hq.comp φm.tendsto_atTop).comp ψm.tendsto_atTop) tη' η00).2
  have B1 := (tendsto_quantiles ((hp.comp φm.tendsto_atTop).comp ψm.tendsto_atTop) tη' η00).2
  have dq := A1.sub B1
  rw [sub_self] at dq
  have t2 : Tendsto (fun i => 2 / l (φ (ψ i))) atTop (𝓝 (2 / l0)) := tendsto_const_nhds.div tl' l00.ne'
  set e := 1 / l0 / 4 with he
  have e0 : 0 < e := by positivity
  have e2 : d + e < 2 / l0 := by
    have k1 : 2 / l0 = 1 / l0 + 1 / l0 := by ring
    have k2 : 0 < 1 / l0 := one_div_pos.2 l00
    rw [k1, he]; linarith
  obtain ⟨i, i1, i2, i3⟩ := ((h e e0).and ((t2.eventually_const_lt e2).and
    (dq.eventually_lt_const (show (0 : ℝ) < 8 * κ₀ by positivity)))).exists
  refine pop (φ (ψ i)) ⟨i1.2.trans (ENNReal.ofReal_le_ofReal i2.le), ?_⟩
  have b := (bad (φ (ψ i))).2
  have k := mul_le_mul_of_nonneg_left (hl (φ (ψ i))).1 κ0.le
  have j3 : (q (φ (ψ i))).meas.upperQuantile (η (φ (ψ i))) - (qp (φ (ψ i))).meas.upperQuantile (η (φ (ψ i))) < 8 * κ₀ := i3
  have b' : A (φ (ψ i)) - 1 * κ₀ * l (φ (ψ i)) ≤ (q (φ (ψ i))).meas.upperQuantile (η (φ (ψ i))) := b
  change A (φ (ψ i)) - 2 * κ₀ * l (φ (ψ i)) ≤ (qp (φ (ψ i))).meas.upperQuantile (η (φ (ψ i)))
  linarith

end SGF.SampleText

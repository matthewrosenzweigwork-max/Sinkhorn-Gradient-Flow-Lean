module
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Independent.OrbitLimit
import SinkhornGradientFlow.Independent.EndRankShift
import SinkhornGradientFlow.Scales.LocalScales
import SinkhornGradientFlow.Admissible.Big
import SinkhornGradientFlow.Quantizer.RankShift

/-! # N301: the two facts behind the initial steps (manuscript, l. 13553–13623)

Lower bounds for the rank intervals at fixed `(n, τ)`, uniform in the target, and the limit of the quantile increments over an interval whose
length is bounded below, when the particle and population laws converge to the same law -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF.SampleText
open SGF.RankData SGF.OrbitLimit

/-- the diameter of the quantile function over a rank interval, along a subsequence: the ends stay inside `(0, 1)`, and the particle diameter
is at least, the population diameter at most, the increment of the limit quantile, up to any error -/
theorem interval_limit {q qp : ℕ → ProbabilityMeasure ℝ} {r0 : ProbabilityMeasure ℝ} (hq : Tendsto q atTop (𝓝 r0))
    (hp : Tendsto qp atTop (𝓝 r0)) [NullSingletonClass (r0 : Measure ℝ)] [(r0 : Measure ℝ).IsOpenPosMeasure] {u v : ℕ → ℝ} {c0 R : ℝ}
    (hc0 : 0 < c0) (hR : 0 ≤ R) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, v i ≤ 1) (huv : ∀ i, c0 ≤ v i - u i)
    (hd : ∀ i, Metric.ediam ((q i : Measure ℝ).quantile '' Ioo (u i) (v i)) ≤ ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d : ℝ, 0 < d ∧ ∀ δ > 0, ∀ᶠ i in atTop,
      ENNReal.ofReal (d - δ) ≤ Metric.ediam ((q (φ i) : Measure ℝ).quantile '' Ioo (u (φ i)) (v (φ i))) ∧
      Metric.ediam ((qp (φ i) : Measure ℝ).quantile '' Ioo (u (φ i)) (v (φ i))) ≤ ENNReal.ofReal (d + δ) := by
  set Q := (r0 : Measure ℝ).quantile with hQ
  have cQ : ContinuousOn Q (Ioo 0 1) := continuousOn_quantile_of_openPos _
  have c01 : c0 ≤ 1 := (huv 0).trans (by linarith [hu 0, hv 0])
  obtain ⟨⟨us, vs⟩, hmem, φ, φm, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun i => (u i, v i))
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun i =>
      ⟨⟨hu i, by linarith [huv i, hv i]⟩, ⟨by linarith [huv i, hu i], hv i⟩⟩
  have tu : Tendsto (fun i => u (φ i)) atTop (𝓝 us) := hlim.fst_nhds
  have tv : Tendsto (fun i => v (φ i)) atTop (𝓝 vs) := hlim.snd_nhds
  have gap : c0 ≤ vs - us := ge_of_tendsto (tv.sub tu) (.of_forall fun i => huv _)
  have q1 : Tendsto (fun i => q (φ i)) atTop (𝓝 r0) := hq.comp φm.tendsto_atTop
  have p1 : Tendsto (fun i => qp (φ i)) atTop (𝓝 r0) := hp.comp φm.tendsto_atTop
  have pt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Tendsto (fun i => (q (φ i) : Measure ℝ).quantile t) atTop (𝓝 (Q t)) :=
    (tendsto_quantiles q1 (tendsto_const_nhds (x := t)) ht).1
  -- two fixed ranks inside the intervals bound the particle diameter from below
  have low (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a < b) (h1 : us < a) (h2 : b < vs)
      (e : ℝ) (he : 0 < e) : ∀ᶠ i in atTop, ENNReal.ofReal (Q b - Q a - e) ≤
        Metric.ediam ((q (φ i) : Measure ℝ).quantile '' Ioo (u (φ i)) (v (φ i))) := by
    have t := (pt b hb).sub (pt a ha)
    filter_upwards [tu.eventually_lt_const h1, tv.eventually_const_lt h2,
      t.eventually_const_lt (show Q b - Q a - e < Q b - Q a by linarith)] with i i1 i2 i3
    refine le_trans ?_ (Metric.edist_le_ediam_of_mem (mem_image_of_mem _ ⟨i1, hab.trans i2⟩) (mem_image_of_mem _ ⟨i1.trans hab, i2⟩))
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal (i3.le.trans (le_abs_self _))
  have far (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a < b) (h1 : us < a) (h2 : b < vs) :
      Q b - Q a ≤ R := by
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨i, hi⟩ := (low a b ha hb hab h1 h2 e he).exists
    have := (ENNReal.ofReal_le_ofReal_iff hR).1 (hi.trans (hd _))
    linarith
  have cdfpos (M : ℝ) : 0 < cdf (r0 : Measure ℝ) M ∧ cdf (r0 : Measure ℝ) M < 1 := by
    have m := cdf_strictMono (r0 : Measure ℝ)
    exact ⟨(cdf_nonneg _ (M - 1)).trans_lt (m (by linarith)), (m (by linarith : M < M + 1)).trans_le (cdf_le_one _ _)⟩
  have us0 : 0 < us := by
    refine lt_of_le_of_ne hmem.1.1 fun h0 => ?_
    set b := c0 / 2 with hb
    have bm : b ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    set M := Q b - R - 1 with hM
    set a := min (cdf (r0 : Measure ℝ) M) b / 2 with ha
    have a0 : 0 < a := by have := lt_min (cdfpos M).1 bm.1; positivity
    have ab : a < b := by
      have := min_le_right (cdf (r0 : Measure ℝ) M) b
      linarith [bm.1]
    have am : a ∈ Ioo (0 : ℝ) 1 := ⟨a0, ab.trans bm.2⟩
    have qa : Q a ≤ M := by
      refine (Measure.quantile_le_iff _ am.1 am.2).2 ?_
      have := min_le_left (cdf (r0 : Measure ℝ) M) b
      linarith [(cdfpos M).1]
    have := far a b am bm ab (by rw [← h0]; exact a0) (by linarith [bm.1])
    linarith
  have vs1 : vs < 1 := by
    refine lt_of_le_of_ne hmem.2.2 fun h1 => ?_
    set a := 1 - c0 / 2 with ha
    have am : a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    set M := Q a + R + 1 with hM
    set b := (max (cdf (r0 : Measure ℝ) M) a + 1) / 2 with hb
    have mx : max (cdf (r0 : Measure ℝ) M) a < 1 := max_lt (cdfpos M).2 am.2
    have ab : a < b := by
      have := le_max_right (cdf (r0 : Measure ℝ) M) a
      linarith [am.2]
    have bm : b ∈ Ioo (0 : ℝ) 1 := ⟨am.1.trans ab, by linarith⟩
    have qb : M < Q b := by
      refine (Measure.lt_quantile_iff _ bm.1 bm.2).2 ?_
      have := le_max_left (cdf (r0 : Measure ℝ) M) a
      linarith
    have := far a b am bm ab (by linarith) (by rw [h1]; exact bm.2)
    linarith
  have um : us ∈ Ioo (0 : ℝ) 1 := ⟨us0, by linarith⟩
  have vm : vs ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, vs1⟩
  set d := Q vs - Q us with hdd
  have d0 : 0 < d := sub_pos.2 (Measure.strictMonoOn_quantile_of_noAtoms (r0 : Measure ℝ) um vm (by linarith))
  refine ⟨φ, φm, d, d0, fun δ δ0 => ?_⟩
  refine Filter.Eventually.and ?_ ?_
  · have ctu : ContinuousAt Q us := (cQ us um).continuousAt (isOpen_Ioo.mem_nhds um)
    have ctv : ContinuousAt Q vs := (cQ vs vm).continuousAt (isOpen_Ioo.mem_nhds vm)
    obtain ⟨t1, t10, k1⟩ := Metric.continuousAt_iff.1 ctu (δ / 4) (by linarith)
    obtain ⟨t2, t20, k2⟩ := Metric.continuousAt_iff.1 ctv (δ / 4) (by linarith)
    set t := min (min t1 t2) (vs - us) / 4 with ht
    have t0 : 0 < t := by have := lt_min (lt_min t10 t20) (show 0 < vs - us by linarith); positivity
    have m1 : min (min t1 t2) (vs - us) ≤ t1 := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : min (min t1 t2) (vs - us) ≤ t2 := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : min (min t1 t2) (vs - us) ≤ vs - us := min_le_right _ _
    have am : us + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [vm.2]⟩
    have bm : vs - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [um.1], by linarith [vm.2]⟩
    have e1 := k1 (x := us + t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have e2 := k2 (x := vs - t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at e1 e2
    filter_upwards [low (us + t) (vs - t) am bm (by linarith) (by linarith) (by linarith) (δ / 4) (by linarith)] with i hi
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hi
    linarith [e1.2, e2.1]
  · have t := (tendsto_quantiles p1 tv vm).1.sub (tendsto_quantiles p1 tu um).1
    filter_upwards [t.eventually_lt_const (show Q vs - Q us < d + δ by rw [← hdd]; linarith),
      tu.eventually_const_lt um.1, tv.eventually_lt_const vm.2] with i i1 i2 i3
    refine Metric.ediam_le fun x hx y hy => ?_
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have am : a ∈ Ioo (0 : ℝ) 1 := ⟨i2.trans ha.1, ha.2.trans i3⟩
    have bm : b ∈ Ioo (0 : ℝ) 1 := ⟨i2.trans hb.1, hb.2.trans i3⟩
    have um' : u (φ i) ∈ Ioo (0 : ℝ) 1 := ⟨i2, (ha.1.trans ha.2).trans i3⟩
    have vm' : v (φ i) ∈ Ioo (0 : ℝ) 1 := ⟨i2.trans (ha.1.trans ha.2), i3⟩
    have mono := Measure.monotoneOn_quantile (qp (φ i) : Measure ℝ)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_le.2 ?_)
    constructor <;> linarith [mono um' am ha.1.le, mono am vm' ha.2.le, mono um' bm hb.1.le, mono bm vm' hb.2.le]

/-- the lengths that the data with `n` and `K` large leave at fixed `(n, τ)` -/
theorem data_gaps : ∃ N₀ : ℝ, ∀ (τ : ℝ) (n : ℕ), 0 < τ → N₀ ≤ n → N₀ ≤ 1 / (n * τ) → ∃ c0 Lmax : ℝ, 0 < c0 ∧ 8 ≤ Lmax ∧
    ∀ S : RankData, S.Valid → S.τ = τ → S.n = n →
      (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → v ≤ 1 → S.F u < v → c0 ≤ v - u) ∧
      (∀ u v : ℝ, 0 ≤ u → v ≤ 1 → 0 ≤ v → u < S.Fm v → c0 ≤ v - u) ∧
      (c0 ≤ S.cut 1 ∧ S.cut 1 ≤ S.cut (S.n - 1) ∧ c0 ≤ 1 - S.cut (S.n - 1)) ∧
      ∀ s, 8 ≤ S.L s ∧ S.L s ≤ Lmax := by
  obtain ⟨Ca, Ca0, Na, ha⟩ := SGF.rank_shift_orders
  obtain ⟨Cb, Cb0, Nb, hb⟩ := ScaleText.rank_shift_reflected
  have ev : ∀ᶠ S in big, (S.Valid ∧ S.CellScales cellConst) ∧ Na ≤ S.n ∧ Nb ≤ S.n ∧ 8 ≤ S.K := by
    filter_upwards [big_cells, eventually_of_large (P := fun S => Na ≤ S.n) ⟨Na, fun _ _ h => h⟩,
      eventually_of_large (P := fun S => Nb ≤ S.n) ⟨Nb, fun _ _ h => h⟩, tendsto_K.eventually_ge_atTop 8]
      with S h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨N0, h0⟩ := eventually_big.1 ev
  refine ⟨max N0 3, fun τ n τ0 hn hK => ?_⟩
  have n3 : (3 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have n0 : (0 : ℝ) < n := by linarith
  have C1 := one_le_cellConst
  have C0 : 0 < cellConst := by linarith
  have lg : 0 < Real.log n := Real.log_pos (by linarith)
  set t0 := √(Real.log n) / (cellConst * n) with ht0
  have t00 : 0 < t0 := by have := Real.sqrt_pos.2 lg; positivity
  set m0 := t0 ^ 2 / n with hm0
  have m00 : 0 < m0 := by positivity
  set D := cellConst + Ca + Cb with hD
  have D0 : 0 < D := by linarith
  refine ⟨m0 / D, max 8 (1 / (n * τ) / t0), by positivity, le_max_left _ _, fun S hS hSτ hSn => ?_⟩
  have eK : S.K = 1 / (n * τ) := by rw [RankData.K, hSτ, hSn]
  obtain ⟨⟨-, cells⟩, hNa, hNb, h8⟩ := h0 S hS (by rw [hSn]; exact (le_max_left _ _).trans hn)
    (by rw [eK]; exact (le_max_left _ _).trans hK)
  have h3 := hS.three_le
  have third (s : ℝ) : t0 ≤ S.third s := by
    have := cells.low s
    rw [hSn] at this
    rw [ht0, div_le_iff₀ (by positivity)]
    linarith
  have mu (s : ℝ) : m0 ≤ S.mu s := by
    rw [hS.mu_eq, hm0, hSn]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ t00.le (third s) 2) n0.le
  have small (C : ℝ) (C0' : 0 < C) (hC : C ≤ D) (s : ℝ) : m0 / D ≤ C⁻¹ * S.mu s := by
    rw [inv_mul_eq_div]
    exact div_le_div₀ (hS.mu_pos s).le (mu s) C0' hC
  have k1 : cellConst ≤ D := by linarith
  have k2 : Ca ≤ D := by linarith
  have k3 : Cb ≤ D := by linarith
  refine ⟨fun u v u0 u1 v1 hF => ?_, fun u v u0 v1 v0 hF => ?_, ?_, fun s => ?_⟩
  · have hu : u ≤ S.cut (S.n - 1) := by
      by_contra hc
      rw [hS.F_eq_one (not_le.1 hc).le u1] at hF
      linarith
    have := (ha S hS hNa u u0 hu).1.1
    linarith [small Ca Ca0 k2 u]
  · have hv : S.cut 1 ≤ v := by
      by_contra hc
      rw [hS.Fm_eq_zero (not_le.1 hc).le v0] at hF
      linarith
    have := (hb S hS hNb v hv v1).1.1
    linarith [small Cb Cb0 k3 v]
  · have c1 : S.cut 1 ≤ S.cut (S.n - 1) := hS.cut_mono (by omega) (by omega)
    have m1 := (cells.mass 0 (by omega) 0 ⟨hS.cut_zero.le, (hS.cut_pos one_pos (by omega)).le⟩).1
    have m2 := (cells.mass (S.n - 1) (by omega) 1 ⟨(hS.cut_lt_one (by omega)).le,
      by rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n]⟩).1
    rw [hS.cut_zero, zero_add, sub_zero] at m1
    rw [show S.n - 1 + 1 = S.n by omega, hS.cut_n] at m2
    exact ⟨(small cellConst C0 k1 0).trans m1, c1, (small cellConst C0 k1 1).trans m2⟩
  · rw [hS.L_eq]
    refine ⟨?_, le_trans ?_ (le_max_right _ _)⟩
    · refine h8.trans ?_
      exact le_div_self hS.K_pos.le (hS.third_pos s) (hS.third_le_one s)
    · rw [eK]
      exact div_le_div_of_nonneg_left (by positivity) t00 (third s)

end SGF.SampleText

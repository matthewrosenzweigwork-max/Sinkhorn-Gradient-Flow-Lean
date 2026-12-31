module
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # N300: from pointwise to uniform convergence (manuscript, l. 13541–13551)

Monotone functions that converge at the points of a dense set to a continuous function converge uniformly on a compact interval; so do their inverses and
compositions. -/

public section
open Filter Topology Set

namespace SGF.LimitText

/-- one-sided approximation at a point of the interval -/
private theorem exists_near {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (hD : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ d ∈ Ioo x y, Tendsto (fun i => f i d) atTop (𝓝 (g d)))
    (ha : Tendsto (fun i => f i a) atTop (𝓝 (g a))) (hb : Tendsto (fun i => f i b) atTop (𝓝 (g b))) {x : ℝ} (hx : x ∈ Icc a b) {e : ℝ} (he : 0 < e) :
    ∃ c d : ℝ, c ∈ Icc a b ∧ d ∈ Icc a b ∧ Tendsto (fun i => f i c) atTop (𝓝 (g c)) ∧ Tendsto (fun i => f i d) atTop (𝓝 (g d)) ∧
      |g c - g x| < e ∧ |g d - g x| < e ∧ ∀ᶠ y in 𝓝[Icc a b] x, c ≤ y ∧ y ≤ d := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hg x hx) e he
  simp only [Real.dist_eq] at h
  have hl : ∃ c, c ∈ Icc a b ∧ Tendsto (fun i => f i c) atTop (𝓝 (g c)) ∧ |g c - g x| < e ∧ ∀ᶠ y in 𝓝[Icc a b] x, c ≤ y := by
    rcases hx.1.eq_or_lt with rfl | h1
    · exact ⟨a, ⟨le_rfl, hx.2⟩, ha, by simpa using he, eventually_mem_nhdsWithin.mono fun y hy => hy.1⟩
    · obtain ⟨c, hc, hc'⟩ := hD (max a (x - δ)) x (le_max_left _ _) (max_lt h1 (by linarith)) hx.2
      have k1 := (le_max_left _ _).trans_lt hc.1
      have k2 := (le_max_right _ _).trans_lt hc.1
      refine ⟨c, ⟨k1.le, hc.2.le.trans hx.2⟩, hc', h ⟨k1.le, hc.2.le.trans hx.2⟩ ?_, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hc.2)⟩
      rw [abs_lt]; constructor <;> linarith [hc.2]
  have hr : ∃ d, d ∈ Icc a b ∧ Tendsto (fun i => f i d) atTop (𝓝 (g d)) ∧ |g d - g x| < e ∧ ∀ᶠ y in 𝓝[Icc a b] x, y ≤ d := by
    rcases hx.2.eq_or_lt with rfl | h1
    · exact ⟨x, ⟨hx.1, le_rfl⟩, hb, by simpa using he, eventually_mem_nhdsWithin.mono fun y hy => hy.2⟩
    · obtain ⟨c, hc, hc'⟩ := hD x (min b (x + δ)) hx.1 (lt_min h1 (by linarith)) (min_le_left _ _)
      have k1 := hc.2.trans_le (min_le_left _ _)
      have k2 := hc.2.trans_le (min_le_right _ _)
      refine ⟨c, ⟨hx.1.trans hc.1.le, k1.le⟩, hc', h ⟨hx.1.trans hc.1.le, k1.le⟩ ?_, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc.1)⟩
      rw [abs_lt]; constructor <;> linarith [hc.1]
  obtain ⟨c, c1, c2, c3, c4⟩ := hl
  obtain ⟨d, d1, d2, d3, d4⟩ := hr
  exact ⟨c, d, c1, d1, c2, d2, c3, d3, c4.and d4⟩

/-- monotone functions with a continuous limit converge uniformly on a compact interval -/
theorem tendstoUniformlyOn_of_monotoneOn {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hf : ∀ᶠ i in atTop, MonotoneOn (f i) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hD : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ d ∈ Ioo x y, Tendsto (fun i => f i d) atTop (𝓝 (g d)))
    (ha : Tendsto (fun i => f i a) atTop (𝓝 (g a))) (hb : Tendsto (fun i => f i b) atTop (𝓝 (g b))) : TendstoUniformlyOn f g atTop (Icc a b) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc, Metric.tendstoLocallyUniformlyOn_iff]
  intro e he x hx
  obtain ⟨c, d, hc, hd, tc, td, gc, gd, hy⟩ := exists_near hg hD ha hb hx (show 0 < e / 4 by linarith)
  have hgx := Metric.continuousWithinAt_iff'.1 (hg x hx) (e / 4) (by linarith)
  refine ⟨{y | y ∈ Icc a b ∧ (c ≤ y ∧ y ≤ d) ∧ dist (g y) (g x) < e / 4}, eventually_mem_nhdsWithin.and (hy.and hgx), ?_⟩
  filter_upwards [hf, Metric.tendsto_nhds.1 tc (e / 4) (by linarith), Metric.tendsto_nhds.1 td (e / 4) (by linarith)] with i hi h1 h2 y hy
  obtain ⟨h3, ⟨h4, h5⟩, h6⟩ := hy
  have k1 := hi hc h3 h4
  have k2 := hi h3 hd h5
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith [gc.1, gc.2, gd.1, gd.2, h1.1, h1.2, h2.1, h2.2, h6.1, h6.2]

/-- compositions of uniformly convergent functions converge uniformly -/
theorem tendstoUniformlyOn_comp {ι : Type*} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {u : ℕ → ι → ℝ} {v : ι → ℝ} {S : Set ι} {K : Set ℝ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hf : TendstoUniformlyOn f g atTop K) (hu : TendstoUniformlyOn u v atTop S) (huK : ∀ᶠ i in atTop, ∀ x ∈ S, u i x ∈ K)
    (hvK : ∀ x ∈ S, v x ∈ K) : TendstoUniformlyOn (fun i x => f i (u i x)) (fun x => g (v x)) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hg) (e / 2) (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hf (e / 2) (by linarith), Metric.tendstoUniformlyOn_iff.1 hu δ hδ, huK] with i h1 h2 h3 x hx
  exact (dist_triangle _ (g (u i x)) _).trans_lt (by linarith [h (v x) (hvK x hx) (u i x) (h3 x hx) (h2 x hx), h1 (u i x) (h3 x hx)])

/-- the case of one outer function -/
theorem tendstoUniformlyOn_comp_const {ι : Type*} {g : ℝ → ℝ} {u : ℕ → ι → ℝ} {v : ι → ℝ} {S : Set ι} {K : Set ℝ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hu : TendstoUniformlyOn u v atTop S) (huK : ∀ᶠ i in atTop, ∀ x ∈ S, u i x ∈ K)
    (hvK : ∀ x ∈ S, v x ∈ K) : TendstoUniformlyOn (fun i x => g (u i x)) (fun x => g (v x)) atTop S :=
  tendstoUniformlyOn_comp hK hg (fun _ hs => .of_forall fun _ _ _ => refl_mem_uniformity hs) hu huK hvK

theorem eventually_mem_Icc_of_tendstoUniformlyOn {ι : Type*} {u : ℕ → ι → ℝ} {v : ι → ℝ} {S : Set ι} {a b : ℝ} (hu : TendstoUniformlyOn u v atTop S)
    (hv : ∀ x ∈ S, v x ∈ Icc a b) : ∀ᶠ i in atTop, ∀ x ∈ S, u i x ∈ Icc (a - 1) (b + 1) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with i hi x hx
  have h1 := hi x hx
  have h2 := hv x hx
  rw [Real.dist_eq, abs_lt] at h1
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- if the inverses converge uniformly then the functions do -/
theorem tendstoUniformlyOn_of_inverse {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {f' : ℕ → ℝ → ℝ} {g' : ℝ → ℝ} {S K : Set ℝ} (hS : IsCompact S) (hg : ContinuousOn g S)
    (h : TendstoUniformlyOn f' g' atTop K) (h1 : ∀ i, ∀ s ∈ S, f i s ∈ K ∧ f' i (f i s) = s) (h2 : ∀ r ∈ K, g' r ∈ S ∧ g (g' r) = r) :
    TendstoUniformlyOn f g atTop S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous hg) e he
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ hδ] with i hi s hs
  obtain ⟨k1, k2⟩ := h1 i s hs
  obtain ⟨k3, k4⟩ := h2 _ k1
  have := hu s hs _ k3 (by rw [dist_comm]; simpa only [k2] using hi _ k1)
  rwa [k4] at this

/-- the projection to an interval with convergent ends -/
theorem tendstoUniformlyOn_clamp {c d : ℕ → ℝ} {c₀ d₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀)) :
    TendstoUniformlyOn (fun i s => max (c i) (min s (d i))) (fun s => max c₀ (min s d₀)) atTop univ := by
  refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
  filter_upwards [Metric.tendsto_nhds.1 hc e he, Metric.tendsto_nhds.1 hd e he] with i h1 h2 s _
  rw [Real.dist_eq] at *
  refine (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt (by rwa [abs_sub_comm]) ((abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt (by simpa using he) ?_)))
  rwa [abs_sub_comm]

end SGF.LimitText

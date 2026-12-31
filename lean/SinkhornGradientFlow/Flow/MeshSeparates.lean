module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Flow.SeparatingTest
import SinkhornGradientFlow.Background.MeshLinear

/-! # The targets of Lemma 8.3 stay separated from flows, l. 10262–10311 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ}

/-- there are a neighborhood of `p`, a ball of initial laws and one bounded `1`-Lipschitz test function such that all flows with target in the neighborhood
and in `C_{m,L}` (`C²` potentials) that start in the ball keep a gap of at least `r` -/
def IsSeparated (ε : Coeff) (m L r : ℝ) (p : PTwo (E d)) : Prop :=
  ∃ (B 𝒰 : Set (PTwo (E d))) (φ : E d → ℝ), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧ (∃ K, ∀ x, |φ x| ≤ K) ∧ LipschitzWith 1 φ ∧
    ∀ p' ∈ 𝒰 ∩ targetClass 2 m L, ∀ q, IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t →
      r ≤ gap φ (q t) p' ∧ gap φ (q t) p' ≤ W1 (q t) p'

theorem IsSeparated.mono {ε : Coeff} {m L r r' : ℝ} {p : PTwo (E d)} (h : IsSeparated ε m L r p) (hr : r' ≤ r) : IsSeparated ε m L r' p := by
  obtain ⟨B, 𝒰, φ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨B, 𝒰, φ, h1, h2, h3, h4, h5, fun p' hp' q hq hq0 t ht => ⟨hr.trans (h6 p' hp' q hq hq0 t ht).1, (h6 p' hp' q hq hq0 t ht).2⟩⟩

theorem isOpen_isSeparated (ε : Coeff) (m L r : ℝ) : IsOpen {p : PTwo (E d) | IsSeparated ε m L r p} := by
  refine isOpen_iff_forall_mem_open.2 fun p ⟨B, 𝒰, φ, h1, h2, h3, h4, h5, h6⟩ => ⟨𝒰, fun p' hp' => ⟨B, 𝒰, φ, h1, h2, hp', h4, h5, h6⟩, h2, h3⟩

theorem sharpRate_one_le {e : ℝ} (he : 0 < e) (he1 : e < 1) : sharpRate 1 e ≤ √e / √(Real.log (1 / e)) := by
  have h1 : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).2 he1)
  rw [← Real.sqrt_div he.le, sharpRate, one_mul]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left he.le h1 (by linarith))

/-- **(sh:gap) for the targets of Lemma 8.3**: the constant `c₀` depends on `d` and `L` only -/
theorem mesh_separates (hd : 3 ≤ d) {L : ℝ} (hL : 1 < L) : ∃ c₀ > 0, ∀ k : ℕ, 1 ≤ k → ∀ v : E d → ℝ, IsBandLimitedFactor v → ∀ δ > 0,
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (ε : Coeff) (α : ℝ) (b : PTwo (E d)), ε.1 = e → 0 < α → α < 1 → 1 - α ^ 2 = e * ((1 + L) / 2) * α →
      IsScaledBackground ε ((1 + L) / 2) α v b → ∃ (p : PTwo (E d)) (g : E d → ℝ), HasAnalyticDensity p.meas ∧ HasLogRatio p b g ∧
        (∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ δ) ∧ (p ∈ targetClass 2 1 L → IsSeparated ε 1 L (c₀ / √k * sharpRate 1 ε.1) p) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨cd, hcd, CK, hCK, H⟩ := mesh_linear hd
  obtain ⟨ι, hι, Hs⟩ := separating_test d L hcd
  refine ⟨ι / √CK, by positivity, fun k hk v hv δ hδ => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  -- the scale `l` tends to zero
  have t1 : Tendsto (fun e : ℝ => √e / √CK) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun e : ℝ => √e / √CK) (𝓝 0) (𝓝 (√0 / √CK)) := (Real.continuous_sqrt.div_const _).tendsto 0
    rw [Real.sqrt_zero, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [H L hL k hk v hv δ hδ, t1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * ι + 1))), self_mem_nhdsWithin,
    (gt_mem_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds] with e h1 h2 he0 he1 ε α b hε hα hα1 hαe hb
  have he0 : 0 < e := he0
  obtain ⟨p, s, n, x, a, κ, g, g1, g2, g3, g4, g5⟩ := h1 ε α b hε hα hα1 hαe hb
  refine ⟨p, g, g1, g3, g5, fun hp => ?_⟩
  have hlog : 1 ≤ Real.log (1 / e) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log he0 he1.le
    rw [Real.log_exp] at this; linarith
  set l := (√(CK * k * Real.log (1 / e)))⁻¹ * √e with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ √e / √CK := by
    rw [hl, inv_mul_eq_div]
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (Real.sqrt_le_sqrt ?_)
    calc CK = CK * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h3 : l < 1 / (4 * ι + 1) := hl1.trans_lt h2
  rw [lt_div_iff₀ (by positivity)] at h3
  have h4 : l ≤ 1 := by nlinarith
  obtain ⟨𝒰, B, u1, u2, u3, u4⟩ := Hs ε p s n x a κ l hl0 h4 (by nlinarith) hp g2 (fun i j hij => by rw [hl, ← mul_assoc]; exact g4 i j hij)
  have hn : NeZero n := ⟨fun h0 => by
    obtain ⟨a', -, -⟩ := g2.exists_discrete
    subst h0; simpa using a'.2.2⟩
  obtain ⟨w1, w2, _⟩ := gap_le_W1 x (r := ι * l) (by positivity) p p
  refine ⟨B, 𝒰, fun y => 2 * (ι * l) * siteCutoff x (ι * l) y, u3, u1, u2, ⟨_, w2⟩, w1, fun p' hp' q hq hq0 t ht => ?_⟩
  obtain ⟨e1, e2⟩ := u4 p' hp' q hq hq0 t ht
  refine ⟨le_trans ?_ e1, e2⟩
  have h5 := sharpRate_one_le he0 (he1.trans (by rw [Real.exp_lt_one_iff]; norm_num))
  rw [hε]
  calc ι / √CK / √k * sharpRate 1 e ≤ ι / √CK / √k * (√e / √(Real.log (1 / e))) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = ι * l := by
      rw [hl, Real.sqrt_mul (by positivity), Real.sqrt_mul hCK.le]; field_simp

end SGF

module
public import SinkhornGradientFlow.Flow.SeparatedApproxScale
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Flow.BandFactorApprox
import SinkhornGradientFlow.Flow.AverageLimit
import SinkhornGradientFlow.Flow.SharpLower
import SinkhornGradientFlow.Flow.FlowDilation

/-! # Approximation by separated targets with positive curvature margins

Manuscript, l. 10360–10362. The proof is that of `separated_approx`; only half of the margin of the compact perturbation is used. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {m L κ : ℝ}

/-- **approximation of an arbitrary smooth potential**, l. 10307–10358, in the units `m = 1`, with both curvature margins positive -/
theorem separated_approx_unit_margins (hd : 3 ≤ d) {L : ℝ} (hL : 1 < L) : ∃ c₀ > 0, ∀ U : E d → ℝ, IsClass 1 L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → 2 ≤ k → ∃ κ > 0,
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = e → ∃ (p : PTwo (E d)) (U' : E d → ℝ), IsClass (1 + κ) (L - κ) U' ∧ HasPotential p U' ∧ Near R δ k U' U ∧
      HasAnalyticDensity p.meas ∧ IsSeparated ε 1 L (c₀ / √k * sharpRate 1 ε.1) p := by
  obtain ⟨c₀, hc₀, H⟩ := mesh_separates hd hL
  refine ⟨c₀, hc₀, fun U hU R δ k hδ hk => ?_⟩
  set lam := (1 + L) / 2 with hlam
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  -- the compactly supported perturbation
  obtain ⟨f, κ, cf, hfc, -, hκ, hQ, hN⟩ := compact_perturbation (lam := lam) (by linarith : (1 : ℝ) < lam) (by linarith) (hU.add_const (-U 0)) (by simp) R (half_pos hδ) k
  have hQ' : IsClass (1 + κ / 2 + κ / 2) (L - κ / 2 - κ / 2) fun x => lam * ‖x‖ ^ 2 / 2 - f x := by rwa [add_assoc, sub_sub, add_halves]
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  set η := min (δ / 2) (κ / 2) with hη
  have hη0 : 0 < η := lt_min (half_pos hδ) (half_pos hκ)
  -- the band-limited factor
  obtain ⟨W, hW1, hW2, ⟨c, hc, hW3⟩, hW4⟩ := exists_band_factors (w := fun x => 1 / 2 * f x) (contDiff_const.mul cf) hfc.mul_left
  obtain ⟨n, hn⟩ := (hW4 k (η / 8) (by positivity)).exists
  set v := W n with hv
  have cv : ContDiff ℝ ∞ v := hW2 n
  have hvc : ∀ x, c ≤ v x := hW3 n
  obtain ⟨-, g, -, hg, -⟩ := hW1 n
  obtain ⟨-, ⟨C, hC⟩, K, hK⟩ := bounds_of_schwartz (v := v) g fun x => by simpa using congrArg Complex.re (hg x)
  -- the average for small coefficients
  obtain ⟨a, ha, ha1⟩ := exists_alpha_family hlam0
  have hs : Tendsto (fun e => a e * e) (𝓝[>] 0) (𝓝 0) := by simpa using ha1.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
  obtain ⟨S1, S2⟩ := smallJets_log_heat (l := 𝓝[>] (0 : ℝ)) cv hC hK hc hvc ha1 hs (by
    filter_upwards [self_mem_nhdsWithin] with e he using ⟨(ha e he).1, (ha e he).2.1.le⟩)
  filter_upwards [H k (by omega) v (hW1 n) (η / 2) (by positivity), S1, S2 k (η / 4) (by positivity), self_mem_nhdsWithin] with e h1 h2 h3 he ε hε
  obtain ⟨hα, hα1, hαe⟩ := ha e he
  have cl : ContDiff ℝ ∞ fun x => Real.log (v x) := contDiff_log_of_pos cv fun x => hc.trans_le (hvc x)
  have ch : ContDiff ℝ ∞ fun x => Real.log (heat (a e * e) v (a e • x)) := contDiff_log_of_pos h2.1 fun x => hc.trans_le (h2.2 x)
  set T : E d → ℝ := fun x => Real.log (v x * heat (a e * e) v (a e • x)) with hT
  have hT' : ∀ x, T x = Real.log (v x) + Real.log (heat (a e * e) v (a e • x)) := fun x => Real.log_mul (hc.trans_le (hvc x)).ne' (hc.trans_le (h2.2 x)).ne'
  have cT : ContDiff ℝ ∞ T := by rw [show T = _ from funext hT']; exact cl.add ch
  have ch2 : ContDiff ℝ ∞ fun x => 1 / 2 * f x := contDiff_const.mul cf
  have jT : ∀ x, JetLe k (fun x => T x - f x) x (η / 2) := fun x => by
    have h4 := ((hn x).add (hn x) (cl.sub ch2) (cl.sub ch2)).add (h3 x) ((cl.sub ch2).add (cl.sub ch2)) (ch.sub cl)
    have e1 : (fun x => T x - f x) = fun x => (Real.log (v x) - 1 / 2 * f x + (Real.log (v x) - 1 / 2 * f x)) + (Real.log (heat (a e * e) v (a e • x)) - Real.log (v x)) :=
      funext fun x => by rw [hT']; ring
    rw [e1]
    exact h4.mono (by linarith)
  have hQb : IsClass (1 + κ / 2) (L - κ / 2) fun x => lam * ‖x‖ ^ 2 / 2 - f x - (T x - f x) := IsClass.sub_small hQ' (cT.sub cf) fun x =>
    (jT x 2 hk).trans (by linarith [min_le_right (δ / 2) (κ / 2)])
  obtain ⟨b, hb⟩ := hQb.exists_law (by linarith)
  have hbs : IsScaledBackground ε lam (a e) v b := by
    rw [IsScaledBackground, hε]
    refine tilted_of_hasPotential hlam0 ?_
    have e1 : (fun x : E d => lam * ‖x‖ ^ 2 / 2 - f x - (T x - f x)) = fun x => lam * ‖x‖ ^ 2 / 2 - T x := funext fun x => by ring
    rwa [e1] at hb
  obtain ⟨p, γ, p1, p2, p3, p4⟩ := h1 ε (a e) b hε hα hα1 hαe hbs
  have cγ := p2.1
  have jh : ∀ x, JetLe k (fun x => (T x - f x) + γ x) x η := fun x => ((jT x).add (fun j hj => p3 j hj x) (cT.sub cf) cγ).mono (by linarith)
  have hQp : IsClass (1 + κ / 2) (L - κ / 2) fun x => lam * ‖x‖ ^ 2 / 2 - f x - ((T x - f x) + γ x) := IsClass.sub_small hQ' ((cT.sub cf).add cγ) fun x => (jh x 2 hk).trans (min_le_right _ _)
  have hpot : HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - f x - ((T x - f x) + γ x) := by
    have := p2.hasPotential hb hQb.1.continuous.measurable
    have e1 : (fun x => lam * ‖x‖ ^ 2 / 2 - f x - (T x - f x) - γ x) = fun x : E d => lam * ‖x‖ ^ 2 / 2 - f x - ((T x - f x) + γ x) := funext fun x => by ring
    rwa [e1] at this
  refine ⟨p, _, hQp.add_const (U 0), HasPotential.add_const hpot _, near_add_const hQp.1 hU.1 ?_, p1, p4 (targetClass_two_of_top ((hQp.mono (by linarith) (by linarith)).mem hpot))⟩
  have hN2 := (near_sub_small (R := R) hQ.1 ((cT.sub cf).add cγ) fun x => (jh x).mono (min_le_left _ _)).trans hN
  exact hN2.mono le_rfl (by linarith) le_rfl

/-- **l. 10360–10362**: `separated_approx` with both curvature margins positive -/
theorem SingleText.separated_approx_margins (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c₀ > 0, ∀ m L : ℝ, 0 < m → L / m = Λ → 
    ∀ (K : ℕ∞) (U : E d → ℝ), IsClassOf K m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → 2 ≤ k → (k : ℕ∞) ≤ K → ∃ κ > 0,
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = e → ∃ (p : PTwo (E d)) (U' : E d → ℝ), IsClass (m + κ) (L - κ) U' ∧
        HasPotential p U' ∧ Near R δ k U' U ∧ HasAnalyticDensity p.meas ∧ IsSeparated ε m L (c₀ / √k * sharpRate m ε.1) p := by
  obtain ⟨c₀, hc₀, H⟩ := separated_approx_unit_margins hd hΛ
  refine ⟨c₀, hc₀, fun m L hm hL K U hU R δ k hδ hk hkK => ?_⟩
  -- a smooth potential nearby
  obtain ⟨U₁, h1, h2⟩ := (hU.of_le hkK).exists_near hk R (half_pos hδ)
  -- the units `m = 1`
  have hs : 0 < √m := Real.sqrt_pos.2 hm
  have hl : 0 < (√m)⁻¹ := inv_pos.2 hs
  have hl2 : ((√m)⁻¹) ^ 2 = m⁻¹ := by rw [inv_pow, Real.sq_sqrt hm.le]
  have h3 := IsClass.dilate h1 hs
  rw [Real.sq_sqrt hm.le, div_self hm.ne', hL] at h3
  set M := max 1 ((√m)⁻¹)⁻¹ ^ k with hM
  have hM0 : 0 < M := by positivity
  have t : Tendsto (fun e : ℝ => m * e) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun e : ℝ => m * e) (𝓝 0) (𝓝 (m * 0)) := (continuous_const_mul m).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he using mul_pos hm he
  obtain ⟨κ, hκ, H'⟩ := H _ h3 (√m * R) (δ / 2 / M) k (by positivity) hk
  refine ⟨m * κ, mul_pos hm hκ, ?_⟩
  filter_upwards [t.eventually H'] with e he ε hε
  obtain ⟨p, W, w1, w2, w3, w4, w5⟩ := he ⟨m * ε.1, mul_pos hm ε.2⟩ (congrArg (m * ·) hε)
  have g1 := IsClass.dilate w1 hl
  have g2 := Near.dilate h3.1 w1.1 hl w3
  have g3 := w2.dilate_smul w1.1.continuous.measurable hl (PTwo.meas_scale (√m)⁻¹ p)
  have g4 := w5.scale hl (ε' := ε) (by rw [hl2]; field_simp)
  have e1 : 1 / ((√m)⁻¹) ^ 2 = m := by rw [hl2]; simp
  have e2 : Λ / ((√m)⁻¹) ^ 2 = L := by rw [hl2, ← hL]; field_simp
  rw [e1, e2] at g4
  have e4 : (1 + κ) / ((√m)⁻¹) ^ 2 = m + m * κ := by rw [hl2]; field_simp
  have e5 : (Λ - κ) / ((√m)⁻¹) ^ 2 = L - m * κ := by rw [hl2, ← hL]; field_simp
  rw [e4, e5] at g1
  rw [show (√m)⁻¹ * (√m * R) = R by field_simp, ← hM, show M * (δ / 2 / M) = δ / 2 by field_simp] at g2
  have e3 : (fun x : E d => U₁ ((√m)⁻¹ • ((√m)⁻¹)⁻¹ • x)) = U₁ := funext fun x => by rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  rw [e3] at g2
  refine ⟨_, _, g1, g3, (g2.trans h2).mono le_rfl (by linarith) le_rfl, w4.scale hl, ?_⟩
  rwa [show (√m)⁻¹ * (c₀ / √k * sharpRate 1 (m * ε.1)) = c₀ / √k * ((√m)⁻¹ * sharpRate 1 (m * ε.1)) by ring, sharpRate_scale hm] at g4

end SGF

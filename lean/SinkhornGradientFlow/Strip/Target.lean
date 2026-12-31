module
public import SinkhornGradientFlow.Strip.Cutoff
public import SinkhornGradientFlow.Strip.HeatC
public import SinkhornGradientFlow.DefsB.Keys
import SinkhornGradientFlow.Strip.Nonzero
import SinkhornGradientFlow.Strip.Background
import SinkhornGradientFlow.Background.ComplexMain
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Dense.Approx
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Flow.Wellposed

/-! # One step of the sequence of targets

Manuscript, l. 7825–7894: a target whose density extends holomorphically past a strip is replaced by a target with a strict finite equilibrium close to it, whose
density extends holomorphically past a larger strip and is close to the given one on the smaller strip. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip
variable {d : ℕ} {Q Q' Q'' : Set (E d)} {m L lam α μ κ ϱ ϱ' δ : ℝ} {ε : Coeff}

/-- **l. 7825–7867**: one family of targets with strict finite equilibria that converges to a background, with all derivatives of the log ratio, in `W₂`, and
uniformly on every compact strip of width less than `ε√m` -/
theorem background_strip [NeZero d] (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε (fun _ => lam) (fun _ => α) u b) (hbm : IsStronglyLogConcave m b) (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
    {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M) :
    ∃ (p s : ℝ → PTwo (E d)) (v g : ℝ → E d → ℝ) (gb : E d → ℝ) (Fb : CE d → ℂ), ((∀ x, 0 < gb x) ∧ b.meas = volume.withDensity fun x => ENNReal.ofReal (gb x)) ∧
      Differentiable ℂ Fb ∧ (∀ x, Fb (toC x) = (gb x : ℝ)) ∧
      (∀ᶠ a in 𝓝[>] 0, ¬ IsGaussian (p a).meas ∧ HasAnalyticDensity (p a).meas ∧ HasStrictEquilibrium ε (p a) (s a) ∧ HasLogRatio (p a) b (v a) ∧
        AnalyticOnNhd ℝ (g a) univ ∧ (∀ x, 0 < g a x) ∧ (p a).meas = volume.withDensity fun x => ENNReal.ofReal (g a x)) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∀ x, ‖iteratedFDeriv ℝ k (v a) x‖ ≤ δ) ∧ Tendsto p (𝓝[>] 0) (𝓝 b) ∧ Tendsto s (𝓝[>] 0) (𝓝 b) ∧
      ∀ (Q : Set (E d)) (ϱ : ℝ), IsCompact Q → ϱ < ε.1 * √m → ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∃ (W : Set (CE d)) (F : CE d → ℂ), IsOpen W ∧ strip Q ϱ ⊆ W ∧
        DifferentiableOn ℂ F W ∧ (∀ x, F (toC x) = (g a x : ℝ)) ∧ ∀ z ∈ strip Q ϱ, ‖F z - Fb z‖ ≤ δ := by
  obtain ⟨p, s, v, g, c, ⟨hp1, hp2, hp3⟩, hg, hC⟩ := background_complex ε (lam := fun _ => lam) (α := fun _ => α) (fun _ => ⟨hα, hα1⟩) (fun _ => h) hu hb 𝓛 hcub fun _ => hrange
  obtain ⟨cu, -, ⟨C, hCu⟩, 𝒰, h𝒰, h𝒰u⟩ := exists_entire_of_isFactor hu
  obtain ⟨⟨gb, hgb0, hgb, hgbC⟩, hK⟩ := hC 𝒰 (heatC u) h𝒰 (differentiable_heatC cu hCu) h𝒰u (heatC_toC u)
  have hBC : Differentiable ℂ fun z => (c : ℂ) * backgroundC ε (fun _ => lam) (fun _ => α) 𝒰 (heatC u) z := by
    have h1 : Differentiable ℂ (coordC (d := d) ε fun _ => α) := by rw [coordC_eq]; exact differentiable_scaleC _
    have h2 := (differentiable_heatC cu hCu).comp ((differentiable_scaleC (d := d) fun _ => α).comp h1)
    have h3 := h𝒰.comp h1
    have h4 : Differentiable ℂ fun z : CE d => Complex.exp (-(∑ i, (lam : ℂ) * z i ^ 2) / 2) := by fun_prop
    exact (h4.mul (h3.mul h2)).const_mul _
  have h2 : Tendsto p (𝓝[>] 0) (𝓝 b) := tendsto_of_logRatio (IsStronglyLogConcave.hasGaussianMoment hm hbm) (hp1.mono fun a h => h.2.2.2) fun e he => by
    filter_upwards [hp2 0 e he] with a ha x
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using ha x
  refine ⟨p, s, v, g, gb, _, ⟨hgb0, hgb⟩, hBC, fun x => (hgbC x).symm, ?_, hp2, h2, hp3, fun Q ϱ hQ hϱ δ hδ => ?_⟩
  · filter_upwards [hp1, hg] with a h3 h4 using ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4⟩
  · refine hK (strip Q ϱ) (isCompact_strip hQ ϱ) (fun z hz => ?_) δ hδ
    have e : scaleC (fun _ => α) (coordC ε (fun _ => α) z) = ((α / √(ε.1 * α) : ℝ) : ℂ) • z := by
      ext i; simp only [scaleC, coordC, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]
    exact heatC_factor_ne_zero hα hα1 h hm hu hb hbm (hz.2.trans_lt hϱ)

/-- one target with a strict finite equilibrium close to a background of the class -/
theorem exists_target_of_background [NeZero d] (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛]
    [IsZLattice ℝ 𝓛] {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M) {u Ub : E d → ℝ} {b : PTwo (E d)} {Fb : CE d → ℂ}
    (hu : IsFactor u) (hb : IsBackground ε (fun _ => lam) (fun _ => α) u b) (hbU : HasPotential b Ub) (hUb : IsClass m L Ub) (hFb : Differentiable ℂ Fb)
    (hFbU : ∀ x, Fb (toC x) = (dens Ub x : ℝ)) (hQ : IsCompact Q) (hϱ : ϱ < ε.1 * √m) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ (p s : PTwo (E d)) (U : E d → ℝ) (W : Set (CE d)) (F : CE d → ℂ), HasPotential p U ∧ IsClass (m - κ) (L + κ) U ∧ HasAnalyticDensity p.meas ∧
      HasStrictEquilibrium ε p s ∧ dist s p < δ ∧ dist p b < δ ∧ IsOpen W ∧ strip Q ϱ ⊆ W ∧ DifferentiableOn ℂ F W ∧ (∀ x, F (toC x) = (dens U x : ℝ)) ∧
      ∀ z ∈ strip Q ϱ, ‖F z - Fb z‖ ≤ δ := by
  obtain ⟨p, s, v, g, gb, Fb', ⟨hgb0, hgb⟩, hFb', hFbg, hp1, hp2, h2, hp3, hK⟩ := background_strip (m := m) hm hα hα1 h hu hb ⟨_, hUb.contDiff_two, hUb.2.1, hbU⟩ 𝓛 hcub hrange
  have hgbc : Continuous gb := by
    have h1 : Continuous fun x => (Fb' (toC x)).re := Complex.continuous_re.comp (hFb'.continuous.comp continuous_toC)
    simpa only [hFbg, Complex.ofReal_re] using h1
  have hgbe : gb = dens Ub := eq_dens hbU hUb.1.continuous hgbc (fun x => (hgb0 x).le) hgb
  have hFe : Fb = Fb' := eq_of_eq_toC hFb hFb' fun x => by rw [hFbU, ← hgbe, hFbg]
  have h3 : ∀ᶠ a in 𝓝[>] 0, dist (s a) (p a) < δ := by
    have := hp3.dist h2
    rw [dist_self] at this
    exact this.eventually (gt_mem_nhds hδ)
  obtain ⟨a, ⟨-, a1, a2, a3, a5, a6, a7⟩, a4, a8, ⟨W, F, hW, hKW, hF, hFg, hFd⟩, a9⟩ :=
    (hp1.and ((hp2 2 κ hκ).and ((h2.eventually (Metric.ball_mem_nhds b hδ)).and ((hK Q ϱ hQ hϱ δ hδ).and h3)))).exists
  have hU : HasPotential (p a) fun x => Ub x - v a x := a3.hasPotential hbU hUb.1.continuous.measurable
  have hUc : IsClass (m - κ) (L + κ) fun x => Ub x - v a x :=
    ⟨hUb.1.sub a3.1, HessianGE.sub_small hUb.contDiff_two (a3.1.of_le (by simp)) hUb.2.1 a4, HessianLE.sub_small hUb.contDiff_two (a3.1.of_le (by simp)) hUb.2.2 a4⟩
  have hge : g a = dens fun x => Ub x - v a x := eq_dens hU hUc.1.continuous a5.continuous (fun x => (a6 x).le) a7
  exact ⟨p a, s a, _, W, F, hU, hUc, a1, a2, a9, Metric.mem_ball.1 a8, hW, hKW, hF, fun x => by rw [hFg, hge], fun z hz => by rw [hFe]; exact hFd z hz⟩

/-- **l. 7871–7894**: one step of the choice -/
theorem inductive_step [NeZero d] (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ)
    (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M)
    (hϱ : ϱ ≤ 1 / 8) (hϱ1 : ϱ ≤ ϱ') (hϱ2 : ϱ' < ε.1 * √m) {p : PTwo (E d)} {U : E d → ℝ} (hU : IsClass (m + μ) (L - μ) U) (hp : HasPotential p U)
    {W : Set (CE d)} {F : CE d → ℂ} (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hQ : IsCompact Q) (hQ' : IsCompact Q') (hQQ : ∀ x ∈ Q, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Q')
    (hl : strip Q' ϱ ⊆ W) (hUF : ∀ y ∈ Q', F (toC y) = (dens U y : ℝ)) (hQ'' : IsCompact Q'') (hsub : Q ⊆ Q'') (hκ : 0 < κ) (hκμ : κ < μ) (hδ : 0 < δ) :
    ∃ (p' s : PTwo (E d)) (U' : E d → ℝ) (W' : Set (CE d)) (F' : CE d → ℂ), HasPotential p' U' ∧ IsClass (m + (μ - κ)) (L - (μ - κ)) U' ∧ HasAnalyticDensity p'.meas ∧
      HasStrictEquilibrium ε p' s ∧ dist s p' < δ ∧ dist p' p < δ ∧ IsOpen W' ∧ strip Q'' ϱ' ⊆ W' ∧ DifferentiableOn ℂ F' W' ∧ (∀ x, F' (toC x) = (dens U' x : ℝ)) ∧
      ∀ z ∈ strip Q ϱ, ‖F' z - F z‖ ≤ δ := by
  obtain ⟨u, Ub, b, Fb, a1, a5, a6, a7, a8, a9, a10, a11⟩ :=
    exists_background_strip ε hm hα hα1 h h1 h2 (half_pos hκ) (by linarith) hϱ (hϱ1.trans_lt hϱ2) hU hp hW hF hQ hQ' hQQ hl hUF (half_pos hδ)
  have hm' : m ≤ m + μ - κ / 2 := by linarith
  obtain ⟨p', s, U', W', F', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ :=
    exists_target_of_background (hm.trans_le hm') hα hα1 h 𝓛 hcub hrange a1 a5 a6 a7 a9 a10 hQ'' (hϱ2.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm') ε.2.le)) (half_pos hκ) (half_pos hδ)
  refine ⟨p', s, U', W', F', b1, b2.mono (by linarith) (by linarith), b3, b4, by linarith, ?_, b7, b8, b9, b10, fun z hz => ?_⟩
  · linarith [dist_triangle p' b p]
  · calc ‖F' z - F z‖ = ‖(F' z - Fb z) + (Fb z - F z)‖ := by congr 1; ring
      _ ≤ δ / 2 + δ / 2 := (norm_add_le _ _).trans (add_le_add (b11 z (strip_mono hsub hϱ1 hz)) (a11 z hz))
      _ = δ := add_halves δ

end SGF.Strip

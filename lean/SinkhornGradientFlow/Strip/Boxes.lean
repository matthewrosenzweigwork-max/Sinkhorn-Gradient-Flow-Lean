module
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.Scaling.Average
public import SinkhornGradientFlow.Background.ComplexMain
public import SinkhornGradientFlow.Strip.HeatC
public import SinkhornGradientFlow.Strip.Avg
public import SinkhornGradientFlow.Strip.Cutoff
import SinkhornGradientFlow.Strip.Nonzero
import SinkhornGradientFlow.Strip.Background
import SinkhornGradientFlow.Strip.Target
import SinkhornGradientFlow.Strip.Limit
import SinkhornGradientFlow.Generic.LogRatio

/-! # The statements of Section 5.7 on the boxes `D_j(ϱ)` of the text

Manuscript, l. 7700–7923. The results of the other files of this folder hold for the strips over arbitrary compact sets; here they are stated for the boxes. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling SGF.Dense SGF.Strip
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.OneTarget
variable {d : ℕ} {ε : Coeff} {m L lam α s : ℝ}

/-- the box `D_j(ϱ)` of l. 7708–7711 -/
def box (d : ℕ) (j ϱ : ℝ) : Set (CE d) := {z | (∀ i, |(z i).re| ≤ j) ∧ √(∑ i, (z i).im ^ 2) ≤ ϱ}
/-- `g` extends holomorphically past `K`, with extension `F` -/
def ExtendsPast (g : E d → ℝ) (K : Set (CE d)) (F : CE d → ℂ) : Prop := ∃ W, IsOpen W ∧ K ⊆ W ∧ DifferentiableOn ℂ F W ∧ ∀ x, toC x ∈ W → F (toC x) = (g x : ℝ)
/-- `g` is the positive density of `p` -/
def IsDens (p : PTwo (E d)) (g : E d → ℝ) : Prop := (∀ x, 0 < g x) ∧ p.meas = volume.withDensity fun x => ENNReal.ofReal (g x)
/-- `P_α h` at complex points, l. 7746–7750 -/
def avgC (α s : ℝ) (h : E d → ℝ) (z : CE d) : ℂ :=
  ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) : ℝ) * ∫ y : E d, Complex.exp (-(∑ i, ((y i : ℂ) - α * z i) ^ 2) / (2 * s)) * (h y : ℂ)
/-- `p_cut` in terms of a solution of (eq:relative-scaling), l. 7728–7737: the density is `c e^{-λ|x|²/2} h P_α h`, `h = e^v` -/
structure IsScaled (ε : Coeff) (lam α : ℝ) (v : E d → ℝ) (c : ℝ) (p : PTwo (E d)) (g : E d → ℝ) : Prop where
  alpha : 0 < α ∧ α < 1 ∧ ε.1 * lam = (1 - α ^ 2) / α
  cont : Continuous v ∧ ∃ M, ∀ x, |v x| ≤ M
  pos : 0 < c
  dens : IsDens p g
  eq : ∀ x, g x = c * Real.exp (-(lam * ‖x‖ ^ 2) / 2) * (Real.exp (v x) * avg α (α * ε.1) (fun y => Real.exp (v y)) x)

/-- the real points of a box -/
def cube (d : ℕ) (j : ℝ) : Set (E d) := {x | ∀ i, |x i| ≤ j}

theorem box_eq (j ϱ : ℝ) : box d j ϱ = strip (cube d j) ϱ := by
  ext z
  simp [box, strip, cube, EuclideanSpace.norm_eq, sq_abs]

theorem isCompact_cube (j : ℝ) : IsCompact (cube d j) := by
  refine (isCompact_closedBall (0 : E d) √(d * j ^ 2)).of_isClosed_subset ?_ fun x hx => ?_
  · simp only [cube, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, j ^ 2 := Finset.sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = d * j ^ 2 := by simp

theorem cube_mono {j j' : ℝ} (h : j ≤ j') : cube d j ⊆ cube d j' := fun _ hx i => (hx i).trans h

theorem add_mem_cube {j : ℝ} : ∀ x ∈ cube d j, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ cube d (j + 2) := fun x hx y hy i => by
  have h1 : |y i| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y i
  have h2 : |x i + y i| ≤ |x i| + |y i| := abs_add_le _ _
  rw [PiLp.add_apply]
  linarith [hx i]

theorem closedBall_subset_cube (j : ℝ) : Metric.closedBall (0 : E d) j ⊆ cube d j := fun x hx i => by
  have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  exact h1.trans (mem_closedBall_zero_iff.1 hx)

/-- an extension of a density is an extension of the normalised density of each potential -/
theorem eq_dens_of_extends {p : PTwo (E d)} {U g : E d → ℝ} (hp : HasPotential p U) (hU : Continuous U) (hg : IsDens p g) {W : Set (CE d)} {F : CE d → ℂ} (hW : IsOpen W)
    (hF : DifferentiableOn ℂ F W) (hFg : ∀ x, toC x ∈ W → F (toC x) = (g x : ℝ)) (x : E d) (hx : toC x ∈ W) : g x = dens U x := by
  set O : Set (E d) := {x | toC x ∈ W} with hO
  have hOo : IsOpen O := hW.preimage continuous_toC
  have cg : ContinuousOn g O := by
    have h1 : ContinuousOn (fun x : E d => (F (toC x)).re) O := Complex.continuous_re.comp_continuousOn (hF.continuousOn.comp continuous_toC.continuousOn fun _ hx => hx)
    exact h1.congr fun x hx => by beta_reduce; rw [hFg x hx, Complex.ofReal_re]
  have cd := continuous_dens hU
  have h1 : p.meas.restrict O = (volume.restrict O).withDensity fun x => ENNReal.ofReal (g x) := by rw [hg.2, restrict_withDensity hOo.measurableSet]
  have h2 : p.meas.restrict O = (volume.restrict O).withDensity fun x => ENNReal.ofReal (dens U x) := by rw [meas_eq_dens hp, restrict_withDensity hOo.measurableSet]
  have h3 : (fun x => ENNReal.ofReal (g x)) =ᵐ[volume.restrict O] fun x => ENNReal.ofReal (dens U x) := by
    refine (withDensity_eq_iff (cg.aemeasurable hOo.measurableSet).ennreal_ofReal (by fun_prop) ?_).1 (h1.symm.trans h2)
    have h4 : (volume.restrict O).withDensity (fun x => ENNReal.ofReal (g x)) univ ≤ 1 := by rw [← h1]; exact (Measure.restrict_apply_le _ _).trans prob_le_one
    rw [withDensity_apply _ .univ, setLIntegral_univ] at h4
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h4
  have h4 : g =ᵐ[volume.restrict O] dens U := h3.mono fun x hx => (ENNReal.ofReal_eq_ofReal_iff (hg.1 x).le (dens_pos hp x).le).1 hx
  exact Measure.eqOn_open_of_ae_eq h4 hOo cg cd.continuousOn hx

theorem isDens_dens {p : PTwo (E d)} {U : E d → ℝ} (hp : HasPotential p U) : IsDens p (dens U) := ⟨dens_pos hp, meas_eq_dens hp⟩

/-- the average at complex points, in the two normalisations -/
theorem avgC_eq (hs : 0 < s) (h : E d → ℝ) (z : CE d) : avgC α s h z = avgZ α s h z := by
  have hr : 0 < √s := Real.sqrt_pos.2 hs
  have hr' : ((√s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hr2 : ((√s : ℝ) : ℂ) ^ 2 = s := by rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]
  let G : E d → ℂ := fun y => Complex.exp (-(∑ i, ((y i : ℂ) - α * z i) ^ 2) / (2 * s)) * (h y : ℂ)
  have e1 : ∀ w : E d, gaussC (((α / √s : ℝ) : ℂ) • z - toC w) * ((gaussConst (E d) * h (√s • w) : ℝ) : ℂ) = gaussConst (E d) * G (√s • w) := fun w => by
    have e2 : gaussC (((α / √s : ℝ) : ℂ) • z - toC w) = Complex.exp (-(∑ i, (((√s • w) i : ℝ) - α * z i) ^ 2) / (2 * s)) := by
      rw [gaussC]
      congr 1
      rw [neg_div, Finset.sum_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toC_apply]
      rw [← hr2]; push_cast; field_simp; ring
    simp only [G]
    rw [e2]; push_cast; ring
  rw [avgC, avgZ, heatC]
  simp_rw [e1]
  rw [integral_const_mul, Measure.integral_comp_smul volume G √s, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [gaussConst, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), Real.mul_rpow (by positivity) hs.le]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le]
  congr 1; ring

/-- the potential of a law of the form of l. 7728–7737 -/
theorem IsScaled.hasPotential {v : E d → ℝ} {c : ℝ} {p : PTwo (E d)} {g : E d → ℝ} (h : IsScaled ε lam α v c p g) :
    HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - (v x + Real.log (avg α (ε.1 * α) (fun y => Real.exp (v y)) x)) := by
  obtain ⟨⟨hα, hα1, hl⟩, ⟨cv, Mv, hMv⟩, hc, hg, he⟩ := h
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  rw [mul_comm α ε.1] at he
  have hP0 : ∀ x, 0 < avg α (ε.1 * α) (fun y => Real.exp (v y)) x := avg_exp_pos cv hMv
  have hP1 : ContDiff ℝ ∞ fun x => Real.log (avg α (ε.1 * α) (fun y => Real.exp (v y)) x) := contDiff_log_avg hs cv hMv
  have hge : ∀ x, g x = c * Real.exp (-(lam * ‖x‖ ^ 2 / 2 - (v x + Real.log (avg α (ε.1 * α) (fun y => Real.exp (v y)) x)))) := fun x => by
    rw [he, mul_assoc]
    congr 1
    nth_rw 1 [← Real.exp_log (hP0 x)]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have := hP1.continuous
  refine hasPotential_of_density hc (by fun_prop) ?_
  rw [hg.2]; simp only [hge]

/-- **l. 7762**: no zeros in the strip of width `ε√m`; the text uses the smaller `2ϱ < ε√m/4` -/
theorem avgC_ne_zero (hm : 0 < m) {v : E d → ℝ} {c : ℝ} {p : PTwo (E d)} {g : E d → ℝ} (h : IsScaled ε lam α v c p g) (hp : IsStronglyLogConcave m p)
    (x θ : E d) (hθ : ‖θ‖ < ε.1 * √m) : avgC α (α * ε.1) (fun y => Real.exp (v y)) (toC x + Complex.I • toC θ) ≠ 0 := by
  have hpU := h.hasPotential
  obtain ⟨⟨hα, hα1, hl⟩, ⟨cv, Mv, hMv⟩, -⟩ := h
  have hi : imC (toC x + Complex.I • toC θ) = θ := by ext i; simp [imC, toC_apply]
  rw [mul_comm α ε.1, avgC_eq (mul_pos ε.2 hα)]
  exact avgZ_ne_zero_of_potential hα hl hm (by fun_prop) (Real.exp_pos (-Mv)) (fun x => Real.exp_le_exp.2 (abs_le.1 (hMv x)).1)
    (fun x => Real.exp_le_exp.2 (abs_le.1 (hMv x)).2) (by simpa only [Real.log_exp] using hpU) hp (by rwa [hi])

/-- **l. 7762–7768**: the holomorphic extension of `h = e^v` -/
theorem factor_extends (hm : 0 < m) {v : E d → ℝ} {c : ℝ} {p : PTwo (E d)} {g : E d → ℝ} (h : IsScaled ε lam α v c p g) (hp : IsStronglyLogConcave m p)
    {j ϱ : ℝ} (hϱ : ϱ < ε.1 * √m) {F : CE d → ℂ} (hF : ExtendsPast g (box d j ϱ) F) :
    ExtendsPast (fun x => Real.exp (v x)) (box d j ϱ) fun z =>
      F z / (c * Complex.exp (-(lam * ∑ i, z i ^ 2) / 2) * avgC α (α * ε.1) (fun y => Real.exp (v y)) z) := by
  have hpU := h.hasPotential
  obtain ⟨⟨hα, hα1, hl⟩, ⟨cv, Mv, hMv⟩, hc, hg, he⟩ := h
  obtain ⟨W, hW, hKW, hFW, hFg⟩ := hF
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  rw [mul_comm α ε.1] at he ⊢
  rw [box_eq] at hKW ⊢
  obtain ⟨W', h1, h2, h3, h4, h5⟩ := factor_extends_strip hα hl hm cv hMv hpU hp hc hϱ hW hFW hKW
  have e : (fun z => F z / (c * Complex.exp (-(lam * ∑ i, z i ^ 2) / 2) * avgC α (ε.1 * α) (fun y => Real.exp (v y)) z)) =
      fun z => F z / (c * gaussL d lam z * avgZ α (ε.1 * α) (fun y => Real.exp (v y)) z) := funext fun z => by rw [avgC_eq hs, gaussL]
  rw [e]
  refine ⟨W', h1, h2, h4, fun x hx => h5 x ?_⟩
  rw [hFg x (h3 hx), he, neg_div]

/-- **l. 7819–7822**: the conclusion of the subsection, for `p_cut ∝ γ_λ e^f` with `f` smooth of compact support -/
theorem complex_approximation (hm : 0 < m) (hlam : 0 < lam) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {p : PTwo (E d)} {g : E d → ℝ} (hp : HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - f x) (hpm : IsStronglyLogConcave m p) (hg : IsDens p g)
    {j ϱ : ℝ} (hj : 0 ≤ j) (hϱ : 0 < ϱ) (hϱ1 : ϱ < min (1 / 8) (ε.1 * √m / 8)) {F : CE d → ℂ} (hF : ExtendsPast g (box d (j + 2) (2 * ϱ)) F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u v gb : E d → ℝ) (b : PTwo (E d)) (Fb : CE d → ℂ), IsFactor u ∧ IsBackground ε (fun _ => lam) (fun _ => α) u b ∧ HasLogRatio b p v ∧
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ δ) ∧ dist b p ≤ δ ∧ IsDens b gb ∧ Differentiable ℂ Fb ∧ (∀ x, Fb (toC x) = (gb x : ℝ)) ∧
      ∀ z ∈ box d j ϱ, ‖Fb z - F z‖ ≤ δ := by
  have _ := hlam
  have _ := hj
  have hεm : 0 < ε.1 * √m := mul_pos ε.2 (Real.sqrt_pos.2 hm)
  obtain ⟨W, hW, hKW, hFW, hFg⟩ := hF
  rw [box_eq] at hKW
  have cf := hf.continuous
  have hsub : strip (cube d (j + 2)) ϱ ⊆ W := (strip_mono subset_rfl (by linarith)).trans hKW
  obtain ⟨u, w, b, Fb, a1, a2, a3, a4, a5, a6, a7, a8⟩ := exists_background_cut ε hm hα hα1 h (hϱ1.le.trans (min_le_left _ _)) (hϱ1.trans_le ((min_le_right _ _).trans (by linarith)))
    hf hfc hp hpm hW hFW (isCompact_cube j) (isCompact_cube (j + 2)) add_mem_cube hsub (fun y hy => by
      have hyW : toC y ∈ W := hsub ⟨by rwa [reC_toC], by rw [imC_toC, norm_zero]; exact hϱ.le⟩
      rw [hFg y hyW, eq_dens_of_extends hp (by fun_prop) hg hW hFW hFg y hyW]) 2 hδ
  refine ⟨u, w, _, b, Fb, a1, a2, a3, a4, a5.le, isDens_dens (a3.hasPotential hp (by fun_prop)), a6, a7, fun z hz => a8 z ?_⟩
  rwa [← box_eq]

/-- **l. 7850–7853**: the denominator has no zeros on the boxes -/
theorem background_ne_zero (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε (fun _ => lam) (fun _ => α) u b) (hbm : IsStronglyLogConcave m b) {ℋ : CE d → ℂ} (hℋ : Differentiable ℂ ℋ)
    (hu1 : ∀ w : E d, ℋ (toC w) = (heat 1 u w : ℝ)) {j ϱ : ℝ} (hϱ : ϱ < ε.1 * √m) {z : CE d} (hz : z ∈ box d j ϱ) :
    ℋ (scaleC (fun _ => α) (coordC ε (fun _ => α) z)) ≠ 0 := by
  obtain ⟨cu, -, ⟨C, hCu⟩, -⟩ := exists_entire_of_isFactor hu
  have e1 : ℋ = heatC u := eq_of_eq_toC hℋ (differentiable_heatC cu hCu) fun x => by rw [hu1, heatC_toC]
  have e : scaleC (fun _ => α) (coordC ε (fun _ => α) z) = ((α / √(ε.1 * α) : ℝ) : ℂ) • z := by
    ext i; simp only [scaleC, coordC, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  rw [box_eq] at hz
  rw [e1, e]
  exact heatC_factor_ne_zero hα hα1 h hm hu hb hbm (hz.2.trans_lt hϱ)

/-- **l. 7825–7826, 7866–7867**: `p_a → b_u` uniformly on the box `D_j(ϱ)`, `ϱ < ε√m`, and `p_a` extends past it -/
theorem background_box [NeZero d] (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {u : E d → ℝ} (hu : IsFactor u) {b : PTwo (E d)}
    (hb : IsBackground ε (fun _ => lam) (fun _ => α) u b) (hbm : IsStronglyLogConcave m b) (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
    {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M) :
    ∃ (p s : ℝ → PTwo (E d)) (v g : ℝ → E d → ℝ) (gb : E d → ℝ) (Fb : CE d → ℂ), IsDens b gb ∧ Differentiable ℂ Fb ∧ (∀ x, Fb (toC x) = (gb x : ℝ)) ∧
      (∀ᶠ a in 𝓝[>] 0, ¬ IsGaussian (p a).meas ∧ HasAnalyticDensity (p a).meas ∧ HasStrictEquilibrium ε (p a) (s a) ∧ HasLogRatio (p a) b (v a) ∧ IsDens (p a) (g a)) ∧
      (∀ k : ℕ, ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∀ x, ‖iteratedFDeriv ℝ k (v a) x‖ ≤ δ) ∧ Tendsto p (𝓝[>] 0) (𝓝 b) ∧ Tendsto s (𝓝[>] 0) (𝓝 b) ∧
      ∀ j ϱ : ℝ, ϱ < ε.1 * √m → ∀ δ > 0, ∀ᶠ a in 𝓝[>] 0, ∃ F : CE d → ℂ, ExtendsPast (g a) (box d j ϱ) F ∧ ∀ z ∈ box d j ϱ, ‖F z - Fb z‖ ≤ δ := by
  obtain ⟨p, s, v, g, gb, Fb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := background_strip hm hα hα1 h hu hb hbm 𝓛 hcub hrange
  refine ⟨p, s, v, g, gb, Fb, h1, h2, h3, h4.mono fun a h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩, h5, h6, h7, fun j ϱ hϱ δ hδ => ?_⟩
  filter_upwards [h8 (cube d j) ϱ (isCompact_cube j) hϱ δ hδ] with a ⟨W, F, hW, hKW, hF, hFg, hFd⟩
  rw [box_eq]
  exact ⟨F, ⟨W, hW, hKW, hF, fun x _ => hFg x⟩, hFd⟩

/-- **l. 7871–7894**: one step of the choice; the cubature is that of the range of `ελ` -/
theorem inductive_step (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) {μ : ℝ} (hμ : 0 < μ) (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ)
    (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [NeZero d] {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M)
    {ϱ : ℝ} (hϱ : 0 < ϱ) (hϱ1 : ϱ < min (1 / 8) (ε.1 * √m / 8)) {j : ℝ} (hj : 0 ≤ j) {p : PTwo (E d)} {U g : E d → ℝ} {F : CE d → ℂ} (hp : HasPotential p U)
    (hU : IsClass (m + μ) (L - μ) U) (hg : IsDens p g) (hF : ExtendsPast g (box d (j + 2) (2 * ϱ)) F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p' s : PTwo (E d)) (U' g' : E d → ℝ) (F' : CE d → ℂ), HasPotential p' U' ∧ IsClass (m + μ - δ) (L - μ + δ) U' ∧ HasAnalyticDensity p'.meas ∧
      HasStrictEquilibrium ε p' s ∧ dist s p' < δ ∧ IsDens p' g' ∧ ExtendsPast g' (box d (j + 3) (2 * ϱ)) F' ∧ (∀ z ∈ box d j ϱ, ‖F' z - F z‖ < δ) ∧ dist p' p < δ := by
  have _ := hj
  have hεm : 0 < ε.1 * √m := mul_pos ε.2 (Real.sqrt_pos.2 hm)
  have hϱ8 := hϱ1.trans_le (min_le_right _ _)
  obtain ⟨W, hW, hKW, hFW, hFg⟩ := hF
  rw [box_eq] at hKW
  have hsub : strip (cube d (j + 2)) ϱ ⊆ W := (strip_mono subset_rfl (by linarith)).trans hKW
  obtain ⟨p', s, U', W', F', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := Strip.inductive_step (κ := min δ (μ / 2)) (δ := δ / 2) (ϱ' := 2 * ϱ) hm hα hα1 h h1 h2 𝓛 hcub hrange
    (hϱ1.le.trans (min_le_left _ _)) (by linarith) (by linarith) hU hp hW hFW (isCompact_cube j) (isCompact_cube (j + 2)) add_mem_cube hsub (fun y hy => by
      have hyW : toC y ∈ W := hsub ⟨by rwa [reC_toC], by rw [imC_toC, norm_zero]; exact hϱ.le⟩
      rw [hFg y hyW, eq_dens_of_extends hp hU.1.continuous hg hW hFW hFg y hyW]) (isCompact_cube (j + 3)) (cube_mono (by linarith)) (lt_min hδ (half_pos hμ))
    ((min_le_right _ _).trans_lt (half_lt_self hμ)) (half_pos hδ)
  refine ⟨p', s, U', _, F', b1, b2.mono (by linarith [min_le_left δ (μ / 2)]) (by linarith [min_le_left δ (μ / 2)]), b3, b4, by linarith, isDens_dens b1, ?_, fun z hz => ?_, by linarith⟩
  · rw [box_eq]; exact ⟨W', b7, b8, b9, fun x _ => b10 x⟩
  · rw [box_eq] at hz; exact (b11 z hz).trans_lt (half_lt_self hδ)

/-- **l. 7902–7923**: the limit law has a positive analytic density in the class -/
theorem limit_density (hm : 0 < m) {ϱ : ℝ} (hϱ : 0 < ϱ) {pj : ℕ → PTwo (E d)} {ν : PTwo (E d)} (hν : Tendsto pj atTop (𝓝 ν)) {Uj gj : ℕ → E d → ℝ} {Fj : ℕ → CE d → ℂ}
    (hU : ∀ j, IsClass m L (Uj j) ∧ HasPotential (pj j) (Uj j)) (hg : ∀ j, IsDens (pj j) (gj j)) (hF : ∀ j : ℕ, ExtendsPast (gj j) (box d (j + 1) ϱ) (Fj j))
    (h : ∀ j : ℕ, ∀ z ∈ box d (j + 1) ϱ, ‖Fj (j + 1) z - Fj j z‖ ≤ (1 / 2) ^ (j + 1)) : ν ∈ targetClass ⊤ m L ∧ HasAnalyticDensity ν.meas := by
  have _ := hm
  choose W hW hKW hFW hFg using hF
  have hsub : ∀ j : ℕ, tube d j ϱ ⊆ box d (j + 1) ϱ := fun j => by
    rw [tube_eq, box_eq]; exact strip_mono ((closedBall_subset_cube _).trans (cube_mono (by linarith))) le_rfl
  refine Strip.limit_density hϱ hν (fun j => (hU j).1) (fun j => (hU j).2) (fun j => (hsub j).trans (hKW j)) hFW (fun j x hx => ?_) fun j z hz => h j z (hsub j hz)
  have hxW : toC x ∈ W j := hKW j (hsub j ⟨by rwa [reC_toC], by rw [imC_toC, norm_zero]; exact hϱ.le⟩)
  rw [hFg j x hxW, eq_dens_of_extends (hU j).2 (hU j).1.1.continuous (hg j) (hW j) (hFW j) (hFg j) x hxW]

end SGF.OneTarget

module
public import SinkhornGradientFlow.Background.ComplexWave
public import SinkhornGradientFlow.Background.RiemannFamily
public import SinkhornGradientFlow.Background.LogFactor

/-! # The site sums at complex points

Support for the convergence on complex boxes (manuscript, Section 5.7, lines 7850 to 7864): the extension of `ρ` tends to
the extension of `H u` locally uniformly, by Riemann summation, and changing the weights by the quotient changes the
extension of `ρ` by little. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {d : ℕ} {𝓛 : Submodule ℤ (E d)} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ}

/-- the extension of a site sum -/
def siteSumC (S : Finset (Fin N × 𝓛)) (m : Fin N → ℝ) (z : Fin N × 𝓛 → E d) (h : E d → ℝ) (w : CE d) : ℂ :=
  ∑ j ∈ S, (m j.1 : ℂ) * ((h (z j) : ℂ) * gaussC (w - toC (z j)))

omit [Fintype κ] [DecidableEq κ] in
theorem toC_sub (x y : E d) : toC x - toC y = toC (x - y) := by ext i; simp

theorem siteSumC_toC (S : Finset (Fin N × 𝓛)) (m : Fin N → ℝ) (z : Fin N × 𝓛 → E d) (h : E d → ℝ) (x : E d) :
    siteSumC S m z h (toC x) = (siteSum S m z h x : ℝ) := by
  rw [siteSumC, siteSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toC_sub, gaussC_toC]; push_cast; ring

theorem differentiable_siteSumC (S : Finset (Fin N × 𝓛)) (m : Fin N → ℝ) (z : Fin N × 𝓛 → E d) (h : E d → ℝ) :
    Differentiable ℂ (siteSumC S m z h) := by
  have := differentiable_gaussC (d := d)
  unfold siteSumC; fun_prop

theorem integrable_gaussC_sub {h : E d → ℝ} (hh : Continuous h) {U : ℝ} (hU : ∀ y, |h y| ≤ U) (z : CE d) :
    Integrable (fun y => (h y : ℂ) * gaussC (z - toC y)) := by
  have hg := (differentiable_gaussC (d := d)).continuous
  have ht := continuous_toC (d := d)
  refine ((integrable_exp_neg_mul_sq (V := E d) (c := 1 / 4) (by norm_num)).const_mul (U * Real.exp (‖z‖ ^ 2 / 2))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Complex.norm_real, mul_assoc]
  exact mul_le_mul (hU y) (norm_gaussC_sub_le z y) (norm_nonneg _) ((abs_nonneg _).trans (hU y))

theorem continuous_integral_gaussC {h : E d → ℝ} (hh : Continuous h) {U : ℝ} (hU : ∀ y, |h y| ≤ U) :
    Continuous fun z : CE d => ∫ y, (h y : ℂ) * gaussC (z - toC y) := by
  have hg := (differentiable_gaussC (d := d)).continuous
  have ht := continuous_toC (d := d)
  refine continuous_iff_continuousAt.2 fun z₀ => continuousAt_of_dominated
    (bound := fun y => U * Real.exp ((‖z₀‖ + 1) ^ 2 / 2) * Real.exp (-(1 / 4 * ‖y‖ ^ 2)))
    (.of_forall fun z => (integrable_gaussC_sub hh hU z).1) ?_
    ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _) (ae_of_all _ fun y => by fun_prop)
  have h1 : ∀ᶠ z in 𝓝 z₀, ‖z‖ < ‖z₀‖ + 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h1] with z hz
  refine ae_of_all _ fun y => ?_
  rw [norm_mul, Complex.norm_real, mul_assoc]
  refine mul_le_mul (hU y) ((norm_gaussC_sub_le z y).trans ?_) (norm_nonneg _) ((abs_nonneg _).trans (hU y))
  gcongr

namespace ArraySpec
section defs
variable (D : ArraySpec (E d) 𝓛 κ N) (a : ℝ) (X : Fin N × 𝓛 → E d)

/-- the extension of `ρ` -/
def ρXC : CE d → ℂ := siteSumC (D.sites a) (D.mass a) (D.pos a X) D.u
/-- the extension of `ρ` with the weights divided by the quotient -/
def ρtC : CE d → ℂ := siteSumC (D.sites a) (D.mass a) (D.pos a X) fun z => D.u z / D.ratio a X z

theorem ρXC_toC (x : E d) : D.ρXC a X (toC x) = (D.ρX a X x : ℝ) := siteSumC_toC _ _ _ _ x
theorem differentiable_ρXC : Differentiable ℂ (D.ρXC a X) := differentiable_siteSumC _ _ _ _
theorem differentiable_ρtC : Differentiable ℂ (D.ρtC a X) := differentiable_siteSumC _ _ _ _
theorem ρtC_toC (x : E d) : D.ρtC a X (toC x) = (D.ρt a X x : ℝ) := siteSumC_toC _ _ _ _ x
end defs

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]
variable {D : ArraySpec (E d) 𝓛 κ N} (hD : D.OK) {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated] {a : ι → ℝ}
  (ha : Tendsto a L (𝓝[>] 0)) {X : ι → Fin N × 𝓛 → E d} (hX : ∀ᶠ i in L, D.IsMotion (a i) (X i))

include hD ha hX in
/-- the sums over the sites of a function that depends on a parameter -/
theorem tendsto_sites_param {G : CE d → E d → ℂ} {z₀ : CE d}
    (hG : Continuous fun q : CE d × E d => G q.1 q.2) {C : ℝ} (hC : 0 ≤ C)
    (hGb : ∀ᶠ z in 𝓝 z₀, ∀ y, ‖G z y‖ ≤ C * Real.exp (-(1 / 4 * ‖y‖ ^ 2))) :
    Tendsto (fun q : ι × CE d => ∑ j ∈ D.sites (a q.1), (D.mass (a q.1) j.1 : ℂ) * G q.2 (D.pos (a q.1) (X q.1) j))
      (L ×ˢ 𝓝 z₀) (𝓝 (gaussConst (E d) * ∫ y, G z₀ y)) := by
  have hβ := hD.β_pos
  have hW : ∀ᶠ i in L, ∀ k, ‖D.w' (a i) k‖ ≤ D.W := by
    filter_upwards [near hD ha, (rate_μ (D := D) ha).eventually_small ha hD.β_pos one_pos] with i h1 h2 k
    have h3 := norm_sub_norm_le (D.w' (a i) k) (D.w k)
    linarith [h1 k, hD.le_W k, (le_abs_self _).trans h2]
  have hXa : ∀ᶠ i in L, ∀ j, ‖X i j‖ ≤ a i := by
    have h1 : Rate L a ((D.J + 1) * D.β) fun i => (a i)⁻¹ * D.r (a i) := by
      simpa using (rate_inv ha).mul (rate_r (D := D) (L := L) (a := a))
    filter_upwards [h1.eventually_small ha (by positivity) one_pos, hX, eventually_pos ha] with i h2 h3 h4 j
    refine (h3.1 j).trans ?_
    have h5 := (le_abs_self _).trans h2
    rwa [inv_mul_le_iff₀ h4, mul_one] at h5
  have hS : ∀ᶠ i in L, ∀ j : Fin N × 𝓛, ‖a i • (D.w' (a i) j.1 + (j.2 : E d))‖ ≤ D.B₀ / a i → j ∈ D.sites (a i) :=
    (ha.eventually (eventually_good hD)).mono fun i h j => (h.mem j).2
  have hfst : Tendsto (Prod.fst : ι × CE d → ι) (L ×ˢ 𝓝 z₀) L := tendsto_fst
  have hG₀ : Integrable (G z₀) :=
    ((integrable_exp_neg_mul_sq (V := E d) (c := 1 / 4) (by norm_num)).const_mul C).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ (hGb.self_of_nhds))
  refine tendsto_riemann_complex (a := fun q : ι × CE d => a q.1) (w' := fun q => D.w' (a q.1)) (X := fun q => X q.1)
    (S := fun q => D.sites (a q.1)) (om := D.om) D.b (ha.comp hfst) (hfst.eventually hW) (hfst.eventually hXa) hD.B₀_pos
    (hfst.eventually hS) hC (by norm_num) hD.cubature.sum_one (G := fun q => G q.2) (fun y => ?_)
    (tendsto_snd.eventually hGb) hG₀
  exact (hG.tendsto (z₀, y)).comp ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)

include hD ha hX in
theorem tendsto_ρXC_integral (z₀ : CE d) : Tendsto (fun q : ι × CE d => D.ρXC (a q.1) (X q.1) q.2) (L ×ˢ 𝓝 z₀)
    (𝓝 (gaussConst (E d) * ∫ y, (D.u y : ℂ) * gaussC (z₀ - toC y))) := by
  have := hD.finite
  have hu := (analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier).1.continuous
  have hg := (differentiable_gaussC (d := d)).continuous
  have ht := continuous_toC (d := d)
  have hU : 0 ≤ D.U := (abs_nonneg _).trans (hD.le_U 0)
  refine tendsto_sites_param hD ha hX (G := fun z y => (D.u y : ℂ) * gaussC (z - toC y)) (by fun_prop)
    (C := D.U * Real.exp ((‖z₀‖ + 1) ^ 2 / 2)) (by positivity) ?_
  have h1 : ∀ᶠ z in 𝓝 z₀, ‖z‖ < ‖z₀‖ + 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h1] with z hz y
  rw [norm_mul, Complex.norm_real, mul_assoc]
  refine mul_le_mul (hD.le_U y) ((norm_gaussC_sub_le z y).trans ?_) (norm_nonneg _) hU
  gcongr

include hD ha hX in
/-- the integral is the extension of `H u` -/
theorem integral_eq_extension [L.NeBot] {ℋ : CE d → ℂ} (hℋ : Differentiable ℂ ℋ)
    (hℋu : ∀ w, ℋ (toC w) = (heat 1 D.u w : ℝ)) (z : CE d) :
    gaussConst (E d) * ∫ y, (D.u y : ℂ) * gaussC (z - toC y) = ℋ z := by
  have := hD.finite
  have hu := (analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier).1.continuous
  obtain ⟨F, hF⟩ : ∃ F : CE d → ℂ, ∀ z, F z = gaussConst (E d) * ∫ y, (D.u y : ℂ) * gaussC (z - toC y) := ⟨_, fun _ => rfl⟩
  have hFc : Continuous F := by
    rw [funext hF]; exact continuous_const.mul (continuous_integral_gaussC hu hD.le_U)
  have hFt : ∀ z₀, Tendsto (fun q : ι × CE d => D.ρXC (a q.1) (X q.1) q.2) (L ×ˢ 𝓝 z₀) (𝓝 (F z₀)) := fun z₀ => by
    rw [hF]; exact tendsto_ρXC_integral hD ha hX z₀
  rw [← hF]
  have hl' : ∀ x y : E d, Differentiable ℂ fun t : ℂ => toC x + t • toC y := fun x y => by fun_prop
  refine congrFun (eq_of_eq_toC_line (F := F) (G := ℋ) (fun x y => ?_) (fun x y => hℋ.comp (hl' x y)) fun x => ?_) z
  · have hl : Continuous fun t : ℂ => toC x + t • toC y := (hl' x y).continuous
    have h1 : TendstoLocallyUniformly (fun i (t : ℂ) => D.ρXC (a i) (X i) (toC x + t • toC y))
        (fun t => F (toC x + t • toC y)) L :=
      tendstoLocallyUniformly_of_prod (hFc.comp hl) fun t =>
        tendsto_prod_comp (F := fun i => D.ρXC (a i) (X i)) hl (hFt (toC x + t • toC y))
    have h2 : ∀ i, Differentiable ℂ fun t : ℂ => D.ρXC (a i) (X i) (toC x + t • toC y) := fun i =>
      (D.differentiable_ρXC (a i) (X i)).comp (hl' x y)
    rw [← differentiableOn_univ]
    exact (tendstoLocallyUniformlyOn_univ.2 h1).differentiableOn (.of_forall fun i => (h2 i).differentiableOn) isOpen_univ
  · rw [hF, hℋu, heat_eq_gconv, gconv, ← integral_const_mul, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [toC_sub, gaussC_toC]; push_cast; ring

variable [L.NeBot] {ℋ : CE d → ℂ} (hℋ : Differentiable ℂ ℋ) (hℋu : ∀ w, ℋ (toC w) = (heat 1 D.u w : ℝ))

include hD ha hX hℋ hℋu in
/-- the extension of `ρ` tends to the extension of `H u` -/
theorem tendsto_ρXC (z₀ : CE d) : Tendsto (fun q : ι × CE d => D.ρXC (a q.1) (X q.1) q.2) (L ×ˢ 𝓝 z₀) (𝓝 (ℋ z₀)) := by
  rw [← integral_eq_extension hD ha hX hℋ hℋu]; exact tendsto_ρXC_integral hD ha hX z₀

include hD ha hX in
/-- the change of the weights changes the extension of `ρ` by little -/
theorem tendsto_ρtC_sub (z₀ : CE d) : Tendsto (fun q : ι × CE d => D.ρtC (a q.1) (X q.1) q.2 - D.ρXC (a q.1) (X q.1) q.2)
    (L ×ˢ 𝓝 z₀) (𝓝 0) := by
  have := hD.finite
  have hu := (analyticOnNhd_factor hD.band hD.meas hD.phase hD.fourier).1.continuous
  have hg := (differentiable_gaussC (d := d)).continuous
  have ht := continuous_toC (d := d)
  have hU : 0 ≤ D.U := (abs_nonneg _).trans (hD.le_U 0)
  -- the sum of the absolute values stays bounded
  have h1 := tendsto_sites_param hD ha hX (z₀ := z₀) (G := fun z y => ((‖(D.u y : ℂ) * gaussC (z - toC y)‖ : ℝ) : ℂ))
    (by fun_prop) (C := D.U * Real.exp ((‖z₀‖ + 1) ^ 2 / 2)) (by positivity) (by
      have h1 : ∀ᶠ z in 𝓝 z₀, ‖z‖ < ‖z₀‖ + 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
      filter_upwards [h1] with z hz y
      rw [Complex.norm_real, norm_norm, norm_mul, Complex.norm_real, mul_assoc]
      refine mul_le_mul (hD.le_U y) ((norm_gaussC_sub_le z y).trans ?_) (norm_nonneg _) hU
      gcongr)
  have h2 : Tendsto (fun q : ι × CE d => 2 * D.ratioErr (a q.1)) (L ×ˢ 𝓝 z₀) (𝓝 (2 * 0)) :=
    (((rate_ratioErr hD ha).tendsto ha hD.β_pos).comp tendsto_fst).const_mul 2
  have h3 := h2.mul h1.norm
  rw [mul_zero, zero_mul] at h3
  refine squeeze_zero_norm' ?_ h3
  have hev : ∀ᶠ i in L, D.Good (a i) ∧ D.IsMotion (a i) (X i) ∧ D.ratioErr (a i) ≤ 1 / 2 := by
    filter_upwards [ha.eventually (eventually_good hD), hX,
      (rate_ratioErr hD ha).eventually_small ha hD.β_pos (half_pos one_pos)] with i g1 g2 g3
    exact ⟨g1, g2, (le_abs_self _).trans g3⟩
  filter_upwards [tendsto_fst.eventually hev] with q hq
  obtain ⟨g1, g2, g3⟩ := hq
  have hm := fun j : Fin N × 𝓛 => mass_pos hD g1.pos j.1
  have hE : 0 ≤ D.ratioErr (a q.1) := by
    obtain ⟨j, hj⟩ := sites_nonempty hD g1 g2
    exact (abs_nonneg _).trans (abs_ratio_sub_one_le g1 g2 (norm_pos_lt g1 g2 hj).le)
  have h4 : ‖∑ j ∈ D.sites (a q.1), (D.mass (a q.1) j.1 : ℂ) *
      ((‖(D.u (D.pos (a q.1) (X q.1) j) : ℂ) * gaussC (q.2 - toC (D.pos (a q.1) (X q.1) j))‖ : ℝ) : ℂ)‖ =
        ∑ j ∈ D.sites (a q.1), D.mass (a q.1) j.1 *
          ‖(D.u (D.pos (a q.1) (X q.1) j) : ℂ) * gaussC (q.2 - toC (D.pos (a q.1) (X q.1) j))‖ := by
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hm j).le (norm_nonneg _))]
  rw [h4, ρtC, ρXC, siteSumC, siteSumC, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have h5 := abs_ratio_sub_one_le g1 g2 (norm_pos_lt g1 g2 hj).le
  set z := D.pos (a q.1) (X q.1) j
  set r := D.ratio (a q.1) (X q.1) z
  have h6 := abs_le.1 h5
  have hr : 1 / 2 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have h7 : |r⁻¹ - 1| ≤ 2 * D.ratioErr (a q.1) := by
    rw [show r⁻¹ - 1 = (1 - r) / r by field_simp, abs_div, abs_of_pos hr0, div_le_iff₀ hr0, abs_sub_comm]
    nlinarith
  have h8 : (D.mass (a q.1) j.1 : ℂ) * (((D.u z / r : ℝ) : ℂ) * gaussC (q.2 - toC z)) -
      (D.mass (a q.1) j.1 : ℂ) * ((D.u z : ℂ) * gaussC (q.2 - toC z)) =
        ((r⁻¹ - 1 : ℝ) : ℂ) * ((D.mass (a q.1) j.1 : ℂ) * ((D.u z : ℂ) * gaussC (q.2 - toC z))) := by
    push_cast; ring
  rw [h8, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hm j).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h7 (mul_nonneg (hm j).le (norm_nonneg _))
end ArraySpec
end SGF

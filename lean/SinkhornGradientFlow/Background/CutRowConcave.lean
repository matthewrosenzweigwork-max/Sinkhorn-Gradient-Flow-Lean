module
public import SinkhornGradientFlow.Background.CutFirstC
public import SinkhornGradientFlow.Background.CutCritical
import SinkhornGradientFlow.Background.CutQuotientC
import SinkhornGradientFlow.Background.CutInverse
import SinkhornGradientFlow.Background.TrigTaylor
import SinkhornGradientFlow.Ranges.TrigMaps

/-! # The quotient near the sites

Manuscript, l. 6579-6604 (N142). The interpolant has a critical point with negative definite Hessian at every site. The residual is small in `C²` on
the retained box, so `log (1 + h)` is strictly concave on the balls of radius `2 r_a` around the retained sites, and its gradient points inward on
the spheres of radius `r_a`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-! ### the interpolant -/

theorem trigPoly_periodic {𝓛 : Submodule ℤ (E d)} {n₀ S : ℝ} {P : E d → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) (x : 𝓛) : (fun y => P (y + x)) = P := by
  obtain ⟨F, c, h1, -, h3⟩ := hP
  exact funext fun y => IsTrig.periodic (F := F) (c := c) h3 (fun k hk => (h1 k hk).1) x y

/-- the bounds of the derivatives -/
theorem trigPoly_jet {𝓛 : Submodule ℤ (E d)} {n₀ S : ℝ} {P : E d → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) (hS : 0 ≤ S) (n : ℕ) (y : E d) :
    ‖iteratedFDeriv ℝ n P y‖ ≤ √n₀ ^ n * S :=
  (Cut.hasBand_trigPoly hP (B := id) (B' := id) (fun _ _ => rfl) fun _ hl => Real.le_sqrt_of_sq_le hl).norm_iteratedFDeriv_le (Real.sqrt_nonneg _) hS n y

theorem Data.S_nonneg (hD : D.OK) (a : ℝ) : 0 ≤ D.C * (D.t a)⁻¹ ^ D.J := by
  have := hD.C_pos; have := D.t_pos a; positivity

/-- the point `z/a` of an unperturbed site -/
theorem Data.inv_smul_pos0 {a : ℝ} (ha : 0 < a) (j : Fin N × D.𝓛) : a⁻¹ • D.pos0 a j = D.wt (D.t a) j.1 + (j.2 : E d) := by
  rw [Data.pos0, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

/-- the interpolant at every site: a critical point with negative definite Hessian -/
theorem interp_sites (hD : D.OK) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ IsTrigPoly D.𝓛 D.n₀ (D.C * (D.t a)⁻¹ ^ D.J) (D.P (D.t a)) ∧ ∀ j : Fin N × D.𝓛,
    gradient (D.P (D.t a)) (a⁻¹ • D.pos0 a j) = 0 ∧ ∀ v, iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j) ![v, v] ≤ -D.c * ‖v‖ ^ 2 := by
  filter_upwards [hD.interp_t, self_mem_nhdsWithin] with a ⟨hP, h⟩ (ha : 0 < a)
  refine ⟨ha, hP, fun j => ?_⟩
  have e := trigPoly_periodic hP j.2
  obtain ⟨-, h1, h2⟩ := h j.1
  rw [Data.inv_smul_pos0 ha]
  constructor
  · rw [← h1]
    conv_rhs => rw [← e]
    rw [gradient, gradient, fderiv_comp_add_right]
  · intro v
    have h3 := h2 v
    rw [← e, iteratedFDeriv_comp_add_right] at h3
    exact h3

/-- **l. 6580–6585** -/
theorem hessian_variation (hF : Full D ϑ χ) : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ j : Fin N × D.𝓛, ∀ z : E d, ‖z - D.pos0 a j‖ ≤ 2 * D.r a →
    ‖iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • z) - iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j)‖ ≤ C * (D.t a)⁻¹ ^ D.J * (D.r a / a) := by
  have hD := hF.ok
  refine ⟨√D.n₀ ^ 3 * D.C * 2, ?_⟩
  filter_upwards [interp_sites hD] with a ⟨ha, hP, _⟩ j z hz
  have hS := Data.S_nonneg hD a
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ 2 (D.P (D.t a))) (s := univ) (C := √D.n₀ ^ 3 * (D.C * (D.t a)⁻¹ ^ D.J))
    (fun x _ => (hP.contDiff.differentiable_iteratedFDeriv (m := 2) (by decide)) x)
    (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact trigPoly_jet hP hS 3 x) convex_univ (mem_univ (a⁻¹ • D.pos0 a j)) (mem_univ (a⁻¹ • z))
  refine h1.trans ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 ha).le]
  calc _ ≤ √D.n₀ ^ 3 * (D.C * (D.t a)⁻¹ ^ D.J) * (a⁻¹ * (2 * D.r a)) := by gcongr
    _ = _ := by rw [div_eq_inv_mul]; ring

/-! ### the quotient -/

/-- `h` is analytic, `1 + h > 0`, and `f_X = log (1 + h)` -/
theorem hX_facts (hF : Full D ϑ χ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e →
    AnalyticOnNhd ℝ (D.hX ϑ a X e) univ ∧ (∀ z, 0 < 1 + D.hX ϑ a X e z) ∧ D.fX ϑ a X e = fun z => Real.log (1 + D.hX ϑ a X e z) := by
  have hD := hF.ok
  filter_upwards [pair_ready hF ⟨1, one_pos⟩] with a ⟨ha, hne, h⟩
  refine ⟨ha, fun X hX e he => ?_⟩
  obtain ⟨k1, -, ⟨b, hb, k3⟩, -, k5, k6⟩ := h X hX e he
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have := hne.to_subtype
  have hG := hD.GD_pos ha hne X
  have e1 (z : E d) : 1 + D.hX ϑ a X e z = D.FD ϑ a X e z / D.GD a X z := by
    rw [Data.hX, sub_div, div_self (hG z).ne', add_sub_cancel]
  have h0 (z : E d) : 0 < 1 + D.hX ϑ a X e z := by rw [e1]; exact div_pos (k5 z) (hG z)
  have e2 : D.fX ϑ a X e = fun z => Real.log (1 + D.hX ϑ a X e z) := funext fun z => by rw [Data.fX, e1]
  have hA : AnalyticOnNhd ℝ (D.fX ϑ a X e) univ := by
    rw [k6 inferInstance]
    exact fun y _ => (Cut.analyticOnNhd_logQ (hD.weight_pos ha X) hb k3 k1 _ (hD.DzE ⟨1, one_pos⟩ y) (mem_univ _)).comp
      ((hD.DzE ⟨1, one_pos⟩ : E d →L[ℝ] E d).analyticAt y)
  have e3 : D.hX ϑ a X e = fun z => Real.exp (D.fX ϑ a X e z) - 1 := funext fun z => by rw [e2, Real.exp_log (h0 z), add_sub_cancel_left]
  refine ⟨?_, h0, e2⟩
  rw [e3]
  exact fun y hy => (hA y hy).rexp'.sub analyticAt_const

/-- the retained sites with their balls lie in the box -/
theorem mem_box {a : ℝ} {j : Fin N × D.𝓛} (hj : j ∈ D.ret a) {z : E d} (hz : ‖z - D.pos0 a j‖ ≤ 2 * D.r a) : z ∈ D.box a := fun i => by
  have h1 : |(z - D.pos0 a j) i| ≤ ‖z - D.pos0 a j‖ := PiLp.norm_apply_le (z - D.pos0 a j) i
  have h2 : |z i| ≤ |(z - D.pos0 a j) i| + |D.pos0 a j i| := by
    have := abs_add_le ((z - D.pos0 a j) i) (D.pos0 a j i)
    rwa [PiLp.sub_apply, sub_add_cancel] at this
  linarith [hj i]

theorem inner_gradient_eq (f : E d → ℝ) (z v : E d) : ⟪gradient f z, v⟫ = fderiv ℝ f z v := InnerProductSpace.toDual_symm_apply

theorem norm_gradient_eq_jet (f : E d → ℝ) (z : E d) : ‖gradient f z‖ = ‖iteratedFDeriv ℝ 1 f z‖ := by
  rw [norm_iteratedFDeriv_one, gradient, LinearIsometryEquiv.norm_map]

theorem abs_two_le (M : E d [×2]→L[ℝ] ℝ) (v : E d) : |M ![v, v]| ≤ ‖M‖ * ‖v‖ ^ 2 := by
  refine (M.le_opNorm ![v, v]).trans ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sq]
  exact le_rfl

/-- the derivatives of `h - ℓ P_t(·/a)` -/
theorem jet_sub {h P : E d → ℝ} (hh : ContDiff ℝ ∞ h) (hP : ContDiff ℝ ∞ P) (l b : ℝ) (i : ℕ) (z : E d) :
    iteratedFDeriv ℝ i (fun z => h z - l * P (b • z)) z = iteratedFDeriv ℝ i h z - (l * b ^ i) • iteratedFDeriv ℝ i P (b • z) := by
  have hP' : ContDiff ℝ i P := hP.of_le (by exact_mod_cast le_top)
  have h1 : ContDiff ℝ i fun z => P (b • z) := hP'.comp (contDiff_const_smul b)
  have h2 : iteratedFDeriv ℝ i (fun z => l * P (b • z)) z = l • iteratedFDeriv ℝ i (fun z => P (b • z)) z :=
    iteratedFDeriv_const_smul_apply (a := l) h1.contDiffAt
  refine (iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := i) (x := z) (f := h) (g := fun z => l * P (b • z)) (hh.of_le (by exact_mod_cast le_top)).contDiffAt
    (contDiff_const.mul h1).contDiffAt).trans ?_
  rw [h2, iteratedFDeriv_comp_const_smul b hP', smul_smul]

private theorem mul_le_one_of {x y : ℝ} (hx : x ≤ 1) (hy0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by
  calc x * y ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

/-- the small quantities of l. 6586-6592 -/
theorem eventually_scales (hD : D.OK) (C : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a ≤ 1 ∧ D.l a ≤ 1 ∧ D.r a ≤ 1 ∧ D.r a ≤ η ∧
    |C| * D.l a * (D.t a)⁻¹ ^ D.J ≤ η ∧ |C| * (D.t a)⁻¹ ^ D.J * (D.r a / a) ≤ η := by
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  obtain ⟨h1, -, h3⟩ := parameter_limits hD
  have h4 : Tendsto (fun a => |C| * (D.t a ^ (D.L₁ - D.J) / a)) (𝓝[>] 0) (𝓝 0) := by simpa using h3.const_mul |C|
  have h5 : Tendsto D.r (𝓝[>] 0) (𝓝 0) := by simpa using hD.tendsto_r 0
  filter_upwards [hsc, (hD.tendsto_ratio |C|).eventually_le_const hη, h4.eventually_le_const hη, h5.eventually_le_const hη] with a ⟨ha, ha1, hr, ht, _⟩ k1 k2 k3
  refine ⟨ha, ha1, ?_, hr.trans ha1, k3, k1, le_trans (le_of_eq ?_) k2⟩
  · rw [Data.l]
    exact mul_le_one_of (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (Real.rpow_nonneg (D.t_pos a).le _) (Real.rpow_le_one (D.t_pos a).le ht hD.B_pos.le)
  · rw [← (h1 a ha).2]; ring

/-- **l. 6586–6592** -/
theorem ratio_derivatives (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) {η : ℝ} (hη : 0 < η) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → (∀ z ∈ D.box a, |D.hX ϑ a X e z| ≤ η) ∧ ∀ j ∈ D.ret a, gradient (D.P (D.t a)) (a⁻¹ • D.pos0 a j) = 0 ∧
      ‖gradient (D.hX ϑ a X e) (D.pos0 a j)‖ ≤ η * (D.l a * D.r a ^ 2) ∧ ∀ z, ‖z - D.pos0 a j‖ ≤ 2 * D.r a →
        ‖iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z - (D.l a * a⁻¹ ^ 2) • iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j)‖ ≤ η * (D.l a * a⁻¹ ^ 2) := by
  have hD := hF.ok
  obtain ⟨C, hC⟩ := hessian_variation hF
  filter_upwards [hX_facts hF, interp_sites hD, hC, hR (η / 2) (half_pos hη), eventually_scales hD D.C (half_pos hη), eventually_scales hD C (half_pos hη)] with
    a ⟨ha, h1⟩ ⟨_, hP, h2⟩ h3 h4 ⟨_, ha1, hl1, hr1, _, k1, _⟩ ⟨_, _, _, _, _, _, k2⟩ X hX e he
  obtain ⟨hA, -, -⟩ := h1 X hX e he
  have hh : ContDiff ℝ ∞ (D.hX ϑ a X e) := hA.contDiff
  have hl := D.l_pos a
  have hr := D.r_pos a
  have hlr : D.l a * D.r a ^ 2 ≤ 1 := mul_le_one_of hl1 (by positivity) (pow_le_one₀ hr.le hr1)
  have jet (i : ℕ) (z : E d) : iteratedFDeriv ℝ i (fun z => D.hX ϑ a X e z - D.l a * D.Pa a z) z =
      iteratedFDeriv ℝ i (D.hX ϑ a X e) z - (D.l a * a⁻¹ ^ i) • iteratedFDeriv ℝ i (D.P (D.t a)) (a⁻¹ • z) := jet_sub hh hP.contDiff _ _ i z
  refine ⟨fun z hz => ?_, fun j hj => ⟨(h2 j).1, ?_, fun z hz => ?_⟩⟩
  · have h5 := h4 X hX e he z hz 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h5
    have h6 := trigPoly_jet hP (Data.S_nonneg hD a) 0 (a⁻¹ • z)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul] at h6
    have h7 : |D.l a * D.Pa a z| ≤ η / 2 := by
      rw [abs_mul, abs_of_pos hl]
      calc _ ≤ D.l a * (D.C * (D.t a)⁻¹ ^ D.J) := mul_le_mul_of_nonneg_left h6 hl.le
        _ = |D.C| * D.l a * (D.t a)⁻¹ ^ D.J := by rw [abs_of_pos hD.C_pos]; ring
        _ ≤ _ := k1
    calc _ = |(D.hX ϑ a X e z - D.l a * D.Pa a z) + D.l a * D.Pa a z| := by rw [sub_add_cancel]
      _ ≤ η / 2 * (D.l a * D.r a ^ 2) + η / 2 := (abs_add_le _ _).trans (add_le_add h5 h7)
      _ ≤ η / 2 * 1 + η / 2 := by gcongr
      _ = η := by ring
  · have h5 := h4 X hX e he _ (mem_box hj (z := D.pos0 a j) (by rw [sub_self, norm_zero]; positivity)) 1 one_le_two
    have h6 : iteratedFDeriv ℝ 1 (D.P (D.t a)) (a⁻¹ • D.pos0 a j) = 0 := by rw [← norm_eq_zero, ← norm_gradient_eq_jet, (h2 j).1, norm_zero]
    rw [jet, h6, smul_zero, sub_zero] at h5
    rw [norm_gradient_eq_jet]
    exact h5.trans (by gcongr; linarith)
  · have h5 := h4 X hX e he z (mem_box hj hz) 2 le_rfl
    rw [jet] at h5
    have h6 : ‖(D.l a * a⁻¹ ^ 2) • (iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • z) - iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j))‖ ≤ D.l a * a⁻¹ ^ 2 * (η / 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((h3 j z hz).trans (le_trans ?_ k2)) (by positivity)
      have := D.t_pos a
      gcongr; exact le_abs_self C
    have h7 : D.r a ^ 2 ≤ a⁻¹ ^ 2 := (pow_le_one₀ hr.le hr1).trans (one_le_pow₀ ((one_le_inv₀ ha).2 ha1))
    calc _ = ‖(iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z - (D.l a * a⁻¹ ^ 2) • iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • z)) +
          (D.l a * a⁻¹ ^ 2) • (iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • z) - iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j))‖ := by
          rw [smul_sub]; congr 1; abel
      _ ≤ η / 2 * (D.l a * D.r a ^ 2) + D.l a * a⁻¹ ^ 2 * (η / 2) := (norm_add_le _ _).trans (add_le_add h5 h6)
      _ ≤ η / 2 * (D.l a * a⁻¹ ^ 2) + D.l a * a⁻¹ ^ 2 * (η / 2) := by gcongr
      _ = _ := by ring

/-- **l. 6593–6604** -/
theorem log_ratio_concave (hF : Full D ϑ χ) (hR : SmallResidual D ϑ χ) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X →
    ∀ e, D.IsInverse χ a X e → ∀ j ∈ D.ret a, ‖gradient (D.fX ϑ a X e) (D.pos0 a j)‖ ≤ η * (D.l a * D.r a ^ 2) ∧
      (∀ z, ‖z - D.pos0 a j‖ ≤ 2 * D.r a → ∀ v, iteratedFDeriv ℝ 2 (D.fX ϑ a X e) z ![v, v] =
          iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z ![v, v] / (1 + D.hX ϑ a X e z) - ⟪gradient (D.hX ϑ a X e) z, v⟫ ^ 2 / (1 + D.hX ϑ a X e z) ^ 2 ∧
        iteratedFDeriv ℝ 2 (D.fX ϑ a X e) z ![v, v] ≤ -(c₁ * D.l a * a⁻¹ ^ 2) * ‖v‖ ^ 2) ∧
      ∀ z, ‖z - D.pos0 a j‖ = D.r a → ⟪z - D.pos0 a j, gradient (D.fX ϑ a X e) z⟫ ≤ η * (D.l a * D.r a ^ 3) - c₁ * D.l a * D.r a ^ 2 / a ^ 2 ∧
        η * (D.l a * D.r a ^ 3) - c₁ * D.l a * D.r a ^ 2 / a ^ 2 < 0 := by
  have hD := hF.ok
  have hc := hD.c_pos
  refine ⟨D.c / 4, by positivity, fun η hη => ?_⟩
  obtain ⟨η', hη', e1, e2, e3⟩ : ∃ η' > 0, η' ≤ 1 / 2 ∧ η' ≤ D.c / 2 ∧ η' ≤ η / 2 :=
    ⟨min (1 / 2) (min (D.c / 2) (η / 2)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  filter_upwards [hX_facts hF, interp_sites hD, ratio_derivatives hF hR hη', eventually_scales hD 0 (show 0 < D.c / (8 * η) by positivity)] with
    a ⟨ha, h1⟩ ⟨_, _, h2⟩ h3 ⟨_, ha1, _, _, hrη, _⟩ X hX e he j hj
  obtain ⟨hA, h0, hf⟩ := h1 X hX e he
  have hh : ContDiff ℝ 2 (D.hX ϑ a X e) := hA.contDiff
  have hl := D.l_pos a
  have hr := D.r_pos a
  obtain ⟨k1, k2⟩ := h3 X hX e he
  obtain ⟨-, k3, k4⟩ := k2 j hj
  have key := fun z v => Cut.fderiv_two_eq (z := z) hh.contDiffAt (h0 z) v
  have hinv {z : E d} (hz : z ∈ D.box a) : (1 + D.hX ϑ a X e z)⁻¹ ≤ 2 ∧ 1 / 2 ≤ (1 + D.hX ϑ a X e z)⁻¹ := by
    have h4 := abs_le.1 ((k1 z hz).trans e1)
    constructor
    · rw [inv_le_comm₀ (h0 z) two_pos]; linarith
    · rw [le_inv_comm₀ (by norm_num) (h0 z)]; linarith
  have hess {z : E d} (hz : ‖z - D.pos0 a j‖ ≤ 2 * D.r a) (v : E d) : iteratedFDeriv ℝ 2 (D.fX ϑ a X e) z ![v, v] ≤ -(D.c / 4 * D.l a * a⁻¹ ^ 2) * ‖v‖ ^ 2 := by
    have h4 := abs_two_le (iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z - (D.l a * a⁻¹ ^ 2) • iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j)) v
    have h5 : ‖iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z - (D.l a * a⁻¹ ^ 2) • iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • D.pos0 a j)‖ * ‖v‖ ^ 2 ≤
        D.c / 2 * (D.l a * a⁻¹ ^ 2) * ‖v‖ ^ 2 := by gcongr; exact (k4 z hz).trans (by gcongr)
    have h6 := mul_le_mul_of_nonneg_left ((h2 j).2 v) (show 0 ≤ D.l a * a⁻¹ ^ 2 by positivity)
    have h7 : iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z ![v, v] ≤ -(D.c / 2 * (D.l a * a⁻¹ ^ 2) * ‖v‖ ^ 2) := by
      have h8 := (le_abs_self _).trans (h4.trans h5)
      rw [sub_apply, smul_apply, smul_eq_mul] at h8
      linarith
    rw [hf, (key z v).2.2]
    have h8 := (hinv (mem_box hj hz)).2
    have h9 : 0 ≤ D.c / 2 * (D.l a * a⁻¹ ^ 2) * ‖v‖ ^ 2 := by positivity
    have h10 : (1 + D.hX ϑ a X e z)⁻¹ * iteratedFDeriv ℝ 2 (D.hX ϑ a X e) z ![v, v] ≤ -(1 / 2 * (D.c / 2 * (D.l a * a⁻¹ ^ 2) * ‖v‖ ^ 2)) := by nlinarith
    linarith [sq_nonneg ((1 + D.hX ϑ a X e z)⁻¹ * fderiv ℝ (D.hX ϑ a X e) z v)]
  have hgrad : ‖gradient (D.fX ϑ a X e) (D.pos0 a j)‖ ≤ η * (D.l a * D.r a ^ 2) := by
    have h4 : gradient (D.fX ϑ a X e) (D.pos0 a j) = (1 + D.hX ϑ a X e (D.pos0 a j))⁻¹ • gradient (D.hX ϑ a X e) (D.pos0 a j) := by
      rw [gradient, hf, (key _ 0).1.fderiv, map_smul]; rfl
    have h5 := (hinv (mem_box hj (z := D.pos0 a j) (by rw [sub_self, norm_zero]; positivity))).1
    rw [h4, norm_smul, Real.norm_of_nonneg (inv_pos.2 (h0 _)).le]
    calc _ ≤ 2 * (η / 2 * (D.l a * D.r a ^ 2)) := mul_le_mul h5 (k3.trans (by gcongr)) (norm_nonneg _) zero_le_two
      _ = _ := by ring
  refine ⟨hgrad, fun z hz v => ⟨?_, hess hz v⟩, fun z hz => ⟨?_, ?_⟩⟩
  · rw [hf, (key z v).2.2, inner_gradient_eq]
    generalize 1 + D.hX ϑ a X e z = q
    ring
  · have hcb {w : E d} (hw : w ∈ Metric.closedBall (D.pos0 a j) (D.r a)) : ‖w - D.pos0 a j‖ ≤ 2 * D.r a := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw; linarith
    have h4 := Cut.radial_deriv_le (L := D.fX ϑ a X e) (B := D.c / 4 * D.l a * a⁻¹ ^ 2) hr (fun w _ => by rw [hf]; exact (key w 0).2.1) (fun w hw => hess (hcb hw)) hz
    have h5 : fderiv ℝ (D.fX ϑ a X e) (D.pos0 a j) (z - D.pos0 a j) ≤ η * (D.l a * D.r a ^ 2) * D.r a := by
      rw [← inner_gradient_eq]
      refine (real_inner_le_norm _ _).trans ?_
      rw [hz]; gcongr
    rw [real_inner_comm, inner_gradient_eq]
    calc _ ≤ η * (D.l a * D.r a ^ 2) * D.r a - D.c / 4 * D.l a * a⁻¹ ^ 2 * D.r a ^ 2 := h4.trans (by gcongr)
      _ = _ := by rw [inv_pow]; ring
  · have h4 : η * D.r a ≤ D.c / 8 := by
      calc _ ≤ η * (D.c / (8 * η)) := by gcongr
        _ = _ := by field_simp
    have h5 : η * (D.l a * D.r a ^ 3) ≤ D.c / 8 * (D.l a * D.r a ^ 2) := by
      calc _ = η * D.r a * (D.l a * D.r a ^ 2) := by ring
        _ ≤ _ := by gcongr
    have h6 : D.c / 4 * D.l a * D.r a ^ 2 ≤ D.c / 4 * D.l a * D.r a ^ 2 / a ^ 2 := le_div_self (by positivity) (by positivity) (pow_le_one₀ ha.le ha1)
    have h7 : 0 < D.c * (D.l a * D.r a ^ 2) := by positivity
    linarith

end SGF.Arr

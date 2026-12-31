module
public import SinkhornGradientFlow.Nested.MeshResidual
import SinkhornGradientFlow.Nested.MeshTruncate
import SinkhornGradientFlow.Nested.MeshInverse
import SinkhornGradientFlow.Background.CutCritical
import SinkhornGradientFlow.Background.CutScale

/-! # N219: the logarithm of the quotient near the sites

Manuscript, l. 10215-10220. The polynomial `P_t` has critical points with negative second derivative at all translates of the nodes; the
variation of its second derivative over a ball of radius `r_a/a` is `O(t^{-J} r_a/a)`, and the residual is `o(ℓ_a r_a²)`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped Nat ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

theorem trigPoly_periodic {𝓛 : Submodule ℤ (E d)} {n₀ S : ℝ} {P : E d → ℝ} (h : IsTrigPoly 𝓛 n₀ S P) {l : E d} (hl : l ∈ 𝓛) (x : E d) : P (x + l) = P x := by
  obtain ⟨F, c, h1, -, h3⟩ := h
  have : (P (x + l) : ℂ) = P x := by
    rw [h3, h3]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨n, hn⟩ := (h1 q hq).1 l hl
    have e1 : Complex.I * ((⟪q, x + l⟫ : ℝ) : ℂ) = Complex.I * (⟪q, x⟫ : ℝ) + n * (2 * Real.pi * Complex.I) := by rw [inner_add_right, hn]; push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact_mod_cast this

/-- the second derivative is Lipschitz -/
theorem hessian_lipschitz {K m : ℝ} {f : E d → ℝ} (hf : Arr.HasBand K m f) (hK : 0 ≤ K) (hm : 0 ≤ m) (x y v : E d) :
    iteratedFDeriv ℝ 2 f x ![v, v] ≤ iteratedFDeriv ℝ 2 f y ![v, v] + K ^ 3 * m * ‖x - y‖ * ‖v‖ ^ 2 := by
  have hc : ContDiff ℝ ∞ f := hf.contDiff
  have h1 : ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤ K ^ 3 * m * ‖x - y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => (hc.differentiable_iteratedFDeriv (m := 2) (WithTop.coe_lt_coe.2 (ENat.coe_lt_top 2))) z)
      (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hf.norm_iteratedFDeriv_le hK hm 3 z) (mem_univ y) (mem_univ x)
  have h2 := (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y).le_opNorm ![v, v]
  rw [Fin.prod_univ_two] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousMultilinearMap.sub_apply, Real.norm_eq_abs] at h2
  have h3 := (abs_le.1 h2).2
  have h4 : ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ * (‖v‖ * ‖v‖) ≤ K ^ 3 * m * ‖x - y‖ * (‖v‖ * ‖v‖) := by gcongr
  rw [← sq] at h4 h3
  linarith

theorem norm_gradient_eq (f : E d → ℝ) (z : E d) : ‖gradient f z‖ = ‖iteratedFDeriv ℝ 1 f z‖ := by
  rw [norm_iteratedFDeriv_one, gradient, LinearIsometryEquiv.norm_map]

/-- the residual is `o(ℓ_a r_a²)` -/
theorem residual_small {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ} (hv : IsBandLimitedFactor v)
    {η : ℝ} (hη : 0 < η) : Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z ∈ D.box e a, ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (D.Rem ϑ e a α v X f) z‖ ≤ η * (D.l a * D.r a ^ 2) := by
  have hK0 := hF.ok.KK_pos k
  obtain ⟨h1, h2, C', h⟩ := residual hF hlam k hB
  obtain ⟨C, h⟩ := h v hv
  have t1 := (Arr.tendsto_power_exp C' 0 h1).const_mul |C|
  have t2 := (Arr.tendsto_power_exp C' 0 h2).const_mul |C|
  rw [mul_zero] at t1 t2
  have hη2 : 0 < η / 2 := by positivity
  refine (h.and (Along.of_scale hK0 ((t1.eventually_le_const hη2).and (t2.eventually_le_const hη2)))).mono hK0 fun e a α he ha hα hα1 _ ⟨h3, h4, h5⟩ X hX f hf z hz i hi => ?_
  refine (h3 X hX f hf z hz i hi).trans ?_
  rw [zero_div, Real.exp_zero, mul_one] at h4 h5
  have hl := Par.l_pos (D := D) a
  have hr := Par.r_pos (D := D) a
  rw [mul_comm η]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set x := Real.exp (-(((D.θ₀ ^ 2 - D.us ^ 2) / 2 - (D.B + 2 * D.L₁) * D.b) / a ^ 2))
  set y := Real.exp (-((D.δ ^ 2 / 16 - (D.J + 2 * D.L₁) * D.b) / a ^ 2))
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  calc _ ≤ |C| * a⁻¹ ^ C' * (x + y) := by gcongr; exact le_abs_self _
    _ = |C| * (a⁻¹ ^ C' * x) + |C| * (a⁻¹ ^ C' * y) := by ring
    _ ≤ _ := by linarith

/-- `F/G` and `F/G - 1 = ℓ P_t(·/a) + 𝓡` -/
theorem quotient_facts {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → (∀ z, 0 < D.GD e a α v X z) ∧ ContDiff ℝ ∞ (D.GD e a α v X) ∧ ContDiff ℝ ∞ (D.FD ϑ e a α v X f) ∧
      ∀ z, D.FD ϑ e a α v X f z / D.GD e a α v X z = 1 + (D.l a * D.P (D.t a) (a⁻¹ • z) + D.Rem ϑ e a α v X f z) := by
  have hK0 := hF.ok.KK_pos k
  refine ((factors_smooth hF hlam k hv).and (along_second hF hlam k hv hF.ok.B₀_pos)).mono hK0 fun e a α he ha hα hα1 _ ⟨h7, h11⟩ X hX f hf => ?_
  obtain ⟨-, -, -, -, s5, s6⟩ := h7 X hX
  obtain ⟨-, -, -, hpos, -, -⟩ := h11 X hX
  have hG : ∀ z, 0 < D.GD e a α v X z := fun z => by
    have h1 := (transforms_eq D ϑ e a α v X f z).1
    have h2 : 0 < Real.exp (-‖α • z‖ ^ 2 / 2) * D.GD e a α v X z := h1 ▸ hpos (α • z)
    exact pos_of_mul_pos_right h2 (Real.exp_pos _).le
  refine ⟨hG, s5, (s6 f hf).2, fun z => ?_⟩
  have := (hG z).ne'
  rw [Par.Rem]; field_simp; ring

/-- the retained sites and their balls lie in the box -/
theorem ball_subset_box {D : Par d N} {e a : ℝ} {j : Fin N × D.𝓛} (hj : j ∈ D.ret e a) {z : E d} (hz : ‖z - D.pos0 a j‖ ≤ D.r a) : z ∈ D.box e a := fun i => by
  have h1 := hj i
  have h2 := (abs_apply_le_norm (z - D.pos0 a j) i).trans hz
  have h3 : z i = D.pos0 a j i + (z - D.pos0 a j) i := by simp
  have h4 := Par.r_pos (D := D) a
  rw [h3]
  exact (abs_add_le _ _).trans (by linarith)

/-- `|F/G - 1| ≤ C ℓ t^{-J}` on the box, small -/
theorem quotient_bound {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => (D.C + 1) * (D.l a * (D.t a)⁻¹ ^ D.J) ≤ 1 / 4 ∧ ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ z ∈ D.box e a,
      |D.l a * D.P (D.t a) (a⁻¹ • z) + D.Rem ϑ e a α v X f z| ≤ (D.C + 1) * (D.l a * (D.t a)⁻¹ ^ D.J) := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  have hC := hD.C_pos
  have hb := hD.b_pos
  have hBJ : 0 < (D.B - D.J) * D.b := mul_pos (by linarith [hD.B_gt]) hb
  have t1 := (Arr.tendsto_power_exp 0 0 hBJ).const_mul (D.C + 1)
  rw [mul_zero] at t1
  refine ((residual_small hF hlam k hB hv one_pos).and (Along.of_scale hK0 ((t1.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)).and
    ((hD.tendsto_t.eventually hD.interp).and ((hD.r_le 0 one_pos).and (hD.t_le 0 one_pos)))))).mono hK0 fun e a α he ha hα hα1 _ ⟨h1, h2, h3, h4, h5⟩ => ?_
  have ht := Par.t_pos (D := D) a
  have hl := Par.l_pos (D := D) a
  have hr := Par.r_pos (D := D) a
  constructor
  · refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans h2
    have h12 := Par.l_mul D a
    have h13 : 1 ≤ Real.exp (D.us ^ 2 / (2 * a ^ 2)) := Real.one_le_exp (by positivity)
    rw [Real.rpow_zero, zero_div, Real.exp_zero, one_mul, one_mul, ← h12]
    exact le_mul_of_one_le_right (by positivity) h13
  · intro X hX f hf z hz
    have h6 := h1 X hX f hf z hz 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul] at h6
    have hP : Arr.HasBand (√D.n₀) (D.C * (D.t a)⁻¹ ^ D.J) (D.P (D.t a)) :=
      Cut.hasBand_trigPoly h3.1 (B := fun y => y) (B' := fun l => l) (fun l y => rfl) fun l hl => Real.le_sqrt_of_sq_le hl
    have h7 := hP.abs_le (Real.sqrt_nonneg _) (by positivity) (a⁻¹ • z)
    have h8 : 1 ≤ (D.t a)⁻¹ ^ D.J := one_le_pow₀ ((one_le_inv₀ ht).2 (by simpa using h5))
    have h9 : D.r a ^ 2 ≤ 1 := pow_le_one₀ hr.le (by simpa using h4)
    calc _ ≤ |D.l a * D.P (D.t a) (a⁻¹ • z)| + |D.Rem ϑ e a α v X f z| := abs_add_le _ _
      _ ≤ D.l a * (D.C * (D.t a)⁻¹ ^ D.J) + D.l a * (D.t a)⁻¹ ^ D.J := by
        rw [abs_mul, abs_of_pos hl]
        exact add_le_add (mul_le_mul_of_nonneg_left h7 hl.le) (h6.trans (mul_le_mul_of_nonneg_left (h9.trans h8) hl.le))
      _ = _ := by ring

/-- **l. 10215–10220** -/
theorem log_ratio_at_sites {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hB : IsLarge D ϑ χ lam k) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∀ η : ℝ, 0 < η → Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ∀ f, D.IsInverse χ e a α v X f → ∀ j ∈ D.ret e a,
      ‖gradient (D.fX ϑ e a α v X f) (D.pos0 a j)‖ ≤ η * (D.l a * D.r a ^ 2) ∧
      (∀ z ∈ Metric.closedBall (D.pos0 a j) (D.r a), ∀ y, iteratedFDeriv ℝ 2 (D.fX ϑ e a α v X f) z ![y, y] ≤ -(c₁ * D.l a * a⁻¹ ^ 2) * ‖y‖ ^ 2) ∧
      ∀ z, ‖z - D.pos0 a j‖ = D.r a → ⟪gradient (D.fX ϑ e a α v X f) z, z - D.pos0 a j⟫ < 0 := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  have hC := hD.C_pos
  have hc := hD.c_pos
  have hb := hD.b_pos
  refine ⟨D.c / 8, by positivity, fun v hv η hη => ?_⟩
  set η' := min (η / 2) (D.c / 64) with hη'
  have hη0 : 0 < η' := by positivity
  set L := √D.n₀ ^ 3 * D.C with hL
  have hLJ : 0 < (D.L₁ - D.J) * D.b := mul_pos (by linarith [hD.L₁_gt]) hb
  have t1 := (Arr.tendsto_power_exp 1 0 hLJ).const_mul L
  rw [mul_zero] at t1
  have r1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ≤ 1 := by filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with a h using h.2.le
  refine (((residual_small hF hlam k hB hv hη0).and (quotient_facts (ϑ := ϑ) hF hlam k hv)).and ((quotient_bound hF hlam k hB hv).and (Along.of_scale hK0 ((t1.eventually_le_const (show 0 < D.c / 2 by positivity)).and
    ((hD.tendsto_t.eventually hD.interp).and ((hD.r_le 0 one_pos).and r1)))))).mono hK0 fun e a α he ha hα hα1 _ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, h8⟩ X hX f hf j hj => ?_
  have ht := Par.t_pos (D := D) a
  have hl := Par.l_pos (D := D) a
  have hr := Par.r_pos (D := D) a
  have hr1 : D.r a ≤ 1 := by simpa using h7
  have ha1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 h8
  have ha2 : 1 ≤ a⁻¹ ^ 2 := one_le_pow₀ ha1
  obtain ⟨q1, q2, q3, q4⟩ := h2 X hX f hf
  have hP : Arr.HasBand (√D.n₀) (D.C * (D.t a)⁻¹ ^ D.J) (D.P (D.t a)) :=
    Cut.hasBand_trigPoly h6.1 (B := fun y => y) (B' := fun l => l) (fun l y => rfl) fun l hl => Real.le_sqrt_of_sq_le hl
  have cP : ContDiff ℝ ∞ (D.P (D.t a)) := hP.contDiff
  have cPs : ContDiff ℝ ∞ fun z => D.l a * D.P (D.t a) (a⁻¹ • z) := contDiff_const.mul (cP.comp (contDiff_id.const_smul a⁻¹))
  have cR : ContDiff ℝ ∞ (D.Rem ϑ e a α v X f) := by
    have : D.Rem ϑ e a α v X f = fun z => D.FD ϑ e a α v X f z / D.GD e a α v X z - 1 - D.l a * D.P (D.t a) (a⁻¹ • z) := by funext z; rw [q4]; ring
    rw [this]
    exact ((q3.div q2 fun z => (q1 z).ne').sub contDiff_const).sub cPs
  set h : E d → ℝ := fun z => D.l a * D.P (D.t a) (a⁻¹ • z) + D.Rem ϑ e a α v X f z with hh
  have ch : ContDiff ℝ ∞ h := cPs.add cR
  have e1 : D.fX ϑ e a α v X f = fun z => Real.log (1 + h z) := by funext z; rw [Par.fX, q4]
  have hz0 : a⁻¹ • D.pos0 a j = D.wt (D.t a) j.1 + (j.2 : E d) := inv_smul_smul₀ ha.ne' _
  have hper : (fun x => D.P (D.t a) (x + (j.2 : E d))) = D.P (D.t a) := funext fun x => trigPoly_periodic h6.1 j.2.2 x
  obtain ⟨-, h9, h10⟩ := h6.2 j.1
  -- the derivatives at the site
  have hle : ∀ (n : ℕ), (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n => by exact_mod_cast le_top
  have d1 : ∀ n : ℕ, iteratedFDeriv ℝ n (D.P (D.t a)) (D.wt (D.t a) j.1 + (j.2 : E d)) = iteratedFDeriv ℝ n (D.P (D.t a)) (D.wt (D.t a) j.1) := fun n => by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := D.P (D.t a)) n (j.2 : E d) (D.wt (D.t a) j.1)
    rw [hper] at this
    exact this.symm
  have d2 : ∀ (n : ℕ) (z : E d), iteratedFDeriv ℝ n h z = D.l a • (a⁻¹ ^ n • iteratedFDeriv ℝ n (D.P (D.t a)) (a⁻¹ • z)) + iteratedFDeriv ℝ n (D.Rem ϑ e a α v X f) z := fun n z => by
    have g1 := iteratedFDeriv_add_apply (i := n) (x := z) (cPs.of_le (hle n)).contDiffAt (cR.of_le (hle n)).contDiffAt
    have g2 : iteratedFDeriv ℝ n (fun z => D.l a • D.P (D.t a) (a⁻¹ • z)) z = D.l a • iteratedFDeriv ℝ n (fun z => D.P (D.t a) (a⁻¹ • z)) z :=
      iteratedFDeriv_const_smul_apply' ((cP.comp (contDiff_id.const_smul a⁻¹)).of_le (hle n)).contDiffAt
    rw [iteratedFDeriv_comp_const_smul a⁻¹ (cP.of_le (hle n))] at g2
    rw [← g2]; exact g1
  have hbox : ∀ z ∈ Metric.closedBall (D.pos0 a j) (D.r a), z ∈ D.box e a := fun z hz => ball_subset_box hj (by rwa [← dist_eq_norm])
  have hz0b : D.pos0 a j ∈ Metric.closedBall (D.pos0 a j) (D.r a) := Metric.mem_closedBall_self hr.le
  have hgrad : ‖gradient h (D.pos0 a j)‖ ≤ η' * (D.l a * D.r a ^ 2) := by
    have g3 : iteratedFDeriv ℝ 1 (D.P (D.t a)) (D.wt (D.t a) j.1) = 0 := by rw [← norm_eq_zero, ← norm_gradient_eq, h9, norm_zero]
    rw [norm_gradient_eq, d2, hz0, d1, g3, smul_zero, smul_zero, zero_add]
    exact h1 X hX f hf _ (hbox _ hz0b) 1 (by norm_num)
  have hhess : ∀ z ∈ Metric.closedBall (D.pos0 a j) (D.r a), ∀ y, iteratedFDeriv ℝ 2 h z ![y, y] ≤ -(D.c / 4 * a⁻¹ ^ 2 * D.l a) * ‖y‖ ^ 2 := fun z hz y => by
    have g4 := hessian_lipschitz hP (Real.sqrt_nonneg _) (by positivity) (a⁻¹ • z) (a⁻¹ • D.pos0 a j) y
    rw [hz0, d1] at g4
    have g5 := h10 y
    have g6 : ‖a⁻¹ • z - (D.wt (D.t a) j.1 + (j.2 : E d))‖ ≤ a⁻¹ * D.r a := by
      rw [← hz0, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; gcongr; exact hz
    have g7 : √D.n₀ ^ 3 * (D.C * (D.t a)⁻¹ ^ D.J) * (a⁻¹ * D.r a) ≤ D.c / 2 := by
      refine le_trans (le_of_eq ?_) h5
      have g8 : (D.t a)⁻¹ ^ D.J * D.r a = Real.exp (-((D.L₁ - D.J) * D.b / a ^ 2)) := by rw [Par.inv_t_pow, Par.r_eq, ← Real.exp_add]; congr 1; ring
      rw [← g8, Real.rpow_one, zero_div, Real.exp_zero, hL]; ring
    have g9 : iteratedFDeriv ℝ 2 (D.P (D.t a)) (a⁻¹ • z) ![y, y] ≤ -(D.c / 2) * ‖y‖ ^ 2 := by
      have g10 : √D.n₀ ^ 3 * (D.C * (D.t a)⁻¹ ^ D.J) * ‖a⁻¹ • z - (D.wt (D.t a) j.1 + (j.2 : E d))‖ ≤ D.c / 2 := (mul_le_mul_of_nonneg_left g6 (by positivity)).trans g7
      nlinarith [mul_le_mul_of_nonneg_right g10 (sq_nonneg ‖y‖)]
    have g11 := h1 X hX f hf z (hbox z hz) 2 le_rfl
    have g12 := (iteratedFDeriv ℝ 2 (D.Rem ϑ e a α v X f) z).le_opNorm ![y, y]
    rw [Fin.prod_univ_two] at g12
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at g12
    have g13 : η' * (D.l a * D.r a ^ 2) ≤ D.c / 4 * a⁻¹ ^ 2 * D.l a := by
      have : η' ≤ D.c / 4 := (min_le_right _ _).trans (by linarith)
      have g14 : D.r a ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      calc _ ≤ D.c / 4 * (D.l a * 1) := by gcongr
        _ = D.c / 4 * 1 * D.l a := by ring
        _ ≤ _ := by gcongr
    have g15 : iteratedFDeriv ℝ 2 (D.Rem ϑ e a α v X f) z ![y, y] ≤ D.c / 4 * a⁻¹ ^ 2 * D.l a * ‖y‖ ^ 2 := by
      refine ((le_abs_self _).trans g12).trans ?_
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (g11.trans g13) (sq_nonneg _)
    rw [d2]
    simp only [ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
    have g16 := mul_le_mul_of_nonneg_left g9 (show 0 ≤ D.l a * a⁻¹ ^ 2 by positivity)
    linarith
  have hsm : ∀ z ∈ Metric.closedBall (D.pos0 a j) (D.r a), |h z| ≤ 1 / 2 := fun z hz => ((h4 X hX f hf z (hbox z hz)).trans h3).trans (by norm_num)
  have h64 : η' ≤ D.c / 64 := min_le_right _ _
  obtain ⟨p1, p2, p3⟩ := Cut.log_concave_near (ch.of_le (hle 2)) hr hl (show 0 < D.c / 4 * a⁻¹ ^ 2 by positivity) hsm hgrad hη0.le (by
    calc 8 * η' * D.r a ≤ 8 * (D.c / 64) * 1 := by gcongr
      _ < D.c / 4 * 1 := by linarith
      _ ≤ _ := by gcongr) hhess
  rw [e1]
  refine ⟨p1.trans ?_, fun z hz y => (p2 z hz y).trans (le_of_eq (by ring)), p3⟩
  have : 2 * η' ≤ η := by have : η' ≤ η / 2 := min_le_left _ _; linarith
  gcongr
end SGF.MeshText

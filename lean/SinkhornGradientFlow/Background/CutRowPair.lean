module
public import SinkhornGradientFlow.Background.CutRowAux
public import SinkhornGradientFlow.Background.CutPairStrict
public import SinkhornGradientFlow.Background.CutDensity
import SinkhornGradientFlow.Background.CutSitesC
import SinkhornGradientFlow.Background.CutOmit
import SinkhornGradientFlow.Background.AnalyticDensity
import SinkhornGradientFlow.Strip.Nonzero

/-! # The two factors `σ` and `β` of the array

Manuscript, l. 6490-6504 and 6664-6667. `σ` is a finite sum over the retained sites; `β` has a positive analytic density, below a Gaussian, so it
has a Gaussian moment. The facts about the factor `c_X` are hypotheses here, and the text `cutoff_factor` (N140) gives them for small `a`: `c_X` is
analytic and at least a positive constant (its second clause), and `|c_X - u| ≤ 1` (its last clause with `j = 0`, `η = 1`), so `c_X` is bounded. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

/-! ### sums over sites -/

theorem g_mul_exp (x y : E d) : g x * Real.exp ⟪x, y⟫ = Real.exp (‖y‖ ^ 2 / 2) * g (y - x) := by
  rw [g, g, norm_sub_sq_real, real_inner_comm, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- a sum `∑ m_j u(z_j) g(y - z_j)` is analytic -/
theorem analyticOnNhd_sites {ι : Type} [Countable ι] {m : ι → ℝ} {z : ι → E d} {u : E d → ℝ} {U : ℝ} (hm : ∀ j, 0 ≤ m j)
    (hs : Summable fun j => m j * (1 + ‖z j‖)⁻¹ ^ (d + 1)) (hU : ∀ x, |u x| ≤ U) : AnalyticOnNhd ℝ (fun y => ∑' j, m j * (u (z j) * g (y - z j))) univ := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hc := gaussConst_pos (V := E d)
  have hw (j) : |m j * (u (z j) * g (z j))| ≤ m j * (U * g (z j)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hm j), abs_of_pos (g_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hU _) (g_pos _).le) (hm j)
  have h1 (t : E d) : Summable fun j => Real.exp (⟪t, z j⟫ + ((1 : ℝ≥0) : ℝ) * ‖z j‖) * ‖m j * (u (z j) * g (z j))‖ := by
    obtain ⟨C, hC, h⟩ := Cut.exp_mul_gauss_le (d := d) (‖t‖ + 1) (d + 1)
    have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0)
    refine .of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (hs.mul_left (U * (gaussConst (E d) * C)))
    have h2 : ⟪t, z j⟫ + ((1 : ℝ≥0) : ℝ) * ‖z j‖ ≤ (‖t‖ + 1) * ‖z j‖ := by
      have := real_inner_le_norm t (z j); rw [NNReal.coe_one]; linarith
    calc _ ≤ Real.exp ((‖t‖ + 1) * ‖z j‖) * (m j * (U * g (z j))) := mul_le_mul (Real.exp_le_exp.2 h2) (hw j) (abs_nonneg _) (Real.exp_pos _).le
      _ = m j * U * gaussConst (E d) * (Real.exp ((‖t‖ + 1) * ‖z j‖) * gauss (z j)) := by rw [Cut.g_eq_gaussConst]; ring
      _ ≤ m j * U * gaussConst (E d) * (C * (1 + ‖z j‖)⁻¹ ^ (d + 1)) := mul_le_mul_of_nonneg_left (h (z j)) (mul_nonneg (mul_nonneg (hm j) hU0) hc.le)
      _ = _ := by ring
  have h2 : AnalyticOnNhd ℝ (fun t => ∑' j, Real.exp ⟪t, z j⟫ * (m j * (u (z j) * g (z j)))) univ := fun t _ => by
    have h3 : Integrable (fun j => Real.exp (⟪t, z j⟫ + ((1 : ℝ≥0) : ℝ) * ‖z j‖) * ‖m j * (u (z j) * g (z j))‖) Measure.count := by
      rw [integrable_count_iff]; exact (h1 t).norm
    have h4 := (hasFPowerSeriesOnBall_exponentialIntegral (measurable_from_top (f := z)).aestronglyMeasurable
      (measurable_from_top (f := fun j => m j * (u (z j) * g (z j)))).aestronglyMeasurable one_pos h3).analyticAt
    refine h4.congr (Eventually.of_forall fun s => ?_)
    have h5 : Summable fun j => ‖Real.exp ⟪s, z j⟫ * (m j * (u (z j) * g (z j)))‖ := by
      refine .of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (h1 s)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      gcongr
      rw [NNReal.coe_one, one_mul]; exact le_add_of_nonneg_right (norm_nonneg _)
    simpa using integral_countable (μ := Measure.count) (f := fun j => Real.exp ⟪s, z j⟫ * (m j * (u (z j) * g (z j)))) (integrable_count_iff.2 h5)
  have e : (fun y => ∑' j, m j * (u (z j) * g (y - z j))) = fun y => Real.exp (-(‖y‖ ^ 2 / 2)) * ∑' j, Real.exp ⟪y, z j⟫ * (m j * (u (z j) * g (z j))) := by
    funext y
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have h3 := g_mul_exp (z j) y
    have h4 : Real.exp (-(‖y‖ ^ 2 / 2)) * Real.exp (‖y‖ ^ 2 / 2) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [real_inner_comm] at h3
    linear_combination (-(Real.exp (-(‖y‖ ^ 2 / 2)) * m j * u (z j))) * h3 - (m j * u (z j) * g (y - z j)) * h4
  rw [e]
  have h3 : AnalyticOnNhd ℝ (fun y : E d => Real.exp (-(‖y‖ ^ 2 / 2))) univ := analyticOnNhd_gauss
  exact h3.mul h2

/-! ### the maps `A` and `D` -/

/-- `diag (a_i)` with nonzero entries as an isomorphism -/
def dgE (a : Fin d → ℝ) (h : ∀ i, a i ≠ 0) : E d ≃L[ℝ] E d := .ofContinuousLinearMap (dgL a) (dgL fun i => (a i)⁻¹)
  (by ext x i; simp [dg_apply, h i]) (by ext x i; simp [dg_apply, h i])

theorem dgE_apply (a : Fin d → ℝ) (h : ∀ i, a i ≠ 0) (x : E d) : dgE a h x = dg a x := rfl
theorem dgE_symm_apply (a : Fin d → ℝ) (h : ∀ i, a i ≠ 0) (x : E d) : (dgE a h).symm x = dg (fun i => (a i)⁻¹) x := rfl

namespace Data
/-- the weights of `σ` -/
def weight (D : Data d N) (a : ℝ) (X : Fin N × D.𝓛 → E d) (j : D.ret a) : ℝ := D.mass a j * (g (D.pos a X j) * D.u (D.pos a X j))

namespace OK
variable (hD : D.OK)
include hD

theorem sqrt_pos (ε : Coeff) (i : Fin d) : 0 < √(ε.1 * D.α i) := Real.sqrt_pos.2 (mul_pos ε.2 (hD.α_mem i).1)

/-- `D = (ε A)^{1/2}` as an isomorphism -/
def DzE (ε : Coeff) : E d ≃L[ℝ] E d := dgE (fun i => √(ε.1 * D.α i)) fun i => (hD.sqrt_pos ε i).ne'

theorem DzE_apply (ε : Coeff) (z : E d) : hD.DzE ε z = D.Dz ε z := rfl
theorem DzE_symm_apply (ε : Coeff) (z : E d) : (hD.DzE ε).symm z = dg (fun i => (√(ε.1 * D.α i))⁻¹) z := rfl

theorem inner_Dz (ε : Coeff) (z w : E d) : ⟪D.Dz ε z, D.Dz ε w⟫ / ε.1 = ⟪D.Az z, w⟫ := by
  have hε := ε.2
  simp only [PiLp.inner_apply, Dz, Az, dg_apply, RCLike.inner_apply, conj_trivial, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Real.mul_self_sqrt (mul_pos ε.2 (hD.α_mem i).1).le
  rw [div_eq_iff hε.ne']
  linear_combination (w i * z i) * h

/-- a bound `α' < 1` of `A` -/
theorem exists_Az_bound : ∃ α' : ℝ, 0 ≤ α' ∧ α' < 1 ∧ ∀ x, ‖D.Az x‖ ≤ α' * ‖x‖ := by
  rcases isEmpty_or_nonempty (Fin d) with h | h
  · exact ⟨0, le_rfl, one_pos, fun x => norm_dg_le le_rfl (fun i => isEmptyElim i) x⟩
  · obtain ⟨i₀, h0⟩ := exists_eq_ciSup_of_finite (f := D.α)
    have h1 : 0 ≤ ⨆ i, D.α i := h0 ▸ (hD.α_mem i₀).1.le
    exact ⟨_, h1, h0 ▸ (hD.α_mem i₀).2, fun x => norm_dg_le h1 (fun i => by
      rw [abs_of_pos (hD.α_mem i).1]; exact le_ciSup (Set.finite_range _).bddAbove i) x⟩

/-! ### the sums `ρ_X` and `ρ_R` -/

/-- for small `a` there is a retained site -/
theorem ret_nonempty : ∀ᶠ a in 𝓝[>] (0 : ℝ), (D.ret a).Nonempty := by
  obtain ⟨W, hW, h⟩ := hD.exists_scale
  have hN : Nonempty (Fin N) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simpa using hD.cubature.sum_one
  obtain ⟨k⟩ := hN
  have h1 : Tendsto D.R (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.const_mul_atTop hD.B₀_pos
  filter_upwards [h, h1.eventually_ge_atTop W] with a ⟨ha, ha1, _, _, hw, _⟩ h2
  refine ⟨(k, 0), fun i => (PiLp.norm_apply_le (D.pos0 a (k, 0)) i).trans ?_⟩
  rw [pos0, norm_smul, Real.norm_of_nonneg ha.le, ZeroMemClass.coe_zero, add_zero]
  calc _ ≤ 1 * W := mul_le_mul ha1 (hw k) (norm_nonneg _) zero_le_one
    _ ≤ _ := by rwa [one_mul]

theorem exists_u_bound : ∃ c U : ℝ, 0 < c ∧ (∀ x, c ≤ D.u x) ∧ ∀ x, |D.u x| ≤ U := by
  obtain ⟨-, -, ⟨U, hU⟩, -⟩ := Strip.exists_entire_of_isFactor hD.factor
  obtain ⟨⟨c, hc, h⟩, -⟩ := hD.factor
  exact ⟨c, U, hc, h, hU⟩

/-- `ρ_X` and `ρ_R` are analytic and positive; `ρ_X` is bounded, and `ρ_R` is above a Gaussian, for each `a` uniformly in the motions -/
theorem sums_facts : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ ∃ m R : ℝ, 0 < m ∧ 0 ≤ R ∧ ∀ X, D.IsMotion a X →
    AnalyticOnNhd ℝ (D.ρ a X) univ ∧ AnalyticOnNhd ℝ (D.ρR a X) univ ∧ (∀ y, m * Real.exp (-((‖y‖ + R) ^ 2 / 2)) ≤ D.ρR a X y) ∧
      (∀ y, D.ρR a X y ≤ D.ρ a X y) ∧ ∀ y, |D.ρ a X y| ≤ C := by
  obtain ⟨_, _⟩ := hD.isZLattice
  obtain ⟨W, hW, hsc⟩ := hD.exists_scale
  obtain ⟨cu, U, hcu, hu, hU⟩ := hD.exists_u_bound
  obtain ⟨C, hC, hb⟩ := Cut.heatSum_bound (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W 0
  obtain ⟨B, -, hB⟩ := Cut.sum_weight_le (𝓛 := D.𝓛) (fun k => (hD.cubature.pos k).le) hD.cubature.sum_one W
  refine ⟨C * U, ?_⟩
  filter_upwards [hsc, hD.ret_nonempty] with a ⟨ha, ha1, _, _, hw, hXa⟩ ⟨j₀, hj₀⟩
  have hm (j) : 0 ≤ D.mass a j := hD.mass_nonneg ha.le j
  have hπ : (0 : ℝ) < (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  have hs X (hX : D.IsMotion a X) (y : E d) : Summable fun j => D.mass a j * (1 + ‖y - D.pos a X j‖)⁻¹ ^ (d + 1) :=
    ((hB (D.wt (D.t a)) a X hw ha (hXa X hX) y).2 ha1).1
  have h0 X (hX : D.IsMotion a X) : Summable fun j => D.mass a j * (1 + ‖D.pos a X j‖)⁻¹ ^ (d + 1) := by
    simpa only [zero_sub, norm_neg] using hs X hX 0
  have hpos X (y : E d) (j) : 0 ≤ D.mass a j * (D.u (D.pos a X j) * g (y - D.pos a X j)) := mul_nonneg (hm j) (mul_nonneg (hcu.le.trans (hu _)) (g_pos _).le)
  have hsm X (hX : D.IsMotion a X) (y : E d) := Cut.summable_sites hm (hs X hX y) hU
  refine ⟨ha, D.mass a j₀ * (cu * (2 * Real.pi) ^ (-(d : ℝ) / 2)), √d * |D.R a| + 1, mul_pos (hD.mass_pos ha _) (mul_pos hcu hπ), by positivity,
    fun X hX => ⟨analyticOnNhd_sites hm (h0 X hX) hU, analyticOnNhd_sites (fun j => hm j) ((h0 X hX).comp_injective Subtype.val_injective) hU,
      fun y => ?_, fun y => ?_, fun y => ?_⟩⟩
  · have h1 := ((hsm X hX y).comp_injective (Subtype.val_injective (p := fun j => j ∈ D.ret a))).le_tsum ⟨j₀, hj₀⟩ fun j _ => hpos X y j
    refine le_trans ?_ h1
    have h2 : ‖y - D.pos a X j₀‖ ≤ ‖y‖ + (√d * |D.R a| + 1) := (norm_sub_le _ _).trans
      (add_le_add_right ((norm_add_le _ _).trans (add_le_add (D.norm_pos0_le hj₀) ((hXa X hX j₀).trans ha1))) _)
    have h3 : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((‖y‖ + (√d * |D.R a| + 1)) ^ 2 / 2)) ≤ g (y - D.pos a X j₀) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hπ.le
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    calc _ = D.mass a j₀ * (cu * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((‖y‖ + (√d * |D.R a| + 1)) ^ 2 / 2)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (hu _) h3 (by positivity) (hcu.le.trans (hu _))) (hm j₀)
  · exact Summable.tsum_subtype_le _ (D.ret a) (hpos X y) (hsm X hX y)
  · have h1 := (hb a ha ha1 D.u U hU (D.wt (D.t a)) X hw (hXa X hX)).2 0 le_rfl y
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1

/-! ### the density of `β` -/

/-- the density is below a Gaussian; for each `a` the constants are uniform in the motions, and linear in a bound `K` of `c_X`; the last clause of
`cutoff_factor` with `j = 0`, `η = 1` gives `K = U + 1`, where `U` is a bound of `u` -/
theorem density_bound (ϑ : E d → ℝ) : ∃ b > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ X, D.IsMotion a X → ∀ (e : E d → ℝ) (K : ℝ),
    (∀ w, |D.cX ϑ a X e w| ≤ K) → ∀ w, |D.βd ϑ a X e w| ≤ C * K * Real.exp (-(b * ‖w‖ ^ 2)) := by
  obtain ⟨α', h0, h1, hA⟩ := hD.exists_Az_bound
  obtain ⟨C, hC⟩ := hD.sums_facts
  refine ⟨(1 - α' ^ 2) / 4, by nlinarith, hC.mono ?_⟩
  rintro a ⟨ha, m, R, hm, hR, h⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans ((h 0 (D.isMotion_zero a)).2.2.2.2 0)
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * (C / m) * Real.exp (R ^ 2 / 2 + α' ^ 2 * R ^ 2 / (1 - α' ^ 2)), by positivity, fun X hX e K hK w => ?_⟩
  refine (Cut.abs_density_le (A := dgL D.α) h0 h1 hA hm hR hK (h X hX).2.2.2.2 (h X hX).2.2.1 w).trans_eq ?_
  ring

/-- the density is analytic and positive when `c_X` is; the second clause of `cutoff_factor` gives both -/
theorem density_analytic (ϑ : E d → ℝ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, AnalyticOnNhd ℝ (D.cX ϑ a X e) univ → (∀ w, 0 < D.cX ϑ a X e w) →
    AnalyticOnNhd ℝ (D.βd ϑ a X e) univ ∧ ∀ w, 0 < D.βd ϑ a X e w := by
  obtain ⟨C, hC⟩ := hD.sums_facts
  filter_upwards [hC] with a ⟨ha, m, R, hm, hR, h⟩ X hX e h1 h2
  obtain ⟨k1, k2, k3, k4, -⟩ := h X hX
  have p1 (y : E d) : 0 < D.ρR a X y := lt_of_lt_of_le (by positivity) (k3 y)
  have p2 (y : E d) : 0 < D.ρ a X y := (p1 y).trans_le (k4 y)
  have hA : AnalyticOnNhd ℝ D.Az univ := (dgL D.α).analyticOnNhd univ
  have hg : AnalyticOnNhd ℝ (g : E d → ℝ) univ := by
    have : (g : E d → ℝ) = fun x => (2 * Real.pi) ^ (-(d : ℝ) / 2) * gauss x := funext g_eq_gauss
    rw [this]; exact analyticOnNhd_const.mul analyticOnNhd_gauss
  exact ⟨(hg.mul h1).mul ((k1.comp hA (mapsTo_univ _ _)).div (k2.comp hA (mapsTo_univ _ _)) fun w _ => (p1 _).ne'),
    fun w => mul_pos (mul_pos (g_pos w) (h2 w)) (div_pos (p2 _) (p1 _))⟩

/-! ### the measures `σ` and `β` -/

theorem weight_pos {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (j : D.ret a) : 0 < D.weight a X j :=
  mul_pos (hD.mass_pos ha _) (mul_pos (g_pos _) (hD.factor_pos _))

theorem sig_eq (ε : Coeff) (a : ℝ) (X : Fin N × D.𝓛 → E d) [Fintype (D.ret a)] :
    D.sig ε a X = ∑ j : D.ret a, ENNReal.ofReal (D.weight a X j) • Measure.dirac (hD.DzE ε (D.pos a X j)) := by
  have hm : Measurable (D.Dz ε) := (hD.DzE ε).continuous.measurable
  rw [sig, Measure.sum_fintype, ← Measure.mapₗ_apply_of_measurable hm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.mapₗ_apply_of_measurable hm, Measure.map_smul (hf := hm.aemeasurable), Measure.map_dirac' hm]
  rfl

/-- the transform of `σ` -/
theorem GD_eq (ε : Coeff) (a : ℝ) (X : Fin N × D.𝓛 → E d) [Fintype (D.ret a)] (z : E d) :
    D.GD a X z = ∑ j : D.ret a, D.weight a X j * Real.exp (⟪hD.DzE ε z, hD.DzE ε (D.pos a X j)⟫ / ε.1) := by
  rw [GD, SR, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hD.DzE_apply, hD.DzE_apply, hD.inner_Dz, weight]; ring

theorem integral_sig {ε : Coeff} {a : ℝ} (ha : 0 < a) (X : Fin N × D.𝓛 → E d) (z : E d) :
    ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.sig ε a X) = D.GD a X z := by
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  rw [hD.sig_eq, Cut.integral_sites (hD.weight_pos ha X), hD.GD_eq ε]; rfl

theorem GD_pos {a : ℝ} (ha : 0 < a) (hne : (D.ret a).Nonempty) (X : Fin N × D.𝓛 → E d) (z : E d) : 0 < D.GD a X z := by
  have := (hD.finite_ret ha).to_subtype
  have := Fintype.ofFinite (D.ret a)
  have := hne.to_subtype
  rw [hD.GD_eq ⟨1, one_pos⟩]
  exact Finset.sum_pos (fun j _ => mul_pos (hD.weight_pos ha X j) (Real.exp_pos _)) Finset.univ_nonempty

/-- `e^{-|Az|²/2} G(Dz) = ρ_R(Az)` -/
theorem GD_eq_ρR {a : ℝ} (X : Fin N × D.𝓛 → E d) (z : E d) : D.GD a X z = Real.exp (‖D.Az z‖ ^ 2 / 2) * D.ρR a X (D.Az z) := by
  rw [GD, ρR, SR, SR, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have h := g_mul_exp (D.pos a X j) (D.Az z)
  rw [real_inner_comm] at h
  linear_combination (D.mass a j * D.u (D.pos a X j)) * h

/-- **the second factor**: `β ≠ 0`, its density, its Gaussian moment, its transform, and `log (F/G)` in the form of the lemmas.
The three hypotheses on `c_X` are the second clause of `cutoff_factor` and its last clause with `j = 0`, `η = 1` -/
theorem bet_facts (ϑ : E d → ℝ) (ε : Coeff) : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ (D.ret a).Nonempty ∧ ∀ X, D.IsMotion a X → ∀ e, AnalyticOnNhd ℝ (D.cX ϑ a X e) univ →
    (∀ w, 0 < D.cX ϑ a X e w) → ∀ K, (∀ w, |D.cX ϑ a X e w| ≤ K) → D.bet ϑ ε a X e ≠ 0 ∧ HasAnalyticDensity (D.bet ϑ ε a X e) ∧
      (∃ b > 0, Integrable (fun y => Real.exp (b * ‖y‖ ^ 2)) (D.bet ϑ ε a X e)) ∧ (∀ z, ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.bet ϑ ε a X e) = D.FD ϑ a X e z) ∧
      (∀ z, 0 < D.FD ϑ a X e z) ∧
      ∀ _ : Fintype (D.ret a), D.fX ϑ a X e = Cut.logFG ε (hD.DzE ε) (fun j : D.ret a => D.pos a X j) (D.weight a X) (D.bet ϑ ε a X e) := by
  obtain ⟨b, hb, hB⟩ := hD.density_bound ϑ
  filter_upwards [hB, hD.density_analytic ϑ, hD.ret_nonempty, self_mem_nhdsWithin] with a ⟨C, hC, h1⟩ h2 hne (ha : 0 < a)
  refine ⟨ha, hne, fun X hX e k1 k2 K k3 => ?_⟩
  obtain ⟨k4, k5⟩ := h2 X hX e k1 k2
  have k6 := h1 X hX e K k3
  have hm := k4.continuous.measurable
  have hT : Measurable (D.Dz ε) := (hD.DzE ε).continuous.measurable
  have hA : HasAnalyticDensity (D.bet ϑ ε a X e) := Cut.hasAnalyticDensity_map (hD.DzE ε) k4 k5
  have hF (z : E d) : ∫ y, Real.exp (⟪D.Dz ε z, y⟫ / ε.1) ∂(D.bet ϑ ε a X e) = D.FD ϑ a X e z := by
    rw [bet, integral_map hT.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), FD]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [ENNReal.toReal_ofReal (k5 w).le, smul_eq_mul, hD.inner_Dz]
  have hF0 (z : E d) : 0 < D.FD ϑ a X e z := Cut.laplace_density_pos hb hm k6 k5 _
  refine ⟨fun h0 => ?_, hA, Cut.exists_gaussian_moment_map hb hm k6 (hD.DzE ε : E d →L[ℝ] E d), hF, hF0, fun _ => funext fun z => ?_⟩
  · have h3 := hF 0
    rw [h0, integral_zero_measure] at h3
    exact (hF0 0).ne h3
  · rw [fX, Cut.logFG, hD.GD_eq ε, ← hF]; rfl
end OK
end Data
end SGF.Arr

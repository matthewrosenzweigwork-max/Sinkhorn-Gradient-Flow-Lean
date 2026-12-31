module
public import SinkhornGradientFlow.Background.CutDefs
public import SinkhornGradientFlow.Background.CutSum
import SinkhornGradientFlow.Background.CutSmooth
import SinkhornGradientFlow.Background.CutOmit
import SinkhornGradientFlow.Background.CutInverse
import SinkhornGradientFlow.Background.CutDensity
import SinkhornGradientFlow.Background.CutLimit
import SinkhornGradientFlow.Background.CutMotion

/-! # The two factors of the array at a fixed scale

Shared by Sections 5.4 and 8.2 (manuscript, l. 6420-6560 and 10117-10156, 10205-10222): the second density, the two Laplace transforms
`F`, `G`, their analyticity, one Gaussian above the second density for all motions, and the continuity of `∇ log (F/G)` in the motions.
`F` is the finite set of the retained sites, `l` the amplitude, `Q` the polynomial `P_t (A⁻¹ · / a)`, `e` the function `H⁻¹[Ψ_X Q]`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
open SGF.Arr
variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)}

/-- the second density of both texts, for an arbitrary linear `A` -/
@[expose] def dens (φ u : E d → ℝ) (om : Fin N → ℝ) (w : Fin N → E d) (a l : ℝ) (A : E d →L[ℝ] E d) (F : Finset (Fin N × 𝓛)) (X : Fin N × 𝓛 → E d) (e : E d → ℝ) (x : E d) : ℝ :=
  g x * (u x * smooth φ om w a X x + l * e x) *
    (heatSum u om w a X (A x) / ∑ j ∈ F, mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (A x - (pos 𝓛 w a j + X j))))
/-- `F(Dz)` -/
@[expose] def facF (φ u : E d → ℝ) (om : Fin N → ℝ) (w : Fin N → E d) (a l : ℝ) (A : E d →L[ℝ] E d) (F : Finset (Fin N × 𝓛)) (X : Fin N × 𝓛 → E d) (e : E d → ℝ) (y : E d) : ℝ :=
  ∫ x, dens φ u om w a l A F X e x * Real.exp ⟪A y, x⟫
/-- `G(Dz)` -/
@[expose] def facG (u : E d → ℝ) (om : Fin N → ℝ) (w : Fin N → E d) (a : ℝ) (A : E d →L[ℝ] E d) (F : Finset (Fin N × 𝓛)) (X : Fin N × 𝓛 → E d) (y : E d) : ℝ :=
  ∑ j ∈ F, mass 𝓛 om a j * (g (pos 𝓛 w a j + X j) * u (pos 𝓛 w a j + X j) * Real.exp ⟪A y, pos 𝓛 w a j + X j⟫)

theorem g_pos (x : E d) : 0 < g x := by unfold g; positivity

theorem analyticOnNhd_g : AnalyticOnNhd ℝ (g : E d → ℝ) univ := by
  have h : (g : E d → ℝ) = fun x => (2 * Real.pi) ^ (-(d : ℝ) / 2) * gauss x := funext g_eq_gauss
  rw [h]
  exact analyticOnNhd_const.mul (contDiff_gauss (n := ω)).analyticOnNhd

/-- a Gaussian superposition over spread points is analytic -/
theorem Spread.analyticOnNhd {ι : Type} [Countable ι] {m : ι → ℝ} {z : ι → E d} {B : ℝ} (hS : Spread m z B) {u : E d → ℝ} {U : ℝ} (hu : ∀ z, |u z| ≤ U) :
    AnalyticOnNhd ℝ (fun y => ∑' j, m j * (u (z j) * g (y - z j))) univ := by
  let _ : MeasurableSpace ι := ⊤
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  set c := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := by positivity
  have hT : HasTail (Measure.count : Measure ι) z (fun j => m j * (u (z j) * c)) := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, Measurable.of_discrete.aestronglyMeasurable, fun r => ?_⟩
    rw [integrable_count_iff]
    refine .of_norm_bounded ((hS.weight 0).1.mul_left (Real.exp ((|r| + (d + 1 : ℕ)) ^ 2 / 2) * (U * c))) fun j => ?_
    have h0 := hS.mass_nonneg j
    have hg := gauss_pos (z j)
    simp only [norm_mul, norm_norm, Real.norm_of_nonneg h0, Real.norm_of_nonneg hc, Real.norm_of_nonneg hg.le, Real.norm_of_nonneg (Real.exp_pos _).le, zero_sub, norm_neg]
    have h1 : Real.exp (r * ‖z j‖) * gauss (z j) ≤ Real.exp ((|r| + (d + 1 : ℕ)) ^ 2 / 2) * (1 + ‖z j‖)⁻¹ ^ (d + 1) := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h2 : (1 + ‖z j‖) ^ (d + 1) ≤ Real.exp ((d + 1 : ℕ) * ‖z j‖) := by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖z j‖]) _
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [gauss, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h3 : r * ‖z j‖ ≤ |r| * ‖z j‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      nlinarith [sq_nonneg (‖z j‖ - (|r| + (d + 1 : ℕ)))]
    calc _ = Real.exp (r * ‖z j‖) * gauss (z j) * (m j * (‖u (z j)‖ * c)) := by ring
      _ ≤ Real.exp ((|r| + (d + 1 : ℕ)) ^ 2 / 2) * (1 + ‖z j‖)⁻¹ ^ (d + 1) * (m j * (U * c)) := by
        refine mul_le_mul h1 ?_ (by positivity) (by positivity)
        have := hu (z j)
        rw [Real.norm_eq_abs]; gcongr
      _ = _ := by ring
  have h := analyticOnNhd_gconv hT
  have e : gconv (Measure.count : Measure ι) z (fun j => m j * (u (z j) * c)) = fun y => ∑' j, m j * (u (z j) * g (y - z j)) := by
    funext y
    have hi : Integrable (fun j => gauss (y - z j) * (m j * (u (z j) * c))) (Measure.count : Measure ι) := by
      have h1 := hT.integrable y 0
      simp only [zero_mul, Real.exp_zero, one_mul] at h1
      refine h1.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun j => ?_)
      rw [norm_mul, Real.norm_of_nonneg (gauss_pos _).le]
    rw [gconv, integral_countable hi]
    refine tsum_congr fun j => ?_
    rw [g_eq_gauss]; simp [Measure.real]; ring
  rwa [e] at h

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ} (hom : ∀ k, 0 ≤ om k) (h1 : ∑ k, om k = 1) {w : Fin N → E d} {φ ψ u Q : E d → ℝ} {s s' q q' K m α a : ℝ}
  (hφ : IsSymbol φ s s') (hs' : 0 < s') (hu : HasBand K m u) (hu0 : ∀ x, 0 < u x) {A : E d →L[ℝ] E d} (hα0 : 0 ≤ α) (hα : α < 1) (hA : ∀ x, ‖A x‖ ≤ α * ‖x‖)
  (ha : 0 < a) (ha1 : a ≤ 1) {F : Finset (Fin N × 𝓛)} (hF : ∃ j ∈ F, 0 < om j.1)

include hom hu0 hF ha hu in
/-- the lower bound of `ρ_R` at a fixed scale -/
theorem exists_lower_fixed : ∃ c R : ℝ, 0 < c ∧ 0 ≤ R ∧ ∀ X : Fin N × 𝓛 → E d, (∀ j, ‖X j‖ ≤ a) → ∀ y,
    c * Real.exp (-((‖y‖ + R) ^ 2 / 2)) ≤ ∑ j ∈ F, mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (y - (pos 𝓛 w a j + X j))) := by
  obtain ⟨j₀, hj, hj0⟩ := hF
  set R := ‖pos 𝓛 w a j₀‖ + a
  have hR : 0 ≤ R := by positivity
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : E d) R).exists_isMinOn ⟨0, by simpa using hR⟩ (hu.contDiff (n := 0)).continuous.continuousOn
  have hm0 : 0 < mass 𝓛 om a j₀ := mul_pos (mul_pos (pow_pos ha d) (ZLattice.covolume_pos 𝓛 volume)) hj0
  refine ⟨mass 𝓛 om a j₀ * (u x₀ * (2 * Real.pi) ^ (-(d : ℝ) / 2)), R, by have := hu0 x₀; positivity, hR, fun X hX y => ?_⟩
  have h2 : ‖pos 𝓛 w a j₀ + X j₀‖ ≤ R := (norm_add_le _ _).trans (add_le_add le_rfl (hX _))
  have h3 : u x₀ ≤ u (pos 𝓛 w a j₀ + X j₀) := hx₀ (by simpa using h2)
  have h4 : (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((‖y‖ + R) ^ 2 / 2)) ≤ g (y - (pos 𝓛 w a j₀ + X j₀)) := by
    unfold g
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le y (pos 𝓛 w a j₀ + X j₀)).trans (add_le_add le_rfl h2)) 2
    linarith
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (y - (pos 𝓛 w a j + X j))))
    (fun j _ => mul_nonneg (mass_nonneg hom ha.le j) (mul_nonneg (hu0 _).le (g_pos _).le)) hj)
  calc _ = mass 𝓛 om a j₀ * (u x₀ * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-((‖y‖ + R) ^ 2 / 2)))) := by ring
    _ ≤ _ := by
      have := hu0 x₀
      have := (g_pos (y - (pos 𝓛 w a j₀ + X j₀))).le
      have := (hu0 (pos 𝓛 w a j₀ + X j₀)).le
      gcongr

include hom h1 hφ hs' hu hu0 hα0 hα hA ha ha1 hF
/-- at a fixed scale: smoothness of all functions, positivity of `G`, and one Gaussian above the second density for all motions with `e` in one band -/
theorem factors_fixed (l K' m' : ℝ) : ∃ C b : ℝ, 0 < b ∧ ∀ X : Fin N × 𝓛 → E d, (∀ j, ‖X j‖ ≤ a) → (∀ j ∉ F, X j = 0) → ∀ e, HasBand K' m' e →
    AnalyticOnNhd ℝ (smooth φ om w a X) univ ∧ AnalyticOnNhd ℝ (heatSum u om w a X) univ ∧ AnalyticOnNhd ℝ (dens φ u om w a l A F X e) univ ∧
      (∀ x, |dens φ u om w a l A F X e x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2))) ∧
      AnalyticOnNhd ℝ (facF φ u om w a l A F X e) univ ∧ AnalyticOnNhd ℝ (facG u om w a A F X) univ ∧ (∀ y, 0 < facG u om w a A F X y) ∧
      ((∀ x, 0 < u x * smooth φ om w a X x + l * e x) → (∀ x, 0 < dens φ u om w a l A F X e x) ∧ ∀ y, 0 < facF φ u om w a l A F X e y) := by
  set W := ∑ k, ‖w k‖
  have hw : ∀ k, ‖w k‖ ≤ W := fun k => Finset.single_le_sum (f := fun k => ‖w k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  obtain ⟨C₁, hC₁, hT⟩ := hasBand_smooth (𝓛 := 𝓛) hom h1 W hφ hs'
  obtain ⟨C₂, hC₂, hH⟩ := heatSum_bound (𝓛 := 𝓛) hom h1 W 0
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 W
  obtain ⟨c, R, hc, hR, hlow⟩ := exists_lower_fixed (w := w) hom hu hu0 ha hF
  have hM : 0 ≤ ∑ j ∈ F, mass 𝓛 om a j := Finset.sum_nonneg fun j _ => mass_nonneg hom ha.le j
  set M := C₁ * (1 + a⁻¹ ^ d * ∑ j ∈ F, mass 𝓛 om a j) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hum := (hu.mono (le_max_left K 0) (le_max_left m 0)).abs_le (le_max_right _ _) (le_max_right _ _)
  have hα2 : 0 < 1 - α ^ 2 := by nlinarith
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * (max m 0 * M + |l| * max m' 0) * (C₂ * max m 0 / c) * Real.exp (R ^ 2 / 2 + α ^ 2 * R ^ 2 / (1 - α ^ 2)),
    (1 - α ^ 2) / 4, by positivity, fun X hX hXF e he => ?_⟩
  have hTX := hT a ha ha1 w X F hw hXF
  have hHX := hH a ha ha1 u (max m 0) hum w X hw hX
  have hea := (he.mono (le_max_left K' 0) (le_max_left m' 0)).abs_le (le_max_right _ _) (le_max_right _ _)
  have : Countable 𝓛 := inferInstance
  have a1 := hTX.analytic
  have a2 : AnalyticOnNhd ℝ (heatSum u om w a X) univ := (hS w a X hw ha ha1 hX).analyticOnNhd hum
  have a3 : AnalyticOnNhd ℝ (fun y => ∑ j ∈ F, mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (y - (pos 𝓛 w a j + X j)))) univ := by
    refine Finset.analyticOnNhd_fun_sum _ fun j _ => analyticOnNhd_const.mul (analyticOnNhd_const.mul ?_)
    exact analyticOnNhd_g.comp (analyticOnNhd_id.sub analyticOnNhd_const) (mapsTo_univ _ _)
  have hAa : AnalyticOnNhd ℝ (fun x => A x) univ := A.analyticOnNhd _
  have hρ : ∀ y, 0 < ∑ j ∈ F, mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (y - (pos 𝓛 w a j + X j))) := fun y => (by positivity : 0 < c * _).trans_le (hlow X hX y)
  have hda : AnalyticOnNhd ℝ (dens φ u om w a l A F X e) univ :=
    (analyticOnNhd_g.mul ((hu.analytic.mul a1).add (analyticOnNhd_const.mul he.analytic))).mul
      ((a2.comp hAa (mapsTo_univ _ _)).div (a3.comp hAa (mapsTo_univ _ _)) fun x _ => (hρ _).ne')
  have hbd : ∀ x, |dens φ u om w a l A F X e x| ≤ _ := fun x => abs_density_le (R := R) (C := max m 0 * M + |l| * max m' 0) (C' := C₂ * max m 0) hα0 hα hA hc hR
    (c := fun x => u x * smooth φ om w a X x + l * e x) (fun x => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h3 := hTX.abs_le (by positivity) hM0 x
      exact add_le_add (mul_le_mul (hum x) h3 (abs_nonneg _) (le_max_right _ _)) (mul_le_mul_of_nonneg_left (hea x) (abs_nonneg _)))
    (κ := heatSum u om w a X) (fun x => by simpa using hHX.2 0 le_rfl x) (hlow X hX) x
  have hb0 : 0 < (1 - α ^ 2) / 4 := by positivity
  have hdm : Measurable (dens φ u om w a l A F X e) := (continuousOn_univ.1 hda.continuousOn).measurable
  refine ⟨a1, a2, hda, hbd, analyticOnNhd_laplace_density hb0 hdm hbd A, ?_, fun y => ?_, fun h => ?_⟩
  · refine Finset.analyticOnNhd_fun_sum _ fun j _ => analyticOnNhd_const.mul (analyticOnNhd_const.mul ?_)
    have h5 : AnalyticOnNhd ℝ (fun y => ⟪A y, pos 𝓛 w a j + X j⟫) univ := by
      have := ((innerSL ℝ (pos 𝓛 w a j + X j)).comp A).analyticOnNhd univ
      exact this.congr isOpen_univ fun y _ => real_inner_comm (A y) (pos 𝓛 w a j + X j)
    exact fun y hy => (h5 y hy).rexp
  · have hj := hF
    obtain ⟨j₀, hj, hj0⟩ := hj
    have hm0 : 0 < mass 𝓛 om a j₀ := mul_pos (mul_pos (pow_pos ha d) (ZLattice.covolume_pos 𝓛 volume)) hj0
    refine Finset.sum_pos' (fun j _ => mul_nonneg (mass_nonneg hom ha.le j) ?_) ⟨j₀, hj, mul_pos hm0 ?_⟩
    · exact (mul_pos (mul_pos (g_pos _) (hu0 _)) (Real.exp_pos _)).le
    · exact mul_pos (mul_pos (g_pos _) (hu0 _)) (Real.exp_pos _)
  · have hκ : ∀ y, 0 < heatSum u om w a X y := fun y => by
      have hs : Summable fun j => mass 𝓛 om a j * (u (pos 𝓛 w a j + X j) * g (y - (pos 𝓛 w a j + X j))) := by
        have h6 := ((hS w a X hw ha ha1 hX).weight y).1
        obtain ⟨C', hC', h7⟩ := exists_g_decay (d := d) 0 (d + 1)
        refine .of_norm_bounded (h6.mul_left (max m 0 * C')) fun j => ?_
        have h8 := h7 0 le_rfl (y - (pos 𝓛 w a j + X j)) 0 le_rfl (norm_nonneg _)
        rw [norm_iteratedFDeriv_zero] at h8
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (mass_nonneg hom ha.le j)]
        calc _ ≤ mass 𝓛 om a j * (max m 0 * (C' * Real.exp (-(1 / 4 * 0 ^ 2)) * (1 + ‖y - (pos 𝓛 w a j + X j)‖)⁻¹ ^ (d + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hum _) h8 (norm_nonneg _) (le_max_right _ _)) (mass_nonneg hom ha.le j)
          _ = _ := by simp; ring
      exact (hρ y).trans_le (hs.sum_le_tsum F fun j _ => mul_nonneg (mass_nonneg hom ha.le j) (mul_nonneg (hu0 _).le (g_pos _).le))
    have hp : ∀ x, 0 < dens φ u om w a l A F X e x := fun x => mul_pos (mul_pos (g_pos _) (h x)) (div_pos (hκ _) (hρ _))
    exact ⟨hp, fun y => laplace_density_pos hb0 hdm hbd hp _⟩

/-- **the continuity of `∇ log (F/G)` in the motions and the point**. `hΨ` is one band for the brackets, from `hasBand_cutoff` and `hasBand_trigPoly` -/
theorem tendsto_gradient_logFG (l : ℝ) (hψ : IsSymbol ψ q q') {X : ℕ → Fin N × 𝓛 → E d} {Y : Fin N × 𝓛 → E d} (hX : ∀ n, (∀ j, ‖X n j‖ ≤ a) ∧ ∀ j ∉ F, X n j = 0)
    (hY : (∀ j, ‖Y j‖ ≤ a) ∧ ∀ j ∉ F, Y j = 0) (hXY : ∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) {K' m' : ℝ}
    (hΨ : ∀ Z : Fin N × 𝓛 → E d, (∀ j, ‖Z j‖ ≤ a) → (∀ j ∉ F, Z j = 0) → HasBand K' m' fun y => (∫ x, ker ψ a (y - x) * heatSum u om w a Z x) * Q y)
    {e : ℕ → E d → ℝ} {e' : E d → ℝ} (he : ∀ n, (∃ K m, HasBand K m (e n)) ∧ ∀ y, heat 1 (e n) y = (∫ x, ker ψ a (y - x) * heatSum u om w a (X n) x) * Q y)
    (he' : (∃ K m, HasBand K m e') ∧ ∀ y, heat 1 e' y = (∫ x, ker ψ a (y - x) * heatSum u om w a Y x) * Q y)
    (hpos : ∀ x, 0 < u x * smooth φ om w a Y x + l * e' x) {y : ℕ → E d} {y' : E d} (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => gradient (fun y => Real.log (facF φ u om w a l A F (X n) (e n) y / facG u om w a A F (X n) y)) (y n)) atTop
      (𝓝 (gradient (fun y => Real.log (facF φ u om w a l A F Y e' y / facG u om w a A F Y y)) y')) := by
  set W := ∑ k, ‖w k‖
  have hw : ∀ k, ‖w k‖ ≤ W := fun k => Finset.single_le_sum (f := fun k => ‖w k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  obtain ⟨C₂, hC₂, hH⟩ := heatSum_bound (𝓛 := 𝓛) hom h1 W 0
  have hum := (hu.mono (le_max_left K 0) (le_max_left m 0)).abs_le (le_max_right _ _) (le_max_right _ _)
  have huc : Continuous u := (hu.contDiff (n := 0)).continuous
  -- one band for all inverses
  have hband : ∀ (Z : Fin N × 𝓛 → E d), (∀ j, ‖Z j‖ ≤ a) → (∀ j ∉ F, Z j = 0) → ∀ f, (∃ K m, HasBand K m f) →
      (∀ y, heat 1 f y = (∫ x, ker ψ a (y - x) * heatSum u om w a Z x) * Q y) → HasBand (max K' 0) (max m' 0 * Real.exp ((max K' 0) ^ 2 / 2)) f := fun Z hZ hZF f hf hfe => by
    obtain ⟨f', h2, h3, h4⟩ := ((hΨ Z hZ hZF).mono (le_max_left K' 0) (le_max_left m' 0)).exists_inverse (le_max_right _ _)
    rw [h4 f hf hfe]; exact h2
  have hen := fun n => hband (X n) (hX n).1 (hX n).2 (e n) (he n).1 (he n).2
  have heY := hband Y hY.1 hY.2 e' he'.1 he'.2
  have hel : ∀ x, Tendsto (fun n => e n x) atTop (𝓝 (e' x)) := tendsto_of_heat hen heY fun y => by
    simp_rw [(he _).2, he'.2]
    refine Tendsto.mul_const _ (tendsto_cutoff hψ ha (B := C₂ * max m 0) (fun n => (hH a ha ha1 u _ hum w (X n) hw (hX n).1).1.continuous) (fun n x => ?_)
      (fun x => tendsto_heatSum huc (fun n => (hX n).2) hY.2 hXY x) y)
    simpa using (hH a ha ha1 u _ hum w (X n) hw (hX n).1).2 0 le_rfl x
  obtain ⟨C, b, hb, hfix⟩ := factors_fixed (w := w) hom h1 hφ hs' hu hu0 hα0 hα hA ha ha1 hF l (max K' 0) (max m' 0 * Real.exp ((max K' 0) ^ 2 / 2))
  have hfn := fun n => hfix (X n) (hX n).1 (hX n).2 (e n) (hen n)
  have hfY := hfix Y hY.1 hY.2 e' heY
  obtain ⟨c, R, hc, hR, hlow⟩ := exists_lower_fixed (w := w) hom hu hu0 ha hF
  have hz : ∀ j, Tendsto (fun n => pos 𝓛 w a j + X n j) atTop (𝓝 (pos 𝓛 w a j + Y j)) := fun j => (hXY j).const_add _
  have hgc := continuous_g (d := d)
  have key := tendsto_gradient_log_quotient (β := fun n => dens φ u om w a l A F (X n) (e n)) (β' := dens φ u om w a l A F Y e') hb
    (fun n => (continuousOn_univ.1 (hfn n).2.2.1.continuousOn).measurable) (fun n => (hfn n).2.2.2.1) (fun x => ?_) (hfY.2.2.2.2.2.2.2 hpos).1 F
    (c := fun n j => mass 𝓛 om a j * (g (pos 𝓛 w a j + X n j) * u (pos 𝓛 w a j + X n j))) (c' := fun j => mass 𝓛 om a j * (g (pos 𝓛 w a j + Y j) * u (pos 𝓛 w a j + Y j)))
    (fun j _ => ((((hgc.mul huc).tendsto _).comp (hz j))).const_mul _) (fun j _ => mul_nonneg (mass_nonneg hom ha.le j) (mul_pos (g_pos _) (hu0 _)).le) ?_
    (z := fun n j => pos 𝓛 w a j + X n j) (z' := fun j => pos 𝓛 w a j + Y j) (fun j _ => hz j) A hy
  · simpa only [facF, facG, mul_assoc] using key
  · refine Tendsto.mul (tendsto_const_nhds.mul ((tendsto_const_nhds.mul (tendsto_smooth hφ ha (fun n => (hX n).2) hY.2 hXY x)).add ((hel x).const_mul l))) ?_
    refine (tendsto_heatSum huc (fun n => (hX n).2) hY.2 hXY (A x)).div (tendsto_finsetSum _ fun j _ => ?_) ((by positivity : 0 < c * _).trans_le (hlow Y hY.1 (A x))).ne'
    have h5 : Continuous fun z => u z * g (A x - z) := by fun_prop
    exact ((h5.tendsto _).comp (hz j)).const_mul _
  · obtain ⟨j₀, hj, hj0⟩ := hF
    exact ⟨j₀, hj, mul_pos (mul_pos (mul_pos (pow_pos ha d) (ZLattice.covolume_pos 𝓛 volume)) hj0) (mul_pos (g_pos _) (hu0 _))⟩
end SGF.Cut

module
public import SinkhornGradientFlow.Nested.MeshArray
public import SinkhornGradientFlow.Background.CutPairStrict
import SinkhornGradientFlow.Nested.MeshSites
import SinkhornGradientFlow.Nested.MeshTruncate
import SinkhornGradientFlow.Background.CutFactors
import SinkhornGradientFlow.Background.ArrayLaws
import SinkhornGradientFlow.Background.CutGradient
import SinkhornGradientFlow.Background.BackgroundDensity
import SinkhornGradientFlow.Background.MeshMain

/-! # N219: the pair of laws and the density of the target

Manuscript, (eq:physical-target) and l. 10220-10227, at a fixed scale. With `y = √(αε) w` the target has the density
`g(w) c_X(w) (ρ_X/ρ_R)(αw) ∑ σ_i (G/F)(Dz_i) e^{αz_i·w}` up to a constant, and `ρ_R(αw) = e^{-|αw|²/2} ∑ σ_i e^{αz_i·w}`. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

/-- the dilation `D` as an equivalence -/
@[expose] def dil (s : ℝ) (hs : 0 < s) : E d ≃L[ℝ] E d := ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne')
theorem dil_apply {s : ℝ} (hs : 0 < s) (x : E d) : dil s hs x = s • x := rfl
theorem measurableEmbedding_dil {s : ℝ} (hs : 0 < s) : MeasurableEmbedding (dil s hs : E d → E d) := (dil (d := d) s hs).toHomeomorph.measurableEmbedding

section fixed
variable {D : Par d N} (hD : D.OK) {ϑ χ : E d → ℝ} {ε : Coeff} {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {v : E d → ℝ} (hv0 : ∀ x, 0 < v x) {X : Fin N × D.𝓛 → E d} {f : E d → ℝ}

theorem root_pos (hα : 0 < α) : 0 < √(α * ε.1) := Real.sqrt_pos.2 (mul_pos hα ε.2)

theorem inner_dil (hα : 0 < α) (x y : E d) : ⟪dil (√(α * ε.1)) (root_pos hα) x, dil (√(α * ε.1)) (root_pos hα) y⟫ / ε.1 = ⟪α • x, y⟫ := by
  have h := Real.mul_self_sqrt (mul_pos hα ε.2).le
  have hε := ε.2.ne'
  rw [dil_apply, dil_apply, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, ← mul_assoc, h]; field_simp

/-- the masses of the first factor -/
@[expose] def cj (D : Par d N) (e a α : ℝ) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d) (j : D.ret e a) : ℝ := D.mass a j.1 * (g (D.pos a X j.1) * uu e α v (D.pos a X j.1))

include hD ha hv0 in
theorem cj_pos (j : D.ret ε.1 a) : 0 < cj D ε.1 a α v X j := mul_pos (hD.mass_pos ha _) (mul_pos (Cut.g_pos _) (hv0 _))

variable [Fintype (D.ret ε.1 a)]

theorem sig_eq : D.sig ε.1 a α v X = ∑ i : D.ret ε.1 a, ENNReal.ofReal (cj D ε.1 a α v X i) • Measure.dirac (dil (√(α * ε.1)) (root_pos hα) (D.pos a X i.1)) := by
  have hm : Measurable fun z : E d => √(α * ε.1) • z := by fun_prop
  rw [Par.sig, Measure.map_sum hm.aemeasurable, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_smul, Measure.map_dirac' hm]
  · rfl
  · exact hm.aemeasurable

theorem GD_eq (z : E d) : D.GD ε.1 a α v X z = ∑ i : D.ret ε.1 a, cj D ε.1 a α v X i * Real.exp ⟪α • z, D.pos a X i.1⟫ := by
  rw [Par.GD, Par.SR, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by rw [cj]; ring

omit [Fintype (D.ret ε.1 a)] in
theorem L₀_eq_GD (w : E d) : D.L₀ ε.1 a α v X w = D.GD ε.1 a α v X w := by
  rw [Par.GD, Par.L₀, Par.SR, Par.SR]
  refine tsum_congr fun j => ?_
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm w]

variable (hβc : Continuous (D.βd ϑ ε.1 a α v X f)) (hβ0 : ∀ x, 0 < D.βd ϑ ε.1 a α v X f x)

theorem bet_eq : D.bet ϑ ε.1 a α v X f = ((volume : Measure (E d)).withDensity fun w => ENNReal.ofReal (D.βd ϑ ε.1 a α v X f w)).map (dil (√(α * ε.1)) (root_pos hα)) := rfl

include hβc hβ0 in
theorem integral_bet (h : E d → ℝ) : ∫ y, h y ∂D.bet ϑ ε.1 a α v X f = ∫ w, D.βd ϑ ε.1 a α v X f w * h (dil (√(α * ε.1)) (root_pos hα) w) := by
  rw [bet_eq hα, (measurableEmbedding_dil (root_pos hα)).integral_map,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hβc.measurable.aemeasurable (ae_of_all _ fun x => (hβ0 x).le)]
  rfl

include hβc hβ0 in
theorem F_eq (z : E d) : ∫ y, Real.exp (⟪dil (√(α * ε.1)) (root_pos hα) z, y⟫ / ε.1) ∂D.bet ϑ ε.1 a α v X f = D.FD ϑ ε.1 a α v X f z := by
  rw [integral_bet hα hβc hβ0, Par.FD]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only [inner_dil hα])

include hα hβc hβ0 in
/-- the Gaussian moment of the second factor -/
theorem bet_moment {C b : ℝ} (hb : 0 < b) (h : ∀ x, |D.βd ϑ ε.1 a α v X f x| ≤ C * Real.exp (-(b * ‖x‖ ^ 2))) :
    ∃ b' : ℝ, 0 < b' ∧ Integrable (fun y => Real.exp (b' * ‖y‖ ^ 2)) (D.bet ϑ ε.1 a α v X f) := by
  have hs := root_pos (ε := ε) hα
  set s := √(α * ε.1)
  refine ⟨b / 2 / s ^ 2, by positivity, ?_⟩
  rw [bet_eq hα, (measurableEmbedding_dil (root_pos hα)).integrable_map_iff,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hβc.measurable.aemeasurable (ae_of_all _ fun x => (hβ0 x).le)]
  refine ((Cut.integrable_gauss_exp (V := E d) (b := b / 2) (by positivity) 0).const_mul C).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
  · have : Continuous (dil (√(α * ε.1)) (root_pos hα) : E d → E d) := ContinuousLinearEquiv.continuous _
    change Continuous fun x => D.βd ϑ ε.1 a α v X f x * Real.exp (b / 2 / s ^ 2 * ‖dil (√(α * ε.1)) (root_pos hα) x‖ ^ 2)
    fun_prop
  · change ‖D.βd ϑ ε.1 a α v X f x * Real.exp (b / 2 / s ^ 2 * ‖s • x‖ ^ 2)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_eq_abs, zero_mul, add_zero]
    have e1 : Real.exp (-(b / 2 * ‖x‖ ^ 2)) = Real.exp (-(b * ‖x‖ ^ 2)) * Real.exp (b / 2 / s ^ 2 * (s * ‖x‖) ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [e1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le

include hα hβc hβ0 in
theorem bet_ne_zero : D.bet ϑ ε.1 a α v X f ≠ 0 := fun h => by
  have h1 : D.bet ϑ ε.1 a α v X f univ = 0 := by rw [h]; rfl
  rw [bet_eq hα, Measure.map_apply (dil (√(α * ε.1)) (root_pos hα)).continuous.measurable MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_eq_zero_iff (by have := hβc.measurable; fun_prop)] at h1
  obtain ⟨x, hx⟩ := h1.exists
  exact absurd (ENNReal.ofReal_eq_zero.1 hx) (not_le.2 (hβ0 x))

include hβc hβ0 in
/-- the quotient in the coordinate `z` -/
theorem logFG_eq : Cut.logFG ε (dil (√(α * ε.1)) (root_pos hα)) (fun i : D.ret ε.1 a => D.pos a X i.1) (cj D ε.1 a α v X) (D.bet ϑ ε.1 a α v X f) = D.fX ϑ ε.1 a α v X f := by
  funext y
  rw [Cut.logFG, F_eq hα hβc hβ0, Par.fX, GD_eq]
  simp only [inner_dil hα]

include hD ha hv0 hβc hβ0 in
/-- the density of the target, (eq:physical-target) -/
theorem target_density {s p : PTwo (E d)} (h : IsPair ε (D.sig ε.1 a α v X) (D.bet ϑ ε.1 a α v X f) s p) (hLc : Continuous (D.Lsum ϑ ε.1 a α v X f)) : ∃ Z : ℝ, 0 < Z ∧
    p.meas = (volume.withDensity fun w => ENNReal.ofReal (D.βd ϑ ε.1 a α v X f w * (D.Lsum ϑ ε.1 a α v X f w / Z))).map (dil (√(α * ε.1)) (root_pos hα)) := by
  have hc := cj_pos (ε := ε) (α := α) (X := X) hD ha hv0
  have h' : Cut.IsPair ε (D.sig ε.1 a α v X) (D.bet ϑ ε.1 a α v X f) s p := h
  rw [sig_eq hα] at h'
  have hne := h'.nonempty
  obtain ⟨-, h2⟩ := h
  rw [sig_eq hα] at h2
  set T := dil (d := d) (√(α * ε.1)) (root_pos hα) with hT
  have hG : ∀ z : E d, ∑ i : D.ret ε.1 a, cj D ε.1 a α v X i * Real.exp (⟪T z, T (D.pos a X i.1)⟫ / ε.1) = D.GD ε.1 a α v X z := fun z => by
    rw [GD_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [hT, inner_dil hα]
  have hGp : ∀ z, 0 < D.GD ε.1 a α v X z := fun z => by
    rw [GD_eq]; exact Finset.sum_pos (fun i _ => mul_pos (hc i) (Real.exp_pos _)) Finset.univ_nonempty
  refine ⟨∑ i : D.ret ε.1 a, cj D ε.1 a α v X i * D.GD ε.1 a α v X (D.pos a X i.1), Finset.sum_pos (fun i _ => mul_pos (hc i) (hGp _)) Finset.univ_nonempty, ?_⟩
  set Z := ∑ i : D.ret ε.1 a, cj D ε.1 a α v X i * D.GD ε.1 a α v X (D.pos a X i.1)
  have hdens : ∀ w : E d, ∑ i : D.ret ε.1 a, cj D ε.1 a α v X i * (D.GD ε.1 a α v X (D.pos a X i.1) / Z / D.FD ϑ ε.1 a α v X f (D.pos a X i.1) * Real.exp (⟪T (D.pos a X i.1), T w⟫ / ε.1)) =
      D.Lsum ϑ ε.1 a α v X f w / Z := fun w => by
    rw [Par.Lsum, Par.SR, tsum_fintype, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT, inner_dil hα, cj]; ring
  have hFF : ∀ z : E d, ∫ y, Real.exp (⟪T z, y⟫ / ε.1) ∂D.bet ϑ ε.1 a α v X f = D.FD ϑ ε.1 a α v X f z := F_eq hα hβc hβ0
  simp only [Cut.integral_sites hc, hG, hFF] at h2
  have hq : (fun y => ENNReal.ofReal (∑ i : D.ret ε.1 a, cj D ε.1 a α v X i * (D.GD ε.1 a α v X (D.pos a X i.1) / Z / D.FD ϑ ε.1 a α v X f (D.pos a X i.1) *
      Real.exp (⟪T (D.pos a X i.1), y⟫ / ε.1)))) = fun y => ENNReal.ofReal (D.Lsum ϑ ε.1 a α v X f (T.symm y) / Z) := funext fun y => by
    rw [← hdens (T.symm y), T.apply_symm_apply]
  replace h2 := h2.trans (congrArg _ hq)
  rw [bet_eq hα, ← hT, withDensity_map_eq T.continuous.measurable (by have := hLc.measurable; have := T.symm.continuous.measurable; fun_prop),
    ← withDensity_mul _ (by have := hβc.measurable; fun_prop) (by have := hLc.measurable; have := T.symm.continuous.measurable; have := T.continuous.measurable; fun_prop)] at h2
  rw [h2]
  congr 2
  funext w
  rw [Pi.mul_apply, T.symm_apply_apply, ← ENNReal.ofReal_mul (hβ0 w).le]
end fixed
end SGF.MeshText

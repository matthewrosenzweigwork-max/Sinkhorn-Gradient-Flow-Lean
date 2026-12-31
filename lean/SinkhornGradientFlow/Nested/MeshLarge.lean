module
public import SinkhornGradientFlow.Nested.MeshRegions
import SinkhornGradientFlow.Nested.MeshFactors
import SinkhornGradientFlow.Nested.MeshMass
import SinkhornGradientFlow.Nested.MeshLow
import SinkhornGradientFlow.Nested.MeshTruncate
import SinkhornGradientFlow.Background.Residual
import SinkhornGradientFlow.Background.CutGradient

/-! # N218: the second transform on the box, and the choice of `B₀`

Manuscript, l. 10117-10124 (smoothness) and 10194-10202. With `K = c_X (ρ_X/ρ_R)(α ·)` the transform of the second factor is
`(H K)(α z)`, so the error is `H[c_X (ρ_X/ρ_R - 1)(α ·)](α z)`. The Gaussian moment of the second factor is used for the
differentiation under the integral only; the constants come from the lower bound of `ρ_R`. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped Nat ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.MeshText
variable {d N : ℕ}

theorem gaussConst_eq : gaussConst (E d) = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by rw [gaussConst, finrank_euclideanSpace_fin]

theorem g_eq_gaussConst (w : E d) : g w = gaussConst (E d) * gauss w := by rw [gaussConst_eq]; exact Arr.g_eq_gauss w

/-- a Gaussian moment gives all exponential moments -/
theorem hasTail_of_moment {p : E d → ℝ} (hp : Measurable p) {b : ℝ} (hb : 0 < b) (h : Integrable fun w => g w * p w * Real.exp (b * ‖w‖ ^ 2)) :
    HasTail (volume : Measure (E d)) (fun w => w) (fun w => gaussConst (E d) * p w) := by
  refine ⟨aestronglyMeasurable_id, (hp.const_mul _).aestronglyMeasurable, fun r => ?_⟩
  have hgm : Measurable (gauss : E d → ℝ) := (continuous_gauss (V := E d)).measurable
  refine (h.norm.const_mul (Real.exp (r ^ 2 / (4 * b)))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun w => ?_)
  have h1 := gauss_pos w
  have h2 := gaussConst_pos (V := E d)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_mul, norm_mul, g_eq_gaussConst, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mul_pos h2 h1).le, Real.norm_of_nonneg h2.le]
  have h3 : Real.exp (r * ‖w‖) ≤ Real.exp (r ^ 2 / (4 * b)) * Real.exp (b * ‖w‖ ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have e1 : r ^ 2 / (4 * b) + b * ‖w‖ ^ 2 - r * ‖w‖ = b * (‖w‖ - r / (2 * b)) ^ 2 := by field_simp; ring
    have : 0 ≤ b * (‖w‖ - r / (2 * b)) ^ 2 := by positivity
    linarith
  calc _ ≤ Real.exp (r ^ 2 / (4 * b)) * Real.exp (b * ‖w‖ ^ 2) * (gauss w * (gaussConst (E d) * ‖p w‖)) := by gcongr
    _ = _ := by ring

/-- the setting of the second transform at one small scale, with the constants of the array -/
theorem along_second {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) {B₀ : ℝ} (hB₀ : 0 < B₀) :
    Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X → ContDiff ℝ ∞ (D.Tμ ϑ a X) ∧ ContDiff ℝ ∞ (D.ρ e a α v X) ∧ ContDiff ℝ ∞ ((D.withB B₀).ρR e a α v X) ∧
      (∀ y, 0 < (D.withB B₀).ρR e a α v X y) ∧ (∀ y, (D.withB B₀).ρR e a α v X y ≤ D.ρ e a α v X y) ∧
      ∀ f, (D.withB B₀).IsInverse χ e a α v X f → ContDiff ℝ ∞ ((D.withB B₀).cX ϑ e a α v X f) ∧
        HasTail (volume : Measure (E d)) (fun w => w) (fun w => gaussConst (E d) * ((D.withB B₀).cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / (D.withB B₀).ρR e a α v X (α • w)))) := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨Cl, cl, hCl, hcl, hlow⟩ := hD.exists_lower W
  obtain ⟨CT, hCT, hT⟩ := hD.smooth_Tμ hF.symϑ W
  obtain ⟨C₂, hC₂, hsum⟩ := hD.exists_sum_bound W
  obtain ⟨Cg, hmom⟩ := lower_bound hF hlam k
  obtain ⟨cg, Cv, hcg, hmom⟩ := hmom v hv
  obtain ⟨m, U, K₀, hm, hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  refine (((Along.of_scale hK0 hW).and (Par.R_ge (D := D.withB B₀) hB₀ Cl hK0)).and ((hmom B₀ hB₀).and (along_band h3 hlam _))).mono hK0
    fun e a α he ha hα hα1 _ ⟨⟨h4, h5, _⟩, h6, h7⟩ X hX => ?_
  obtain ⟨s1, s2, s3, s4, -, -, -⟩ := hsum B₀ e a α h4 X hX v m U hm h1 h2
  obtain ⟨t1, -⟩ := hT a h4 X fun j => (hX.1 j).trans h4.2.2.1
  have hpos : ∀ y, 0 < (D.withB B₀).ρR e a α v X y := fun y => (by positivity : 0 < cl * m * a ^ d * Real.exp _).trans_le (hlow B₀ e a α h4 h5 X hX v m U hm h1 h2 y)
  refine ⟨t1, s1, s2, hpos, s3, fun f hf => ?_⟩
  obtain ⟨b, hb, hmo⟩ := (h6 X hX).2 f hf
  obtain ⟨⟨K', m', hf'⟩, -⟩ := hf
  have hcX : ContDiff ℝ ∞ ((D.withB B₀).cX ϑ e a α v X f) := (h7.contDiff.mul t1).add (contDiff_const.mul (Arr.HasBand.contDiff hf'))
  refine ⟨hcX, hasTail_of_moment ?_ hb (hmo.congr (ae_of_all _ fun w => ?_))⟩
  · have e1 := hcX.continuous.measurable
    have e2 := s1.continuous.measurable
    have e3 := s2.continuous.measurable
    fun_prop
  · change g w * (D.withB B₀).cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / (D.withB B₀).ρR e a α v X (α • w)) * _ = _
    ring

/-- the second transform is a Gaussian average -/
theorem FD_eq_heat (D : Par d N) (ϑ : E d → ℝ) (e a α : ℝ) (v : E d → ℝ) (X : Fin N × D.𝓛 → E d) (f : E d → ℝ) (z : E d) :
    Real.exp (-‖α • z‖ ^ 2 / 2) * D.FD ϑ e a α v X f z = gconv (volume : Measure (E d)) (fun w => w)
      (fun w => gaussConst (E d) * (D.cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / D.ρR e a α v X (α • w)))) (α • z) := by
  rw [(transforms_eq D ϑ e a α v X f z).2, gconv]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have h : gauss (w - α • z) = gauss (α • z - w) := by rw [gauss, gauss, norm_sub_rev]
  simp only [g_eq_gaussConst, h]; ring

/-- the functions of the construction are smooth, so that the bounds by `iteratedFDeriv` in the other texts are bounds of derivatives -/
theorem factors_smooth {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {v : E d → ℝ} (hv : IsBandLimitedFactor v) :
    Along (D.KK k) lam fun e a α => ∀ X, D.IsMotion e a X → ContDiff ℝ ∞ (D.Tμ ϑ a X) ∧ ContDiff ℝ ∞ (D.ρ e a α v X) ∧ ContDiff ℝ ∞ (D.ρR e a α v X) ∧
      ContDiff ℝ ∞ (D.Ψ χ e a α v X) ∧ ContDiff ℝ ∞ (D.GD e a α v X) ∧
      ∀ f, D.IsInverse χ e a α v X f → ContDiff ℝ ∞ (D.cX ϑ e a α v X f) ∧ ContDiff ℝ ∞ (D.FD ϑ e a α v X f) := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  obtain ⟨C, hC⟩ := (fourier_mass hF hlam).2 v hv
  refine ((along_second hF hlam k hv hD.B₀_pos).and (hC _ hK0)).mono hK0 fun e a α he ha hα hα1 _ ⟨h1, h2⟩ X hX => ?_
  obtain ⟨s1, s2, s3, -, -, s4⟩ := h1 X hX
  have hE : ContDiff ℝ ∞ fun z : E d => Real.exp (‖α • z‖ ^ 2 / 2) := (((contDiff_id.const_smul α).norm_sq ℝ).div_const 2).exp
  have hE' : ∀ z : E d, Real.exp (‖α • z‖ ^ 2 / 2) * Real.exp (-‖α • z‖ ^ 2 / 2) = 1 := fun z => by rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  refine ⟨s1, s2, s3, Arr.HasBand.contDiff (h2 X hX).1, ?_, fun f hf => ⟨(s4 f hf).1, ?_⟩⟩
  · have e1 : D.GD e a α v X = fun z => Real.exp (‖α • z‖ ^ 2 / 2) * D.ρR e a α v X (α • z) := by
      funext z; rw [← (transforms_eq D ϑ e a α v X 0 z).1, ← mul_assoc, hE', one_mul]
    rw [e1]
    exact hE.mul (s3.comp (contDiff_id.const_smul α))
  · have h3 := (contDiff_gconv (s4 f hf).2 (n := ∞)).comp (contDiff_id.const_smul α)
    have e1 : D.FD ϑ e a α v X f = fun z => Real.exp (‖α • z‖ ^ 2 / 2) * gconv (volume : Measure (E d)) (fun w => w)
        (fun w => gaussConst (E d) * (D.cX ϑ e a α v X f w * (D.ρ e a α v X (α • w) / D.ρR e a α v X (α • w)))) (α • z) := by
      funext z; rw [← FD_eq_heat, ← mul_assoc, hE', one_mul]
    rw [e1]
    exact hE.mul h3

/-- the error of the second transform for any `B₀`, with an exponent that does not depend on `B₀`, `v`, `ε` -/
theorem transform_error {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ v : E d → ℝ,
    IsBandLimitedFactor v → ∀ B₀ : ℝ, 0 < B₀ → ∃ C : ℝ, 0 < C ∧ Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X →
      ∀ f, (D.withB B₀).IsInverse χ e a α v X f → ∀ z ∈ (D.withB B₀).box e a, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖α • z‖ ^ 2 / 2) * (D.withB B₀).FD ϑ e a α v X f z - heat 1 ((D.withB B₀).cX ϑ e a α v X f) (α • z)) z‖ ≤
          C * a⁻¹ ^ d * Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) := by
  have hD := hF.ok
  have hK0 := hD.KK_pos k
  obtain ⟨W, hW⟩ := hD.small
  obtain ⟨C₂, hC₂, hsum⟩ := hD.exists_sum_bound W
  obtain ⟨c₁, hc₁, hint⟩ := interior_region hF hlam k
  refine ⟨min c₁ (3 / 64), by positivity, fun v hv B₀ hB₀ => ?_⟩
  obtain ⟨m, U, K₀, hm, hU, hK₀, h1, h2, h3⟩ := band_facts hD.dim hv
  obtain ⟨Ci, hint⟩ := hint v hv B₀ hB₀
  obtain ⟨Ce, hCe, hext⟩ := exterior_weight hD hlam k hv hB₀
  have hFB : Full (D.withB B₀) ϑ χ := ⟨hD.withB hB₀, hF.symϑ, hF.symχ⟩
  obtain ⟨m', Cb, hm', hbdd⟩ := factors_bounded hFB hlam k hv
  have hI : Integrable fun h : E d => (1 + ‖h‖) ^ 2 * gauss h := by
    obtain ⟨C, hC, h⟩ := Cut.exists_pow_mul_gauss_le (d := d) 2
    refine ((Cut.integrable_gauss_exp (V := E d) (b := 1 / 4) (by norm_num) 0).const_mul C).mono' (Continuous.aestronglyMeasurable (by have := continuous_gauss (V := E d); fun_prop))
      (ae_of_all _ fun x => ?_)
    have := gauss_pos x
    rw [Real.norm_of_nonneg (by positivity), zero_mul, add_zero]
    exact h x
  set I := ∫ h : E d, (1 + ‖h‖) ^ 2 * gauss h with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun h => mul_nonneg (by positivity) (gauss_pos _).le
  have hG := gaussConst_pos (V := E d)
  set M := |Cb| * |Ci|
  set M' := |Cb| * (C₂ * U)
  refine ⟨8 * gaussConst (E d) * (M * I + M' * Ce + 1), by positivity, ?_⟩
  refine ((((Along.of_scale hK0 hW).and (along_second hF hlam k hv hB₀)).and (hint.and hext)).and (hbdd.and (along_tau (hD.withB hB₀) hlam hK0 0))).mono hK0
    fun e a α he ha hα hα1 _ ⟨⟨⟨h4, h5⟩, h6, h7⟩, ⟨_, h8⟩, h9⟩ X hX f hf z hz i hi => ?_
  obtain ⟨-, s1, s2, spos, sle, s3⟩ := h5 X hX
  obtain ⟨c1, htail⟩ := s3 f hf
  have hρU := (hsum B₀ e a α h4 X hX v m U hm h1 h2).2.2.2.2.1
  set R := (D.withB B₀).R e a
  set τ := (1 - α ^ 2) * R with hτ
  set c := min c₁ (3 / 64) with hc
  have hcb : ∀ w, |(D.withB B₀).cX ϑ e a α v X f w| ≤ |Cb| := fun w => by
    obtain ⟨q1, q2, -, -⟩ := h8 X hX f hf w
    rw [abs_of_pos (hm'.trans_le q1)]; exact q2.trans (le_abs_self _)
  -- the weight of the error
  set κ : E d → ℝ := fun w => D.ρ e a α v X (α • w) / (D.withB B₀).ρR e a α v X (α • w) with hκ
  set p : E d → ℝ := fun w => gaussConst (E d) * ((D.withB B₀).cX ϑ e a α v X f w * (κ w - 1)) with hp
  have hcm := c1.continuous
  have hκm : Measurable κ := by
    have e2 := s1.continuous.measurable
    have e3 := s2.continuous.measurable
    fun_prop
  have hgm : Measurable (gauss : E d → ℝ) := (continuous_gauss (V := E d)).measurable
  have htail1 : HasTail (volume : Measure (E d)) (fun w => w) (fun w => gaussConst (E d) * (D.withB B₀).cX ϑ e a α v X f w) := by
    refine ⟨aestronglyMeasurable_id, (hcm.measurable.const_mul _).aestronglyMeasurable, fun r => ?_⟩
    refine ((Cut.integrable_gauss_exp (V := E d) (b := 1 / 2) (by norm_num) r).const_mul (gaussConst (E d) * |Cb|)).mono' (Measurable.aestronglyMeasurable
      (by have := hcm.measurable; fun_prop)) (ae_of_all _ fun w => ?_)
    have := gauss_pos w
    rw [Real.norm_of_nonneg (by positivity), norm_mul, Real.norm_of_nonneg hG.le, Real.norm_eq_abs, Real.exp_add]
    have e2 : gauss w = Real.exp (-(1 / 2 * ‖w‖ ^ 2)) := by rw [gauss]; congr 1; ring
    rw [e2]
    calc _ ≤ Real.exp (r * ‖w‖) * (Real.exp (-(1 / 2 * ‖w‖ ^ 2)) * (gaussConst (E d) * |Cb|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcb w) hG.le) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = _ := by ring
  have htail2 : HasTail (volume : Measure (E d)) (fun w => w) p := by
    refine ⟨aestronglyMeasurable_id, Measurable.aestronglyMeasurable (by have := hcm.measurable; fun_prop), fun r => ?_⟩
    refine ((htail.2.2 r).add (htail1.2.2 r)).mono' (Measurable.aestronglyMeasurable (by have := hcm.measurable; fun_prop)) (ae_of_all _ fun w => ?_)
    have := gauss_pos w
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add, ← mul_add]
    gcongr
    have e2 : p w = gaussConst (E d) * ((D.withB B₀).cX ϑ e a α v X f w * κ w) - gaussConst (E d) * (D.withB B₀).cX ϑ e a α v X f w := by rw [hp]; ring
    rw [e2]; exact norm_sub_le _ _
  have hkey : (fun z => Real.exp (-‖α • z‖ ^ 2 / 2) * (D.withB B₀).FD ϑ e a α v X f z - heat 1 ((D.withB B₀).cX ϑ e a α v X f) (α • z)) =
      fun z => gconv (volume : Measure (E d)) (fun w => w) p (α • z) := by
    funext z
    rw [FD_eq_heat, heat_eq_gconv, gconv, gconv, gconv]
    have i1 := htail.integrable (α • z) 0
    have i2 := htail1.integrable (α • z) 0
    simp only [zero_mul, Real.exp_zero, one_mul] at i1 i2
    have hg0 := fun w : E d => (gauss_pos (α • z - w)).le
    have j1 : Integrable fun w => gauss (α • z - w) * (gaussConst (E d) * ((D.withB B₀).cX ϑ e a α v X f w * κ w)) :=
      i1.mono' (Measurable.aestronglyMeasurable (by have := hcm.measurable; fun_prop)) (ae_of_all _ fun w => by rw [norm_mul, Real.norm_of_nonneg (hg0 w)])
    have j2 : Integrable fun w => gauss (α • z - w) * (gaussConst (E d) * (D.withB B₀).cX ϑ e a α v X f w) :=
      i2.mono' (Measurable.aestronglyMeasurable (by have := hcm.measurable; fun_prop)) (ae_of_all _ fun w => by rw [norm_mul, Real.norm_of_nonneg (hg0 w)])
    refine (integral_sub j1 j2).symm.trans (integral_congr_ae (ae_of_all _ fun w => ?_))
    simp only [hp]; ring
  rw [hkey, iteratedFDeriv_comp_const_smul α (contDiff_gconv htail2), norm_smul, norm_pow, Real.norm_of_nonneg hα.le]
  have hder := norm_iteratedFDeriv_gconv_le htail2 i (α • z)
  -- the two regions
  set q : E d → ℝ := fun w => (1 + ‖w - α • z‖) ^ 2 * gauss (w - α • z) with hq
  have hq0 : ∀ w, 0 ≤ q w := fun w => mul_nonneg (by positivity) (gauss_pos _).le
  have hqi : Integrable q := hI.comp_sub_right (α • z)
  set S := {w : E d | τ / 2 ≤ ‖w - α • z‖} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  set Ein := Real.exp (-(c₁ * τ ^ 2))
  set Eex := Real.exp (-(3 / 64 * τ ^ 2))
  have hpb : ∀ w, ‖p w‖ = gaussConst (E d) * (|(D.withB B₀).cX ϑ e a α v X f w| * |κ w - 1|) := fun w => by
    rw [hp]; simp only [norm_mul, Real.norm_eq_abs, abs_of_pos hG]
  have hbound : ∀ w, (1 + ‖w - α • z‖) ^ i * (gauss (α • z - w) * ‖p w‖) ≤ gaussConst (E d) * (M * Ein * q w + S.indicator (fun w => M' * (q w / (D.withB B₀).ρR e a α v X (α • w))) w) := fun w => by
    have hgs : gauss (α • z - w) = gauss (w - α • z) := by rw [gauss, gauss, norm_sub_rev]
    have hg1 := gauss_pos (w - α • z)
    have hpw : (1 + ‖w - α • z‖) ^ i ≤ (1 + ‖w - α • z‖) ^ 2 := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hi
    rw [hpb, hgs]
    have h10 : (1 + ‖w - α • z‖) ^ i * (gauss (w - α • z) * (gaussConst (E d) * (|(D.withB B₀).cX ϑ e a α v X f w| * |κ w - 1|))) ≤ gaussConst (E d) * (q w * (|Cb| * |κ w - 1|)) := by
      calc _ ≤ (1 + ‖w - α • z‖) ^ 2 * (gauss (w - α • z) * (gaussConst (E d) * (|Cb| * |κ w - 1|))) :=
            mul_le_mul hpw (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcb w) (abs_nonneg _)) hG.le) hg1.le) (by positivity) (by positivity)
        _ = _ := by rw [hq]; ring
    refine h10.trans (mul_le_mul_of_nonneg_left ?_ hG.le)
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      have h11 : |κ w - 1| ≤ C₂ * U / (D.withB B₀).ρR e a α v X (α • w) := by
        have h12 := spos (α • w)
        rw [hκ]
        simp only
        rw [div_sub_one h12.ne', abs_of_nonneg (div_nonneg (sub_nonneg.2 (sle _)) h12.le)]
        gcongr
        linarith [hρU (α • w)]
      have h13 : 0 ≤ M * Ein * q w := mul_nonneg (by positivity) (hq0 w)
      calc _ ≤ q w * (|Cb| * (C₂ * U / (D.withB B₀).ρR e a α v X (α • w))) := by have := hq0 w; gcongr
        _ = M' * (q w / (D.withB B₀).ρR e a α v X (α • w)) := by ring
        _ ≤ _ := by linarith
    · rw [indicator_of_notMem hw, add_zero]
      have h11 : |κ w - 1| ≤ |Ci| * Ein := by
        refine (((h6 X hX z hz).1 w (not_le.1 hw).le).2.2.2).trans ?_
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      calc _ ≤ q w * (|Cb| * (|Ci| * Ein)) := by have := hq0 w; gcongr
        _ = _ := by ring
  obtain ⟨x1, x2⟩ := h7 X hX z hz
  have hir : Integrable fun w => gaussConst (E d) * (M * Ein * q w + S.indicator (fun w => M' * (q w / (D.withB B₀).ρR e a α v X (α • w))) w) :=
    ((hqi.const_mul _).add ((integrable_indicator_iff hSm).2 (x1.const_mul M'))).const_mul _
  have htot : ∫ w, (1 + ‖w - α • z‖) ^ i * (gauss (α • z - w) * ‖p w‖) ≤ gaussConst (E d) * (M * Ein * I + M' * (Ce * a⁻¹ ^ d * Eex)) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (by positivity) (mul_nonneg (gauss_pos _).le (norm_nonneg _))) hir (ae_of_all _ hbound)).trans ?_
    rw [integral_const_mul, integral_add (hqi.const_mul _) ((integrable_indicator_iff hSm).2 (x1.const_mul M')), integral_const_mul, integral_indicator hSm, integral_const_mul]
    have e2 : ∫ w, q w = I := integral_sub_right_eq_self (fun h : E d => (1 + ‖h‖) ^ 2 * gauss h) (α • z)
    rw [e2]
    have : 0 ≤ M' := by positivity
    gcongr
  have had : 1 ≤ a⁻¹ ^ d := one_le_pow₀ ((one_le_inv₀ ha).2 h4.2.1)
  have hE1 : Ein ≤ Real.exp (-(c * τ ^ 2)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  have hE2 : Eex ≤ Real.exp (-(c * τ ^ 2)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
  set T := Real.exp (-(c * τ ^ 2))
  have hE0 : 0 < T := Real.exp_pos _
  have h20 : (2 : ℝ) ^ i * i ! ≤ 8 := by interval_cases i <;> norm_num [Nat.factorial]
  have h21 : 0 ≤ ∫ w, (1 + ‖w - α • z‖) ^ i * (gauss (α • z - w) * ‖p w‖) := integral_nonneg fun w => mul_nonneg (by positivity) (mul_nonneg (gauss_pos _).le (norm_nonneg _))
  have hM' : 0 ≤ M' := by positivity
  calc _ ≤ 1 * (8 * (gaussConst (E d) * (M * Ein * I + M' * (Ce * a⁻¹ ^ d * Eex)))) :=
        mul_le_mul (pow_le_one₀ hα.le hα1.le) (hder.trans (mul_le_mul h20 htot h21 (by norm_num))) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (8 * (gaussConst (E d) * (M * T * I + M' * (Ce * a⁻¹ ^ d * T)))) := by gcongr
    _ ≤ 1 * (8 * (gaussConst (E d) * (M * T * I * a⁻¹ ^ d + M' * (Ce * a⁻¹ ^ d * T) + 1 * a⁻¹ ^ d * T))) := by
      have h22 : M * T * I ≤ M * T * I * a⁻¹ ^ d := le_mul_of_one_le_right (by positivity) had
      have h23 : 0 ≤ 1 * a⁻¹ ^ d * T := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hG.le) (by norm_num)) zero_le_one
    _ = _ := by ring

/-- the exponents for large `B₀` -/
theorem exists_B₁ {D : Par d N} (hD : D.OK) {lam : ℝ} (hlam : 0 < lam) {K : ℝ} (hK : 0 < K) {c : ℝ} (hc : 0 < c) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ →
    Along K lam fun e a α => Real.exp (-(c * ((1 - α ^ 2) * (D.withB B₀).R e a) ^ 2)) ≤ Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) := by
  have hα := hD.α₀_pos
  have hθ := hD.θ₀_pos
  set s := D.α₀ * lam with hs
  have hs0 : 0 < s := by positivity
  have hsc := Real.sq_sqrt hc.le
  have hsc0 := Real.sqrt_pos.2 hc
  refine ⟨D.θ₀ / (√c * s), by positivity, fun B₀ hB => ?_⟩
  have hB₀ : 0 < B₀ := (by positivity : 0 < D.θ₀ / (√c * s)).trans_le hB
  refine (along_tau (hD.withB hB₀) hlam hK 0).mono hK fun e a α he ha hα' hα1 _ ⟨_, h1, _⟩ => Real.exp_le_exp.2 (neg_le_neg ?_)
  replace h1 : D.α₀ * (lam * B₀) / a ≤ (1 - α ^ 2) * (D.withB B₀).R e a := h1
  rw [div_le_iff₀ (by positivity)] at hB
  have h2 : (D.θ₀ / a) ^ 2 ≤ (√c * ((1 - α ^ 2) * (D.withB B₀).R e a)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_left h1 hsc0.le)) 2
    rw [← mul_div_assoc]
    gcongr
    linarith
  rw [mul_pow, hsc] at h2
  refine le_trans ?_ h2
  rw [div_pow]
  gcongr
  nlinarith [sq_nonneg a]

/-- **l. 10194–10202**: for one `B₀`, chosen before `v` and `ε`, the second transform is `(H c_X)(αz)` up to `O(a^{-d} e^{-θ₀²/(2a²)})` in `C²` -/
theorem truncated_transform {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ →
    ∀ v : E d → ℝ, IsBandLimitedFactor v → ∃ C : ℝ, Along (D.KK k) lam fun e a α => ∀ X, (D.withB B₀).IsMotion e a X →
      ∀ f, (D.withB B₀).IsInverse χ e a α v X f → ∀ z ∈ (D.withB B₀).box e a, ∀ i ≤ 2,
        ‖iteratedFDeriv ℝ i (fun z => Real.exp (-‖α • z‖ ^ 2 / 2) * (D.withB B₀).FD ϑ e a α v X f z - heat 1 ((D.withB B₀).cX ϑ e a α v X f) (α • z)) z‖ ≤
          C * a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2))) := by
  have hK0 := hF.ok.KK_pos k
  obtain ⟨c, hc, h⟩ := transform_error hF hlam k
  obtain ⟨B₁, hB₁, hE⟩ := exists_B₁ hF.ok hlam hK0 hc
  refine ⟨B₁, hB₁, fun B₀ hB v hv => ?_⟩
  obtain ⟨C, hC, h1⟩ := h v hv B₀ (hB₁.trans_le hB)
  refine ⟨C, (h1.and (hE B₀ hB)).mono hK0 fun e a α he ha hα hα1 _ ⟨h2, h3⟩ X hX f hf z hz i hi => (h2 X hX f hf z hz i hi).trans ?_⟩
  gcongr

/-- **l. 10195–10202**: `B₀` can be fixed so large that both errors are at most `O(a^{-d} e^{-θ₀²/(2a²)})`; this is the hypothesis `IsLarge` of the texts of N219 -/
theorem exists_large {D : Par d N} {ϑ χ : E d → ℝ} (hF : Full D ϑ χ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ B₀ : ℝ, B₁ ≤ B₀ → IsLarge (D.withB B₀) ϑ χ lam k := by
  have hK0 := hF.ok.KK_pos k
  obtain ⟨W, hW⟩ := hF.ok.small
  obtain ⟨c, hc, h⟩ := transform_error hF hlam k
  obtain ⟨c', hc', h'⟩ := interior_region hF hlam k
  obtain ⟨B₁, hB₁, hE⟩ := exists_B₁ hF.ok hlam hK0 hc
  obtain ⟨B₂, hB₂, hE'⟩ := exists_B₁ hF.ok hlam hK0 hc'
  refine ⟨max B₁ B₂, lt_max_of_lt_left hB₁, fun B₀ hB v hv => ?_⟩
  have hB1 := (le_max_left _ _).trans hB
  have hB2 := (le_max_right _ _).trans hB
  obtain ⟨C, hC, h1⟩ := h v hv B₀ (hB₁.trans_le hB1)
  obtain ⟨C', h1'⟩ := h' v hv B₀ (hB₁.trans_le hB1)
  refine ⟨C + |C'|, ((h1.and (hE B₀ hB1)).and ((h1'.and (hE' B₀ hB2)).and (Along.of_scale hK0 hW))).mono hK0 fun e a α he ha hα hα1 _ ⟨⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ X hX f hf z hz i hi => ?_⟩
  have had : 1 ≤ a⁻¹ ^ d := one_le_pow₀ ((one_le_inv₀ ha).2 h6.2.1)
  have q1 := h2 X hX f hf z hz i hi
  have q2 := (h4 X hX z hz).2.2 i hi
  refine (add_le_add q1 q2).trans ?_
  change C * a⁻¹ ^ d * _ + C' * _ ≤ (C + |C'|) * a⁻¹ ^ d * Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2)))
  set E := Real.exp (-(D.θ₀ ^ 2 / (2 * a ^ 2)))
  have hE0 : 0 < E := Real.exp_pos _
  calc _ ≤ C * a⁻¹ ^ d * E + |C'| * (a⁻¹ ^ d * E) := by
        refine add_le_add (by gcongr) ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (h5.trans ?_) (abs_nonneg _)))
        exact le_mul_of_one_le_left hE0.le had
    _ = _ := by ring
end SGF.MeshText

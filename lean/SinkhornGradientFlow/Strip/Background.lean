module
public import SinkhornGradientFlow.Strip.Cutoff
public import SinkhornGradientFlow.Strip.Avg
import SinkhornGradientFlow.Strip.Nonzero
public import SinkhornGradientFlow.Scaling.Solution
import SinkhornGradientFlow.Strip.Factor
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Scaling.CutoffLimit
import SinkhornGradientFlow.Flow.Wellposed
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Scaling.Existence

/-! # Backgrounds close to a target on a complex strip

Manuscript, l. 7715–7822: a target whose density extends holomorphically past a strip is approximated by a background with compact Fourier support, in the
class with smaller margins, in `W₂`, and uniformly on a smaller strip. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Scaling SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip
variable {d : ℕ} {Q Q' : Set (E d)} {m L lam α μ κ ϱ : ℝ}

/-- `e^{-λ z·z/2}` -/
def gaussL (d : ℕ) (lam : ℝ) (z : CE d) : ℂ := Complex.exp (-(lam * ∑ i, z i ^ 2) / 2)

theorem gaussL_toC (x : E d) : gaussL d lam (toC x) = (Real.exp (-(lam * ‖x‖ ^ 2 / 2)) : ℝ) := by
  rw [gaussL, EuclideanSpace.real_norm_sq_eq]; push_cast; congr 1; simp only [toC_apply]; ring

theorem differentiable_gaussL : Differentiable ℂ (gaussL d lam) := by unfold gaussL; fun_prop

theorem gaussL_ne_zero (z : CE d) : gaussL d lam z ≠ 0 := Complex.exp_ne_zero _

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {U w : V → ℝ}

/-- a small change of the potential changes the normalising constant by a factor close to one -/
theorem integral_exp_near (hU : Integrable fun x => Real.exp (-U x)) (hZ : 0 < ∫ x, Real.exp (-U x)) (hw : Continuous w) {e : ℝ} (he : ∀ x, |w x| ≤ e) :
    |(∫ x, Real.exp (-U x)) * (∫ x, Real.exp (-(U x - w x)))⁻¹ - 1| ≤ Real.exp e - 1 ∧ (∫ x, Real.exp (-(U x - w x)))⁻¹ ≤ Real.exp e * (∫ x, Real.exp (-U x))⁻¹ := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he 0)
  have e1 : ∀ x, Real.exp (-(U x - w x)) = Real.exp (-U x) * Real.exp (w x) := fun x => by rw [← Real.exp_add]; congr 1; ring
  have hi : Integrable fun x => Real.exp (-(U x - w x)) := by
    simp_rw [e1]
    exact hU.mul_bdd (c := Real.exp e) (by fun_prop) (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.2 (abs_le.1 (he x)).2)
  have h1 : (∫ x, Real.exp (-(U x - w x))) ≤ Real.exp e * ∫ x, Real.exp (-U x) := by
    rw [← integral_const_mul]
    refine integral_mono hi (hU.const_mul _) fun x => ?_
    beta_reduce
    rw [e1, mul_comm]; gcongr; exact (abs_le.1 (he x)).2
  have h2 : Real.exp (-e) * (∫ x, Real.exp (-U x)) ≤ ∫ x, Real.exp (-(U x - w x)) := by
    rw [← integral_const_mul]
    refine integral_mono (hU.const_mul _) hi fun x => ?_
    beta_reduce
    rw [e1, mul_comm]; gcongr; exact (abs_le.1 (he x)).1
  set A := ∫ x, Real.exp (-U x)
  set B := ∫ x, Real.exp (-(U x - w x))
  have hB : 0 < B := lt_of_lt_of_le (by positivity) h2
  have h3 : A * B⁻¹ ≤ Real.exp e := by
    rw [← div_eq_mul_inv, div_le_iff₀ hB]
    calc A = Real.exp e * (Real.exp (-e) * A) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp e * B := by gcongr
  have h4 : Real.exp (-e) ≤ A * B⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hB]
    calc Real.exp (-e) * B ≤ Real.exp (-e) * (Real.exp e * A) := by gcongr
      _ = A := by rw [← mul_assoc, ← Real.exp_add]; simp
  refine ⟨abs_le.2 ⟨?_, by linarith⟩, ?_⟩
  · have h5 : 2 ≤ Real.exp e + Real.exp (-e) := by linarith [Real.add_one_le_exp e, Real.add_one_le_exp (-e)]
    linarith
  · calc B⁻¹ = A * B⁻¹ * A⁻¹ := by field_simp
      _ ≤ _ := by gcongr

end general

/-- **the holomorphic extension of the scaling factor**, l. 7762–7768: `h = e^v` extends to a neighbourhood of the strip where the density does -/
theorem factor_extends_strip {ε : Coeff} (hα : 0 < α) (h : ε.1 * lam = (1 - α ^ 2) / α) (hm : 0 < m) {v : E d → ℝ} (cv : Continuous v) {Mv : ℝ} (hMv : ∀ x, |v x| ≤ Mv)
    {p : PTwo (E d)} (hp : HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - (v x + Real.log (avg α (ε.1 * α) (fun y => Real.exp (v y)) x))) (hpm : IsStronglyLogConcave m p)
    {c : ℝ} (hc : 0 < c) (hϱ1 : ϱ < ε.1 * √m) {W : Set (CE d)} {F : CE d → ℂ} (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hl : strip Q ϱ ⊆ W) :
    ∃ W', IsOpen W' ∧ strip Q ϱ ⊆ W' ∧ W' ⊆ W ∧ DifferentiableOn ℂ (fun z => F z / (c * gaussL d lam z * avgZ α (ε.1 * α) (fun y => Real.exp (v y)) z)) W' ∧
      ∀ y, F (toC y) = (c * Real.exp (-(lam * ‖y‖ ^ 2 / 2)) * (Real.exp (v y) * avg α (ε.1 * α) (fun y => Real.exp (v y)) y) : ℝ) →
        F (toC y) / (c * gaussL d lam (toC y) * avgZ α (ε.1 * α) (fun y => Real.exp (v y)) (toC y)) = (Real.exp (v y) : ℝ) := by
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  have hP0 : ∀ x, 0 < avg α (ε.1 * α) (fun y => Real.exp (v y)) x := avg_exp_pos cv hMv
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hdA : Differentiable ℂ (avgZ α (ε.1 * α) fun y => Real.exp (v y)) := differentiable_avgZ (by fun_prop) (exp_bdd hMv)
  refine ⟨W ∩ {z | avgZ α (ε.1 * α) (fun y => Real.exp (v y)) z ≠ 0}, hW.inter (isOpen_ne_fun hdA.continuous continuous_const), fun z hz => ⟨hl hz, ?_⟩, inter_subset_left, fun z hz => ?_, fun y hy => ?_⟩
  · refine avgZ_ne_zero_of_potential hα h hm (by fun_prop) (Real.exp_pos (-Mv)) (fun x => Real.exp_le_exp.2 (abs_le.1 (hMv x)).1) (fun x => Real.exp_le_exp.2 (abs_le.1 (hMv x)).2)
      ?_ hpm (hz.2.trans_lt hϱ1)
    simpa only [Real.log_exp] using hp
  · have h4 : DifferentiableAt ℂ (fun z => c * gaussL d lam z * avgZ α (ε.1 * α) (fun y => Real.exp (v y)) z) z := ((differentiable_gaussL z).const_mul _).mul (hdA z)
    have h5 := (hF.mono inter_subset_left z hz).mul (h4.differentiableWithinAt.fun_inv (mul_ne_zero (mul_ne_zero hc' (gaussL_ne_zero z)) hz.2))
    exact h5.congr_of_eventuallyEq (.of_forall fun y => div_eq_mul_inv _ _) (div_eq_mul_inv _ _)
  · have h6 := (hP0 y).ne'
    have h7 := (Real.exp_pos (-(lam * ‖y‖ ^ 2 / 2))).ne'
    rw [hy, avgZ_toC hs, gaussL_toC, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    field_simp

/-- **l. 7728–7822**, for `p ∝ e^{-λ|x|²/2 + f}` with `f` smooth of compact support: a background with the log ratio small with `j` derivatives, and uniformly
close on the smaller strip -/
theorem exists_background_cut (ε : Coeff) (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) (hϱ : ϱ ≤ 1 / 8) (hϱ1 : ϱ < ε.1 * √m)
    {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {p : PTwo (E d)} (hp : HasPotential p fun x => lam * ‖x‖ ^ 2 / 2 - f x) (hpm : IsStronglyLogConcave m p)
    {W : Set (CE d)} {F : CE d → ℂ} (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hQ : IsCompact Q) (hQ' : IsCompact Q') (hQQ : ∀ x ∈ Q, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Q')
    (hl : strip Q' ϱ ⊆ W) (hUF : ∀ y ∈ Q', F (toC y) = (dens (fun x => lam * ‖x‖ ^ 2 / 2 - f x) y : ℝ)) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u w : E d → ℝ) (b : PTwo (E d)) (Fb : CE d → ℂ), IsFactor u ∧ IsBackground ε (fun _ => lam) (fun _ => α) u b ∧ HasLogRatio b p w ∧
      (∀ k ≤ j, ∀ x, ‖iteratedFDeriv ℝ k w x‖ ≤ δ) ∧ dist b p < δ ∧ Differentiable ℂ Fb ∧
      (∀ x, Fb (toC x) = (dens (fun x => lam * ‖x‖ ^ 2 / 2 - f x - w x) x : ℝ)) ∧ ∀ z ∈ strip Q ϱ, ‖Fb z - F z‖ ≤ δ := by
  have hs : 0 < ε.1 * α := mul_pos ε.2 hα
  have hlam := lam_pos hα hα1 h
  have hZ := hp.density.1
  have hQs := subset_of_nbhd hQQ
  have hlW : strip Q ϱ ⊆ W := (strip_mono hQs le_rfl).trans hl
  have hK := isCompact_strip hQ ϱ
  obtain ⟨K, hK0, hKF⟩ : ∃ K, 0 ≤ K ∧ ∀ z ∈ strip Q ϱ, ‖F z‖ ≤ K := by
    obtain ⟨K, hK⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hlW)
    exact ⟨|K|, abs_nonneg _, fun z hz => (hK z hz).trans (le_abs_self K)⟩
  have hiR : Integrable fun x => Real.exp (-(lam * ‖x‖ ^ 2 / 2 - f x)) := by
    by_contra hc
    rw [integral_undef hc] at hZ
    exact lt_irrefl _ hZ
  set Z := ∫ x, Real.exp (-(lam * ‖x‖ ^ 2 / 2 - f x)) with hZd
  -- the scaling factor and its extension
  obtain ⟨v, hv⟩ := exists_solution_one (V := E d) hα hα1 hs hf hfc
  obtain ⟨Mv, hMv⟩ := hv.2.1
  have cv := hv.1
  have hvf : ∀ x, v x + Real.log (avg α (ε.1 * α) (fun y => Real.exp (v y)) x) = f x := fun x => by simpa only [one_mul] using hv.2.2 x
  have hP0 : ∀ x, 0 < avg α (ε.1 * α) (fun y => Real.exp (v y)) x := avg_exp_pos cv hMv
  have hdA : Differentiable ℂ (avgZ α (ε.1 * α) fun y => Real.exp (v y)) := differentiable_avgZ (by fun_prop) (exp_bdd hMv)
  obtain ⟨W', hW', hlW', -, hFh, hvF⟩ := factor_extends_strip (c := Z⁻¹) hα h hm cv hMv (p := p) (by simpa only [hvf] using hp) hpm (inv_pos.2 hZ) hϱ1 hW hF hl
  set Fh : CE d → ℂ := fun z => F z / (((Z⁻¹ : ℝ) : ℂ) * gaussL d lam z * avgZ α (ε.1 * α) (fun y => Real.exp (v y)) z) with hFhd
  have hvF' : ∀ y ∈ Q', Fh (toC y) = (Real.exp (v y) : ℝ) := fun y hy => hvF y (by
    rw [hUF y hy, dens, mul_assoc]
    congr 2
    rw [← Real.exp_log (hP0 y)]
    rw [← Real.exp_add, ← Real.exp_add, hvf]
    congr 1; ring)
  -- bounds on the strip
  obtain ⟨A, hA0, hAh, hAp, hAg⟩ : ∃ A, 0 ≤ A ∧ (∀ z ∈ strip Q ϱ, ‖Fh z‖ ≤ A) ∧ (∀ z ∈ strip Q ϱ, ‖avgZ α (ε.1 * α) (fun y => Real.exp (v y)) z‖ ≤ A) ∧
      ∀ z ∈ strip Q ϱ, ‖gaussL d lam z‖ ≤ A := by
    obtain ⟨A₁, h₁⟩ := hK.exists_bound_of_continuousOn (hFh.continuousOn.mono ((strip_mono hQs le_rfl).trans hlW'))
    obtain ⟨A₂, h₂⟩ := hK.exists_bound_of_continuousOn (hdA.continuous.continuousOn)
    obtain ⟨A₃, h₃⟩ := hK.exists_bound_of_continuousOn (differentiable_gaussL (d := d) (lam := lam)).continuous.continuousOn
    refine ⟨|A₁| + |A₂| + |A₃|, by positivity, fun z hz => (h₁ z hz).trans ?_, fun z hz => (h₂ z hz).trans ?_, fun z hz => (h₃ z hz).trans ?_⟩
    · linarith [le_abs_self A₁, abs_nonneg A₂, abs_nonneg A₃]
    · linarith [le_abs_self A₂, abs_nonneg A₁, abs_nonneg A₃]
    · linarith [le_abs_self A₃, abs_nonneg A₂, abs_nonneg A₁]
  -- the choice of the error
  obtain ⟨e₁, he₁, hdist⟩ := exists_logRatio_dist_lt (p := p) (IsStronglyLogConcave.hasGaussianMoment hm hpm) hδ
  have hφ : Tendsto (fun e : ℝ => Real.exp e * (Real.exp (2 * e) * Z⁻¹) * (A * (e * (A + e) + A * e)) + (Real.exp e * (Real.exp (2 * e) - 1) + (Real.exp e - 1)) * K) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun e : ℝ => Real.exp e * (Real.exp (2 * e) * Z⁻¹) * (A * (e * (A + e) + A * e)) + (Real.exp e * (Real.exp (2 * e) - 1) + (Real.exp e - 1)) * K := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  obtain ⟨e, he0, hee, heκ, hφe⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (((ge_mem_nhds (half_pos he₁)).filter_mono nhdsWithin_le_nhds).and
    (((ge_mem_nhds (half_pos hδ)).filter_mono nhdsWithin_le_nhds).and (hφ.eventually (ge_mem_nhds hδ))))).exists
  have he0 : 0 < e := he0
  obtain ⟨u, 𝒰, hu, ⟨c, hc, hcu⟩, ⟨C, hCu⟩, hfac, hGs, hG, h𝒰, h𝒰u, h𝒰F, hPu⟩ := exists_factor_strip hα hα1 hs hf hfc hv hW' hFh hQ hQ' hQQ hlW' hϱ hvF' j he0
  have hup : ∀ x, 0 < u x := fun x => hc.trans_le (hcu x)
  have huM : ∀ x, |u x| ≤ C := fun x => by rw [abs_of_pos (hup x)]; exact hCu x
  have hPp : ∀ x, 0 < avg α (ε.1 * α) u x := fun x => by
    have hi := integrable_comp_of_bdd hu.continuous huM (α • x) √(ε.1 * α)
    have := integral_mono (integrable_const c) hi fun z => hcu _
    rw [integral_const, probReal_univ, one_smul] at this
    exact hc.trans_le this
  have hG0 : ∀ x, |Real.log (u x) + Real.log (avg α (ε.1 * α) u x) - f x| ≤ e := fun x => ((hG x).of_le (Nat.zero_le j)).abs_le
  obtain ⟨b, ζ, hζ, hb, hbr⟩ := exists_background_of_factor ε hα hf hfc (meas_eq_gaussian_tilted hlam hp) hup hPp hGs hG0
  set w : E d → ℝ := fun x => Real.log (u x) + Real.log (avg α (ε.1 * α) u x) - f x - ζ with hwd
  have hw2 : ∀ x, |w x| ≤ 2 * e := fun x => (abs_sub _ _).trans (by linarith [hG0 x])
  have hUbe : ∀ x, lam * ‖x‖ ^ 2 / 2 - f x - w x = lam * ‖x‖ ^ 2 / 2 - Real.log (u x) - Real.log (avg α (ε.1 * α) u x) + ζ := fun x => by simp only [hwd]; ring
  have hbU := hbr.hasPotential hp (by have := hf.continuous; fun_prop)
  set Zb := ∫ x, Real.exp (-(lam * ‖x‖ ^ 2 / 2 - f x - w x)) with hZbd
  have hZb : 0 < Zb := hbU.density.1
  obtain ⟨hn1, hn2⟩ := integral_exp_near hiR hZ hbr.1.continuous hw2
  have hr : 0 < √(ε.1 * α) := Real.sqrt_pos.2 hs
  let Fb : CE d → ℂ := fun z => ((Real.exp (-ζ) * Zb⁻¹ : ℝ) : ℂ) * gaussL d lam z * (𝒰 z * avgZ α (ε.1 * α) u z)
  refine ⟨fun y => u (√(ε.1 * α) • y), w, b, Fb, hfac _ hr, hb, hbr, fun k hk x => ?_, hdist b w hbr fun x => (hw2 x).trans (by linarith),
    (differentiable_gaussL.const_mul _).mul (h𝒰.mul (differentiable_avgZ hu.continuous huM)), fun x => ?_, fun z hz => ?_⟩
  · rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact (hw2 x).trans (by linarith)
    · have e2 : fderiv ℝ w = fderiv ℝ fun x => Real.log (u x) + Real.log (avg α (ε.1 * α) u x) - f x := funext fun x => by rw [hwd, fderiv_sub_const]
      rw [← norm_iteratedFDeriv_fderiv, e2, norm_iteratedFDeriv_fderiv]
      exact (hG x _ hk).trans (by linarith)
  · simp only [Fb]
    rw [h𝒰u, avgZ_toC hs, gaussL_toC, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [dens, ← hZbd, hUbe, mul_comm (Real.exp (-ζ)), mul_assoc, mul_assoc]
    congr 1
    nth_rw 1 [← Real.exp_log (hup x), ← Real.exp_log (hPp x)]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  · -- the error on the strip
    set P := avgZ α (ε.1 * α) (fun y => Real.exp (v y)) z with hPd
    set Pu := avgZ α (ε.1 * α) u z with hPud
    set g := gaussL d lam z with hgd
    set cb : ℝ := Real.exp (-ζ) * Zb⁻¹ with hcb
    have hF1 : g * (Fh z * P) = Z * F z := by
      have h3 : P ≠ 0 := avgZ_ne_zero_of_potential hα h hm (by fun_prop) (Real.exp_pos (-Mv)) (fun x => Real.exp_le_exp.2 (abs_le.1 (hMv x)).1)
        (fun x => Real.exp_le_exp.2 (abs_le.1 (hMv x)).2) (by simpa only [Real.log_exp, hvf] using hp) hpm (hz.2.trans_lt hϱ1)
      have h4 : g ≠ 0 := gaussL_ne_zero z
      have h5 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ.ne'
      simp only [hFhd]
      rw [← hPd, ← hgd]; push_cast; field_simp
    have hd1 : ‖𝒰 z * Pu - Fh z * P‖ ≤ e * (A + e) + A * e := by
      have h3 : ‖Pu‖ ≤ A + e := by
        calc ‖Pu‖ = ‖P + (Pu - P)‖ := by congr 1; ring
          _ ≤ A + e := (norm_add_le _ _).trans (add_le_add (hAp z hz) (hPu z hz))
      calc _ = ‖(𝒰 z - Fh z) * Pu + Fh z * (Pu - P)‖ := by congr 1; ring
        _ ≤ ‖𝒰 z - Fh z‖ * ‖Pu‖ + ‖Fh z‖ * ‖Pu - P‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ e * (A + e) + A * e := by gcongr; exacts [h𝒰F z hz, hAh z hz, hPu z hz]
    have hζ1 : Real.exp (-ζ) ≤ Real.exp e := Real.exp_le_exp.2 (by linarith [(abs_le.1 hζ).1])
    have hcb0 : 0 ≤ cb := by positivity
    have hcb1 : cb ≤ Real.exp e * (Real.exp (2 * e) * Z⁻¹) := by rw [hcb]; gcongr
    have hcbZ : |cb * Z - 1| ≤ Real.exp e * (Real.exp (2 * e) - 1) + (Real.exp e - 1) := by
      have e1 : cb * Z - 1 = Real.exp (-ζ) * (Z * Zb⁻¹ - 1) + (Real.exp (-ζ) - 1) := by rw [hcb]; ring
      have h5 : |Real.exp (-ζ) - 1| ≤ Real.exp e - 1 := by
        rw [abs_le]
        have h6 : Real.exp (-e) ≤ Real.exp (-ζ) := Real.exp_le_exp.2 (by linarith [(abs_le.1 hζ).2])
        constructor <;> linarith [Real.add_one_le_exp e, Real.add_one_le_exp (-e)]
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ h5)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      gcongr
    have e2 : Fb z - F z = cb * g * (𝒰 z * Pu - Fh z * P) + ((cb * Z - 1 : ℝ) : ℂ) * F z := by
      have h5 : Fb z = cb * g * (𝒰 z * Pu) := rfl
      rw [h5]; push_cast
      linear_combination (cb : ℂ) * hF1
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hcb0, Real.norm_eq_abs]
    refine le_trans (add_le_add ?_ (mul_le_mul hcbZ (hKF z hz) (norm_nonneg _) ((abs_nonneg _).trans hcbZ))) hφe
    rw [← mul_assoc _ A]
    gcongr; exact hAg z hz

/-- **l. 7715–7822**, the conclusion of the subsection for a target of the class -/
theorem exists_background_strip (ε : Coeff) (hm : 0 < m) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α) (h1 : m + μ ≤ lam) (h2 : lam ≤ L - μ)
    (hκ : 0 < κ) (hκμ : κ < μ) (hϱ : ϱ ≤ 1 / 8) (hϱ1 : ϱ < ε.1 * √m) {p : PTwo (E d)} {U : E d → ℝ} (hU : IsClass (m + μ) (L - μ) U) (hp : HasPotential p U)
    {W : Set (CE d)} {F : CE d → ℂ} (hW : IsOpen W) (hF : DifferentiableOn ℂ F W) (hQ : IsCompact Q) (hQ' : IsCompact Q') (hQQ : ∀ x ∈ Q, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Q')
    (hl : strip Q' ϱ ⊆ W) (hUF : ∀ y ∈ Q', F (toC y) = (dens U y : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u Ub : E d → ℝ) (b : PTwo (E d)) (Fb : CE d → ℂ), IsFactor u ∧ IsBackground ε (fun _ => lam) (fun _ => α) u b ∧ HasPotential b Ub ∧
      IsClass (m + μ - κ) (L - μ + κ) Ub ∧ dist b p < δ ∧ Differentiable ℂ Fb ∧ (∀ x, Fb (toC x) = (dens Ub x : ℝ)) ∧ ∀ z ∈ strip Q ϱ, ‖Fb z - F z‖ ≤ δ := by
  have hZ := hp.density.1
  have hlW : strip Q ϱ ⊆ W := (strip_mono (subset_of_nbhd hQQ) le_rfl).trans hl
  obtain ⟨B, hB⟩ := hQ'.isBounded.exists_norm_le
  obtain ⟨K, hK0, hKF⟩ : ∃ K, 0 ≤ K ∧ ∀ z ∈ strip Q ϱ, ‖F z‖ ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_strip hQ ϱ).exists_bound_of_continuousOn (hF.continuousOn.mono hlW)
    exact ⟨|K|, abs_nonneg _, fun z hz => (hK z hz).trans (le_abs_self K)⟩
  -- the spatial cutoff
  obtain ⟨R, pR, hRl, hR1, hWc, hWp, hRp, hRZ⟩ := exists_cutoff_law (δ := min (δ / 2) (δ / 2 / (K + 1))) hm h1 h2 hU hp (half_pos hκ) (by linarith) (by positivity) B
  set f : E d → ℝ := fun x => logCutoff R x * (lam * ‖x‖ ^ 2 / 2 - U x) with hfd
  have hf : ContDiff ℝ ∞ f := (contDiff_logCutoff hR1).mul (contDiff_quadratic.sub hU.1)
  have hfc : HasCompactSupport f := (hasCompactSupport_logCutoff hR1).mul_right
  set ZR := ∫ x, Real.exp (-(lam * ‖x‖ ^ 2 / 2 - f x)) with hZR
  set Z := ∫ x, Real.exp (-U x) with hZd
  obtain ⟨u, w, b, Fb, a1, a2, a3, a4, a5, a6, a7, a8⟩ := exists_background_cut ε hm hα hα1 h hϱ hϱ1 hf hfc hWp
    ⟨_, hWc.contDiff_two, fun x v => (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (hWc.2.1 x v), hWp⟩ hW (F := fun z => ((Z * ZR⁻¹ : ℝ) : ℂ) * F z)
    (hF.const_mul _) hQ hQ' hQQ hl (fun y hy => by
      rw [hUF y hy, ← Complex.ofReal_mul]
      congr 1
      rw [dens, dens, ← hZd, ← hZR, hfd]
      beta_reduce
      rw [logCutoff_eq_one hR1 ((hB y hy).trans hRl), one_mul, sub_sub_cancel]
      field_simp) 2 (δ := min (δ / 2) (κ / 2)) (lt_min (half_pos hδ) (half_pos hκ))
  refine ⟨u, _, b, Fb, a1, a2, a3.hasPotential hWp hWc.1.continuous.measurable, ?_, ?_, a6, a7, fun z hz => ?_⟩
  · have hwD : ∀ x, ‖iteratedFDeriv ℝ 2 w x‖ ≤ κ / 2 := fun x => (a4 2 le_rfl x).trans (min_le_right _ _)
    have h3 := HessianGE.sub_small hWc.contDiff_two (a3.1.of_le (by simp)) hWc.2.1 hwD
    have h4 := HessianLE.sub_small hWc.contDiff_two (a3.1.of_le (by simp)) hWc.2.2 hwD
    refine ⟨hWc.1.sub a3.1, ?_, ?_⟩
    · convert h3 using 1; ring
    · convert h4 using 1; ring
  · calc dist b p ≤ dist b pR + dist pR p := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le (a5.trans_le (min_le_left _ _)) (hRp.trans (min_le_left _ _))
      _ = δ := add_halves δ
  · calc ‖Fb z - F z‖ = ‖(Fb z - ((Z * ZR⁻¹ : ℝ) : ℂ) * F z) + ((Z * ZR⁻¹ - 1 : ℝ) : ℂ) * F z‖ := by congr 1; push_cast; ring
      _ ≤ δ / 2 + δ / 2 := by
          refine (norm_add_le _ _).trans (add_le_add ((a8 z hz).trans (min_le_left _ _)) ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |Z * ZR⁻¹ - 1| * ‖F z‖ ≤ δ / 2 / (K + 1) * (K + 1) := by
                gcongr
                · exact hRZ.trans (min_le_right _ _)
                · linarith [hKF z hz]
            _ = δ / 2 := by field_simp
      _ = δ := add_halves δ

end SGF.Strip

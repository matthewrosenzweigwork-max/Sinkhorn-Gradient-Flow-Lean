module
public import SinkhornGradientFlow.Background.CutBand
public import SinkhornGradientFlow.Background.CutKernel
public import SinkhornGradientFlow.Background.CutCount
import TauCeti.Analysis.Fourier.Poisson.Lattice

/-! # Poisson summation for the array at rest

Support for the two Fourier estimates (manuscript, l. 6367-6381, l. 6489-6500 and l. 10064-10069). The sum over the sites
at rest of a kernel with compactly supported symbol `ψ` is a finite sum over the frequencies of the periods, also with a
band-limited factor `u`; the number of frequencies does not depend on `a`. -/

public section
open MeasureTheory ProbabilityTheory Topology Set SGF SGF.Arr SchwartzMap
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff FourierTransform
noncomputable section
namespace SGF.Cut
variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)} [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] {om : Fin N → ℝ}

theorem poisson_symbol {ψ : E d → ℂ} (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) {a : ℝ} (ha : 0 < a) (w y : E d) :
    ((a ^ d * ZLattice.covolume 𝓛 * (2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) * ∑' l : 𝓛, ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y - a • (w + (l : E d))⟫ : ℝ)) * ψ ξ =
      ∑' n : ZLattice.dual 𝓛, Complex.exp (Complex.I * (⟪(2 * Real.pi / a) • (n : E d), y - a • w⟫ : ℝ)) * ψ ((2 * Real.pi / a) • (n : E d)) := by
  set c := 2 * Real.pi / a with hc
  have hc0 : 0 < c := by positivity
  let A : E d ≃L[ℝ] E d := ContinuousLinearEquiv.smulLeft (Units.mk0 (-c) (neg_ne_zero.2 hc0.ne'))
  let p : 𝓢(E d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (h2.toSchwartzMap h1)
  have hp : ∀ n, p n = ψ (-c • n) := fun n => rfl
  let f : 𝓢(E d, ℂ) := 𝓕⁻ p
  have hf : ∀ x, ∫ ξ, Complex.exp (Complex.I * (⟪ξ, -(a • x)⟫ : ℝ)) * ψ ξ = ((c ^ d : ℝ) : ℂ) * f x := fun x => by
    have h3 := Measure.integral_comp_smul (volume : Measure (E d)) (fun ξ => Complex.exp (Complex.I * (⟪ξ, -(a • x)⟫ : ℝ)) * ψ ξ) (-c)
    have h4 : f x = ∫ n, Complex.exp (Complex.I * (⟪-c • n, -(a • x)⟫ : ℝ)) * ψ (-c • n) := by
      change (𝓕⁻ p) x = _
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (ae_of_all _ fun n => ?_)
      simp only [smul_eq_mul, hp]
      congr 2
      rw [real_inner_smul_left, inner_neg_right, real_inner_smul_right, mul_comm Complex.I]
      congr 2
      rw [hc]; field_simp
    rw [h4, h3, finrank_euclideanSpace_fin, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    have h5 : c ^ d * |((-c) ^ d)⁻¹| = 1 := by
      rw [abs_inv, abs_pow, abs_neg, abs_of_pos hc0, mul_inv_cancel₀ (by positivity)]
    rw [h5, Complex.ofReal_one, one_mul]
  have hL : ∀ l : 𝓛, ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y - a • (w + (l : E d))⟫ : ℝ)) * ψ ξ = ((c ^ d : ℝ) : ℂ) * f ((w - a⁻¹ • y) + l) := fun l => by
    rw [← hf]
    have e : y - a • (w + (l : E d)) = -(a • ((w - a⁻¹ • y) + l)) := by
      rw [smul_add, smul_add, smul_sub, smul_inv_smul₀ ha.ne']; abel
    rw [e]
  have hF : (𝓕 (f : E d → ℂ)) = p := by
    rw [← SchwartzMap.fourier_coe]; exact congrArg _ (FourierTransform.fourier_fourierInv_eq p)
  have hP := SchwartzMap.tsum_eq_tsum_dual_fourier f 𝓛 (w - a⁻¹ • y)
  rw [tsum_congr hL, tsum_mul_left, hP, hF, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have h6 : a ^ d * ZLattice.covolume 𝓛 * (2 * Real.pi) ^ (-(d : ℝ)) * c ^ d * (ZLattice.covolume 𝓛)⁻¹ = 1 := by
    have := (ZLattice.covolume_pos 𝓛).ne'
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, hc, div_pow]; field_simp
  rw [h6, Complex.ofReal_one, one_mul, ← (Equiv.neg (ZLattice.dual 𝓛)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [hp, mul_comm]
  have e1 : -c • ((Equiv.neg (ZLattice.dual 𝓛) n : ZLattice.dual 𝓛) : E d) = c • (n : E d) := by simp
  rw [e1]; congr 2
  have e2 : (2 * Real.pi : ℝ) * ⟪w - a⁻¹ • y, ((Equiv.neg (ZLattice.dual 𝓛) n : ZLattice.dual 𝓛) : E d)⟫ = ⟪c • (n : E d), y - a • w⟫ := by
    simp only [Equiv.neg_apply, NegMemClass.coe_neg, inner_neg_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm w, real_inner_comm y, hc]; field_simp; ring
  rw [← e2]; push_cast; ring

/-- the frequencies `2π n` of the periods in a ball -/
theorem finite_dual_ball (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] (R : ℝ) :
    {n : ZLattice.dual 𝓛 | ‖(2 * Real.pi) • (n : E d)‖ ≤ R}.Finite := by
  have h1 : DiscreteTopology ((ZLattice.dual 𝓛 : Submodule ℤ (E d)) : Set (E d)) := inferInstanceAs (DiscreteTopology (ZLattice.dual 𝓛))
  have hcl : IsClosed ((ZLattice.dual 𝓛 : Submodule ℤ (E d)) : Set (E d)) := AddSubgroup.isClosed_of_discreteTopology (U := (ZLattice.dual 𝓛).toAddSubgroup)
  have h2 := Metric.finite_isBounded_inter_isClosed (s := ((ZLattice.dual 𝓛 : Submodule ℤ (E d)) : Set (E d))) ⟨h1⟩
    (Metric.isBounded_closedBall (x := (0 : E d)) (r := R / (2 * Real.pi))) hcl
  refine (h2.preimage (f := fun l : ZLattice.dual 𝓛 => (l : E d)) Subtype.val_injective.injOn).subset fun l hl => ⟨?_, l.2⟩
  rw [mem_closedBall_zero_iff, le_div_iff₀' (by positivity)]
  rwa [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by positivity)] at hl

omit [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] in
theorem mem_frequencies_of_dual (n : ZLattice.dual 𝓛) : (2 * Real.pi) • (n : E d) ∈ frequencies 𝓛 := fun x hx => by
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.1 n.2 x hx
  exact ⟨m, by rw [real_inner_smul_left, hm]⟩

/-- the kernel with symbol `ψ` -/
@[expose] def kwave (ψ : E d → ℂ) (x : E d) : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (∫ ξ : E d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ ξ).re

theorem ker_eq_kwave {φ : E d → ℝ} {s s' : ℝ} (hφ : IsSymbol φ s s') {a : ℝ} (ha : 0 < a) : ker φ a = kwave fun ξ => (φ (a • ξ) : ℂ) :=
  funext fun x => ker_eq_re hφ ha x

/-- decay of the plane wave integral of a symbol -/
theorem exists_wave_decay {ψ : E d → ℂ} (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    ‖∫ ξ, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ ξ‖ ≤ C * (1 + ‖x‖)⁻¹ ^ n := by
  obtain ⟨k, hk⟩ := exists_schwartz_wave h1 h2
  refine ⟨2 ^ n * (Finset.Iic (n, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) k, by positivity, fun x => ?_⟩
  rw [← hk, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) (k := n) (n := 0) le_rfl le_rfl k x

theorem wave_shift (ψ : E d → ℂ) (η x : E d) : ∫ ξ, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ (ξ + η) =
    Complex.exp (-(Complex.I * (⟪η, x⟫ : ℝ))) * ∫ ξ, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ ξ := by
  rw [← integral_const_mul, ← integral_add_right_eq_self (fun ξ => Complex.exp (-(Complex.I * (⟪η, x⟫ : ℝ))) * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ ξ)) η]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add, inner_add_left]
  congr 2; push_cast; ring

/-- the array at rest with a band-limited factor -/
theorem hasBand_lattice (hom : ∀ k, 0 ≤ om k) (h1 : ∑ k, om k = 1) (R₀ K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ a, 0 < a → a ≤ 1 → ∀ (ψ : E d → ℂ) (U : ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ ξ, ψ ξ ≠ 0 → ‖ξ‖ ≤ R₀ / a) → (∀ ξ, ‖ψ ξ‖ ≤ U) →
      ∀ (ν : Measure (E d)) (θ : E d → ℂ) (u : E d → ℝ), FactorRep ν θ K u → ∀ w : Fin N → E d,
        HasBand (R₀ / a) (C * U * ν.real univ) (fun y => ∑' j, mass 𝓛 om a j * (u (pos 𝓛 w a j) * kwave ψ (y - pos 𝓛 w a j))) := by
  classical
  have hfin := finite_dual_ball 𝓛 (R₀ + K)
  set L := hfin.toFinset with hL
  refine ⟨L.card + 1, by positivity, fun a ha ha1 ψ U hψ1 hψ2 hψR hψU ν θ u hu w => ?_⟩
  have := hu.finite
  have : Module.Finite ℤ 𝓛 := ZLattice.module_finite ℝ 𝓛
  have : Countable 𝓛 := inferInstance
  have hU : 0 ≤ U := (norm_nonneg _).trans (hψU 0)
  set π' : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) with hπ'
  have hπ0 : 0 ≤ π' := by positivity
  set c := 2 * Real.pi / a with hc
  have hc0 : 0 < c := by positivity
  let I0 : E d → ℂ := fun x => ∫ ξ, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ ξ
  let I1 : E d → E d → ℂ := fun η x => ∫ ξ, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ)) * ψ (ξ + η)
  have hI1 : ∀ η x, I1 η x = Complex.exp (-(Complex.I * (⟪η, x⟫ : ℝ))) * I0 x := wave_shift ψ
  have hθi : Integrable θ ν := (integrable_const (1 : ℝ)).mono' hu.meas.aestronglyMeasurable (ae_of_all _ hu.phase)
  have hK : ∀ᵐ η ∂ν, ‖η‖ ≤ K := by
    have h8 : ∀ᵐ ξ ∂ν, ξ ∈ Metric.closedBall (0 : E d) K := mem_ae_iff.2 hu.band
    exact h8.mono fun x hx => by simpa using hx
  -- the terms, integrated over the frequencies of `u`
  let e : E d → E d → ℂ := fun ξ x => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℝ))
  have he1 : ∀ ξ x, ‖e ξ x‖ = 1 := norm_plane
  have hee : ∀ η x x' : E d, e η x * Complex.exp (-(Complex.I * (⟪η, x - x'⟫ : ℝ))) = e η x' := fun η x x' => by
    simp only [e]; rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
  let F : E d → Fin N × 𝓛 → E d → ℂ := fun y j η => ((mass 𝓛 om a j * π' : ℝ) : ℂ) * (θ η * (e η y * I1 η (y - pos 𝓛 w a j)))
  have hF : ∀ y j η, F y j η = ((mass 𝓛 om a j * π' : ℝ) : ℂ) * I0 (y - pos 𝓛 w a j) * (e η (pos 𝓛 w a j) * θ η) := fun y j η => by
    simp only [F]; rw [hI1, ← hee η y (pos 𝓛 w a j)]; ring
  have hFi : ∀ y j, Integrable (F y j) ν := fun y j => by
    exact ((integrable_wave_integrand (S := fun η => η) measurable_id.aestronglyMeasurable hθi (pos 𝓛 w a j)).const_mul _).congr (ae_of_all ν fun η => (hF y j η).symm)
  have hFint : ∀ y j, ∫ η, F y j η ∂ν = ((mass 𝓛 om a j * π' : ℝ) : ℂ) * I0 (y - pos 𝓛 w a j) * (u (pos 𝓛 w a j) : ℂ) := fun y j => by
    rw [integral_congr_ae (ae_of_all ν (hF y j)), integral_const_mul, hu.fourier]
  have hFre : ∀ y j, (∫ η, F y j η ∂ν).re = mass 𝓛 om a j * (u (pos 𝓛 w a j) * kwave ψ (y - pos 𝓛 w a j)) := fun y j => by
    rw [hFint, Complex.re_mul_ofReal, Complex.re_ofReal_mul, kwave]; ring
  -- summability
  obtain ⟨C, hC, hdec⟩ := exists_wave_decay hψ1 hψ2 (d + 1)
  obtain ⟨B, hB, hS⟩ := exists_spread (𝓛 := 𝓛) hom h1 (∑ k, ‖w k‖)
  have hS := hS w a (fun _ => 0) (fun k => Finset.single_le_sum (f := fun k => ‖w k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)) ha ha1 (fun _ => by simp [ha.le])
  simp only [add_zero] at hS
  have hm := mass_nonneg (𝓛 := 𝓛) hom ha.le
  have hFn : ∀ y j η, ‖F y j η‖ ≤ π' * C * (mass 𝓛 om a j * (1 + ‖y - pos 𝓛 w a j‖)⁻¹ ^ (d + 1)) := fun y j η => by
    have hmj := hm j
    rw [hF, norm_mul, norm_mul, norm_mul, he1, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ mass 𝓛 om a j * π' * (C * (1 + ‖y - pos 𝓛 w a j‖)⁻¹ ^ (d + 1)) * 1 := by gcongr; exacts [hdec _, hu.phase _]
      _ = _ := by ring
  have hsum : ∀ y, Summable fun j => π' * C * (mass 𝓛 om a j * (1 + ‖y - pos 𝓛 w a j‖)⁻¹ ^ (d + 1)) := fun y => (hS.weight y).1.mul_left _
  have hswap : ∀ y, HasSum (fun j => ∫ η, F y j η ∂ν) (∫ η, ∑' j, F y j η ∂ν) := fun y => by
    refine hasSum_integral_of_summable_integral_norm (hFi y) (Summable.of_nonneg_of_le (fun j => integral_nonneg fun η => norm_nonneg _) (fun j => ?_)
      ((hsum y).mul_right (ν.real univ)))
    refine (integral_mono (hFi y j).norm (integrable_const _) (hFn y j)).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  -- the inner sums, by Poisson summation
  let S : ZLattice.dual 𝓛 → E d → E d := fun n η => c • (n : E d) + η
  let A : Fin N × ZLattice.dual 𝓛 → E d → ℂ := fun p η => (om p.1 : ℂ) * (Complex.exp (-(Complex.I * (⟪c • (p.2 : E d), a • w p.1⟫ : ℝ))) * (ψ (S p.2 η) * θ η))
  have hinner : ∀ y η, ‖η‖ ≤ K → ∑' j, F y j η = ∑ p ∈ Finset.univ ×ˢ L, e (S p.2 η) y * A p η := fun y η hη => by
    have hsF : Summable fun j => F y j η := .of_norm_bounded (hsum y) fun j => hFn y j η
    rw [hsF.tsum_prod, tsum_fintype, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hP := poisson_symbol (𝓛 := 𝓛) (hψ1.comp (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun ξ : E d => ξ + η))
      (hψ2.comp_homeomorph (Homeomorph.addRight η)) ha (w k) y
    have h3 : ∑' l : 𝓛, F y (k, l) η = (om k : ℂ) * (θ η * e η y) * (((a ^ d * ZLattice.covolume 𝓛 * (2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
        ∑' l : 𝓛, ∫ ξ, Complex.exp (Complex.I * (⟪ξ, y - a • (w k + (l : E d))⟫ : ℝ)) * ψ (ξ + η)) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun l => ?_
      simp only [F, I1, mass, pos, π']; push_cast; ring
    rw [h3]
    have hP' := hP
    simp only [Function.comp_def, id] at hP'
    rw [hP', tsum_eq_sum (s := L), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp only [A, S]
      have h4 : e (c • (n : E d) + η) y = e η y * (e (c • (n : E d)) (y - a • w k) * e (c • (n : E d)) (a • w k)) := by
        simp only [e]; rw [← Complex.exp_add, ← Complex.exp_add, inner_add_left, inner_sub_right]; congr 1; push_cast; ring
      have h5 : e (c • (n : E d)) (a • w k) * Complex.exp (-(Complex.I * (⟪c • (n : E d), a • w k⟫ : ℝ))) = 1 := by
        simp only [e]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [h4]
      linear_combination (-(om k : ℂ) * θ η * e η y * e (c • (n : E d)) (y - a • w k) * ψ (c • (n : E d) + η)) * h5
    · intro n hn
      rw [hL, Set.Finite.mem_toFinset, mem_ofPred_eq, not_le] at hn
      have h6 : ψ (c • (n : E d) + η) = 0 := by
        by_contra h7
        have h8 := hψR _ h7
        have h9 : ‖c • (n : E d)‖ ≤ R₀ / a + K := by
          have := norm_sub_le (c • (n : E d) + η) η
          rw [add_sub_cancel_right] at this; linarith
        have h10 : a * ‖c • (n : E d)‖ = ‖(2 * Real.pi) • (n : E d)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc0.le, Real.norm_of_nonneg (by positivity), hc]; field_simp
        have h11 : a * (R₀ / a + K) ≤ R₀ + K := by
          rw [mul_add, mul_div_cancel₀ _ ha.ne']; nlinarith [hu.K_nonneg]
        nlinarith [mul_le_mul_of_nonneg_left h9 ha.le]
      rw [h6, mul_zero]
  -- the bands of the finitely many terms
  have hSm : ∀ n, Measurable (S n) := fun n => measurable_const.add measurable_id
  have hAn : ∀ p η, ‖A p η‖ ≤ om p.1 * U := fun p η => by
    have h3 : ‖Complex.exp (-(Complex.I * (⟪c • (p.2 : E d), a • w p.1⟫ : ℝ)))‖ = 1 := by
      have := norm_plane (-(c • (p.2 : E d))) (a • w p.1)
      rwa [inner_neg_left, Complex.ofReal_neg, mul_neg] at this
    simp only [A]
    rw [norm_mul, norm_mul, norm_mul, h3, one_mul, Complex.norm_real, Real.norm_of_nonneg (hom _)]
    have := hom p.1
    calc _ ≤ om p.1 * (U * 1) := by gcongr; exacts [hψU _, hu.phase _]
      _ = _ := by ring
  have hAi : ∀ p, Integrable (A p) ν := fun p => (integrable_const (om p.1 * U)).mono'
    (((hψ1.continuous.measurable.comp (hSm p.2)).mul hu.meas).const_mul _ |>.const_mul _).aestronglyMeasurable (ae_of_all _ (hAn p))
  have hband := hasBand_sum (K := R₀ / a) (Finset.univ ×ˢ L) (f := fun p => rwave ν (S p.2) (A p)) (m := fun p => om p.1 * U * ν.real univ)
    (fun p _ => by have := hom p.1; positivity) fun p _ => hasBand_re (hSm p.2) (hAi p) (ae_of_all _ fun η h => hψR _ fun h0 => h (by simp only [A, S] at h0 ⊢; rw [h0]; ring))
      ((integral_mono (hAi p).norm (integrable_const _) (hAn p)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))
  have hmass : ∑ p ∈ Finset.univ ×ˢ L, om p.1 * U * ν.real univ ≤ (L.card + 1) * U * ν.real univ := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, h1]
    have : 0 ≤ U * ν.real univ := by positivity
    nlinarith
  have hfun : (fun y => ∑' j, mass 𝓛 om a j * (u (pos 𝓛 w a j) * kwave ψ (y - pos 𝓛 w a j))) = fun y => ∑ p ∈ Finset.univ ×ˢ L, rwave ν (S p.2) (A p) y := by
    funext y
    have h3 := (Complex.reCLM.hasSum (hswap y)).tsum_eq
    simp only [Complex.reCLM_apply, hFre] at h3
    rw [h3, integral_congr_ae (hK.mono fun η hη => hinner y η hη), integral_finsetSum _ fun p _ => integrable_wave_integrand (hSm p.2).aestronglyMeasurable (hAi p) y,
      Complex.re_sum]
    rfl
  rw [hfun]
  exact hband.mono le_rfl hmass
end SGF.Cut

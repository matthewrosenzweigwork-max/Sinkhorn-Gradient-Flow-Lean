module
public import SinkhornGradientFlow.Defs.Shared
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import SinkhornGradientFlow.Independent.TrigPerturbation

/-! # The first displacement of the nodes is necessary

Manuscript, lines 6275–6289: the Laplacian of an interpolant has weighted sum zero over the nodes of the cubature, so its Hessian is not negative
definite at all nodes, and the sum of the coefficients grows at least like `1/t`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.TwoFactor
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
theorem laplacian_tpoly {κ : Type*} [Fintype κ] (l : κ → V) (p : κ → ℝ × ℝ) :
    Laplacian.laplacian (Trig.tpoly l p) = Trig.tpoly l fun k => (-‖l k‖ ^ 2 * (p k).1, -‖l k‖ ^ 2 * (p k).2) := by
  funext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [Trig.iteratedFDeriv_two_tpoly, Trig.tpoly]
  rw [Finset.sum_neg_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, (stdOrthonormalBasis ℝ V).sum_sq_inner_left (l k)]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- the real form of a trigonometric polynomial, on the subtype of its frequencies -/
theorem exists_real_form {𝓛 : Submodule ℤ V} {n₀ S : ℝ} {P : V → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) :
    ∃ (F : Finset V) (c : V → ℂ), (∀ l ∈ F, l ∈ frequencies 𝓛 ∧ ‖l‖ ^ 2 ≤ n₀) ∧ ∑ l ∈ F, ‖c l‖ ≤ S ∧
      P = Trig.tpoly (fun l : F => (l : V)) fun l => ((c l).re, -(c l).im) := by
  obtain ⟨F, c, h1, h2, h3⟩ := hP
  refine ⟨F, c, h1, h2, funext fun w => ?_⟩
  rw [← Complex.ofReal_re (P w), h3, Complex.re_sum, Trig.tpoly, ← Finset.sum_coe_sort F fun l => (c l * Complex.exp (Complex.I * (⟪l, w⟫ : ℝ))).re]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm Complex.I, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- the derivative bounds of a trigonometric polynomial used in l. 6287–6288 -/
theorem trigPoly_third {𝓛 : Submodule ℤ V} {n₀ S : ℝ} {P : V → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) (hn : 0 ≤ n₀) (y : V) :
    ‖gradient (Laplacian.laplacian P) y‖ ≤ n₀ ^ (3 / 2 : ℝ) * S := by
  obtain ⟨F, c, h1, h2, rfl⟩ := exists_real_form hP
  rw [laplacian_tpoly, gradient, LinearIsometryEquiv.norm_map, (Trig.hasFDerivAt_tpoly _ _ y).fderiv, Trig.dpoly]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity)))
  rw [Finset.mul_sum, ← Finset.sum_coe_sort F]
  refine Finset.sum_le_sum fun l _ => ?_
  set θ := ⟪(l : V), y⟫
  have hl : ‖(l : V)‖ ≤ √n₀ := Real.le_sqrt_of_sq_le (h1 l l.2).2
  have e : n₀ ^ (3 / 2 : ℝ) = √n₀ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  have a : |(c l).re * Real.sin θ + (c l).im * Real.cos θ| ≤ ‖c l‖ := by
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg ((c l).re * Real.cos θ - (c l).im * Real.sin θ), Real.sin_sq_add_cos_sq θ]
  have b : -(-‖(l : V)‖ ^ 2 * (c l).re) * Real.sin θ + -‖(l : V)‖ ^ 2 * -(c l).im * Real.cos θ =
      ‖(l : V)‖ ^ 2 * ((c l).re * Real.sin θ + (c l).im * Real.cos θ) := by ring
  rw [norm_smul, innerSL_apply_norm, e]
  simp only
  rw [b, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖(l : V)‖ ^ 2)]
  calc _ = ‖(l : V)‖ ^ 3 * |(c l).re * Real.sin θ + (c l).im * Real.cos θ| := by ring
    _ ≤ _ := by gcongr

/-- **l. 6275–6281**: a cubature with `n₀ < M` integrates `ΔP` exactly, so the Hessian is not negative definite at all nodes -/
theorem cubature_laplacian {𝓛 : Submodule ℤ V} {M n₀ S : ℝ} {N : ℕ} {w : Fin N → V} {om : Fin N → ℝ} (h : IsCubature 𝓛 M w om) (hM : n₀ < M)
    {P : V → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) :
    ∑ i, om i * Laplacian.laplacian P (w i) = 0 ∧
      (0 < Module.finrank ℝ V → ¬ ∀ i, ∀ v : V, v ≠ 0 → iteratedFDeriv ℝ 2 P (w i) ![v, v] < 0) := by
  have key : ∑ i, om i * Laplacian.laplacian P (w i) = 0 := by
    obtain ⟨F, c, h1, -, rfl⟩ := exists_real_form hP
    simp only [laplacian_tpoly, Trig.tpoly, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : V) = 0
    · simp [hl]
    have hc := h.cancel l (h1 l l.2).1 hl ((h1 l l.2).2.trans_lt hM)
    have re := congrArg Complex.re hc
    have im := congrArg Complex.im hc
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.zero_re, Complex.zero_im] at re im
    calc _ = -‖(l : V)‖ ^ 2 * (c l).re * ∑ i, om i * Real.cos ⟪(l : V), w i⟫ + ‖(l : V)‖ ^ 2 * (c l).im * ∑ i, om i * Real.sin ⟪(l : V), w i⟫ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [re, im]; ring
  refine ⟨key, fun hd hneg => ?_⟩
  have hN : (Finset.univ : Finset (Fin N)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have := h.sum_one
    rw [h0, Finset.sum_empty] at this
    exact zero_ne_one this
  have hb : (Finset.univ : Finset (Fin (Module.finrank ℝ V))).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine absurd key (ne_of_lt (Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (h.pos i) ?_) hN))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_neg (fun j _ => hneg i _ ((stdOrthonormalBasis ℝ V).orthonormal.ne_zero j)) hb

/-- **l. 6283–6289**: the four members of the chain -/
theorem coefficient_growth {𝓛 : Submodule ℤ V} {M n₀ S c C t : ℝ} {N : ℕ} {w w' : Fin N → V} {om : Fin N → ℝ} (h : IsCubature 𝓛 M w om) (hM : n₀ < M)
    (hn : 0 ≤ n₀) {P : V → ℝ} (hP : IsTrigPoly 𝓛 n₀ S P) (hw : ∀ i, ‖w' i - w i‖ ≤ C * t)
    (hneg : ∀ i v, iteratedFDeriv ℝ 2 P (w' i) ![v, v] ≤ -c * ‖v‖ ^ 2) :
    Module.finrank ℝ V * c ≤ -∑ i, om i * Laplacian.laplacian P (w' i) ∧
      -∑ i, om i * Laplacian.laplacian P (w' i) =
        ∑ i, om i * (Laplacian.laplacian P (w i) - Laplacian.laplacian P (w' i)) ∧
      ∑ i, om i * (Laplacian.laplacian P (w i) - Laplacian.laplacian P (w' i)) ≤
        C * t * ⨆ y, ‖gradient (Laplacian.laplacian P) y‖ ∧
      C * t * ⨆ y, ‖gradient (Laplacian.laplacian P) y‖ ≤ C * t * (n₀ ^ (3 / 2 : ℝ) * S) := by
  have third := trigPoly_third hP hn
  have bdd : BddAbove (range fun y => ‖gradient (Laplacian.laplacian P) y‖) := ⟨_, forall_mem_range.2 third⟩
  have hct : 0 ≤ C * t := by
    have hN : Nonempty (Fin N) := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      have := h.sum_one
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
    exact (norm_nonneg _).trans (hw hN.some)
  have dif : Differentiable ℝ (Laplacian.laplacian P) := by
    obtain ⟨F, c, -, -, rfl⟩ := exists_real_form hP
    rw [laplacian_tpoly]
    exact fun y => (Trig.hasFDerivAt_tpoly _ _ y).differentiableAt
  refine ⟨?_, ?_, ?_, mul_le_mul_of_nonneg_left (ciSup_le third) hct⟩
  · have a : ∀ i, Laplacian.laplacian P (w' i) ≤ -(Module.finrank ℝ V * c) := fun i => by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      refine (Finset.sum_le_sum fun j _ => hneg i (stdOrthonormalBasis ℝ V j)).trans_eq ?_
      simp
    rw [← Finset.sum_neg_distrib]
    calc (Module.finrank ℝ V : ℝ) * c = ∑ i, om i * (Module.finrank ℝ V * c) := by rw [← Finset.sum_mul, h.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (a i) (h.pos i).le]
  · simp only [mul_sub, Finset.sum_sub_distrib]
    rw [(cubature_laplacian h hM hP).1, zero_sub]
  · calc _ ≤ ∑ i, om i * (C * t * ⨆ y, ‖gradient (Laplacian.laplacian P) y‖) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.pos i).le
      _ = _ := by rw [← Finset.sum_mul, h.sum_one, one_mul]
    have m := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Laplacian.laplacian P) (s := univ) (C := ⨆ y, ‖gradient (Laplacian.laplacian P) y‖)
      (x := w' i) (y := w i) (fun y _ => dif y) (fun y _ => (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ V).symm _).symm.trans_le (le_ciSup bdd y))
      convex_univ (mem_univ _) (mem_univ _)
    refine (le_abs_self _).trans (m.trans ?_)
    rw [mul_comm, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hw i) (Real.iSup_nonneg fun _ => norm_nonneg _)

end SGF.TwoFactor

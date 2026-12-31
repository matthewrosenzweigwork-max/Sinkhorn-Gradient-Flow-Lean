module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the symmetric self scalings

`s_i(t) Σ_j s_j(t) e^{t x_i·x_j} = a_i`, smooth in `t` near `0`, even under `x ↦ -x`, unique among positive
solutions. -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- `G_t(y) = Σ_j s_j(t) e^{t y·x_j}` -/
def Gs (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (t : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j, s t j * Real.exp (t * ⟪y, x j⟫)

/-- uniqueness of the positive symmetric scaling of a positive symmetric kernel with total mass one -/
lemma scaling_unique (K : Fin n → Fin n → ℝ) (hK : ∀ i j, 0 < K i j) (a u v : Fin n → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (eu : ∀ i, u i * ∑ j, K i j * u j = a i) (ev : ∀ i, v i * ∑ j, K i j * v j = a i) : u = v := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact funext fun i => (h.false i).elim
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v i / u i) Finset.univ_nonempty
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => v i / u i) Finset.univ_nonempty
  set M := v i / u i with hM
  set m := v k / u k with hm
  have vM : ∀ j, v j ≤ M * u j := fun j => (div_le_iff₀ (hu j)).1 (hi j (Finset.mem_univ _))
  have mv : ∀ j, m * u j ≤ v j := fun j => (le_div_iff₀ (hu j)).1 (hk j (Finset.mem_univ _))
  have m0 : 0 < m := div_pos (hv k) (hu k)
  have M0 : 0 < M := div_pos (hv i) (hu i)
  have S : ∀ l, 0 < ∑ j, K l j * u j := fun l =>
    Finset.sum_pos (fun j _ => mul_pos (hK _ _) (hu _)) Finset.univ_nonempty
  have vi : v i = M * u i := by rw [hM, div_mul_cancel₀ _ (hu i).ne']
  have vk : v k = m * u k := by rw [hm, div_mul_cancel₀ _ (hu k).ne']
  have low : ∀ l, m * ∑ j, K l j * u j ≤ ∑ j, K l j * v j := fun l => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (mv j) (hK l j).le
    linarith
  have high : ∀ l, ∑ j, K l j * v j ≤ M * ∑ j, K l j * u j := fun l => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (vM j) (hK l j).le
    linarith
  have h1 : M * m ≤ 1 := by
    have e := (ev i).trans (eu i).symm
    rw [vi, mul_assoc, mul_left_comm] at e
    have : (u i * ∑ j, K i j * u j) * (M * m) ≤ (u i * ∑ j, K i j * u j) * 1 := by
      have := mul_le_mul_of_nonneg_left (low i) (mul_pos M0 (hu i)).le
      nlinarith
    exact le_of_mul_le_mul_left this (mul_pos (hu i) (S i))
  have h2 : 1 ≤ m * M := by
    have e := (ev k).trans (eu k).symm
    rw [vk] at e
    have : (u k * ∑ j, K k j * u j) * 1 ≤ (u k * ∑ j, K k j * u j) * (m * M) := by
      have := mul_le_mul_of_nonneg_left (high k) (mul_pos m0 (hu k)).le
      nlinarith
    exact le_of_mul_le_mul_left this (mul_pos (hu k) (S k))
  have mM : m * M = 1 := le_antisymm (by linarith [mul_comm m M]) h2
  -- equality at the maximum forces every ratio to be minimal
  have eq : ∑ j, K i j * v j = m * ∑ j, K i j * u j := by
    have e := (ev i).trans (eu i).symm
    rw [vi] at e
    have e' : M * ∑ j, K i j * v j = ∑ j, K i j * u j :=
      mul_left_cancel₀ (hu i).ne' (by linear_combination e)
    refine mul_left_cancel₀ M0.ne' ?_
    rw [e', ← mul_assoc, mul_comm M, mM, one_mul]
  have all : ∀ j, v j = m * u j := by
    intro j
    have z : ∑ j, K i j * (v j - m * u j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [eq, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hK i j).le (sub_nonneg.2 (mv j))).1 z j (Finset.mem_univ _)
    have := (mul_eq_zero.1 this).resolve_left (hK i j).ne'
    linarith
  have m1 : m = 1 := by
    have Mm : M = m := by rw [hM, all i, mul_div_cancel_right₀ _ (hu i).ne']
    rw [Mm] at mM
    nlinarith
  exact funext fun j => by rw [all j, m1, one_mul]

section ift

variable (x : Fin n → EuclideanSpace ℝ ι) (a : Fin n → ℝ)

/-- the scaling equations -/
def eqs (p : ℝ × (Fin n → ℝ)) : Fin n → ℝ :=
  fun i => p.2 i * (∑ j, p.2 j * Real.exp (p.1 * ⟪x i, x j⟫)) - a i

lemma contDiff_eqs : ContDiff ℝ ∞ (eqs x a) := by
  unfold eqs; rw [contDiff_pi]; intro i; fun_prop

/-- the Jacobian in the scaling -/
def jac (t : ℝ) (u : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    u i • (∑ j, Real.exp (t * ⟪x i, x j⟫) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)
      + (∑ j, u j * Real.exp (t * ⟪x i, x j⟫)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

lemma jac_apply (t : ℝ) (u h : Fin n → ℝ) (i : Fin n) : jac x t u h i =
    u i * (∑ j, Real.exp (t * ⟪x i, x j⟫) * h j) + (∑ j, u j * Real.exp (t * ⟪x i, x j⟫)) * h i := by
  simp [jac]

lemma fderiv_eqs_inr (p : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (eqs x a) p ∘L .inr ℝ ℝ (Fin n → ℝ) = jac x p.1 p.2 := by
  have h1 : HasFDerivAt (fun u : Fin n → ℝ => eqs x a (p.1, u))
      (fderiv ℝ (eqs x a) p ∘L .inr ℝ ℝ (Fin n → ℝ)) p.2 := by
    have := ((contDiff_eqs x a).differentiable (by simp) p).hasFDerivAt
    exact HasFDerivAt.comp p.2 (f := fun u => (p.1, u)) this (hasFDerivAt_prodMk_right p.1 p.2)
  refine h1.unique ?_
  rw [hasFDerivAt_pi']
  intro i
  have pj : ∀ j, HasFDerivAt (fun u : Fin n → ℝ => u j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) p.2 := fun j => hasFDerivAt_apply j p.2
  have s : HasFDerivAt (fun u : Fin n → ℝ => ∑ j, u j * Real.exp (p.1 * ⟪x i, x j⟫))
      (∑ j, Real.exp (p.1 * ⟪x i, x j⟫) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) p.2 :=
    HasFDerivAt.fun_sum fun j _ => (pj j).mul_const _
  have := ((pj i).mul s).sub_const (a i)
  refine this.congr_fderiv ?_
  ext h
  simp [jac_apply, Finset.mul_sum, Finset.sum_mul]

lemma det_jac_zero (hs : ∑ i, a i = 1) : (jac x 0 a).det ≠ 0 := by
  change LinearMap.det (jac x 0 a : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≠ 0
  refine (LinearMap.isUnit_iff_isUnit_det _).1 ?_ |>.ne_zero
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro h e
  have e' : ∀ i, a i * (∑ j, h j) + h i = 0 := fun i => by
    have := congrFun e i
    simpa [jac_apply, hs] using this
  have S : ∑ j, h j = 0 := by
    have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => e' i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, Finset.sum_const_zero] at this
    linarith
  funext i
  have := e' i
  rw [S] at this
  simpa using this

/-- **the self scalings** near `t = 0` -/
theorem exists_scaling (ha : ∀ i, 0 < a i) (hs : ∑ i, a i = 1) :
    ∃ τ > 0, ∃ s : ℝ → Fin n → ℝ, ContDiffOn ℝ ∞ s (Ioo (-τ) τ) ∧ s 0 = a ∧
      ∀ t ∈ Ioo (-τ) τ, (∀ i, 0 < s t i) ∧ ∀ i, s t i * Gs s x t (x i) = a i := by
  have inv : ∀ p : ℝ × (Fin n → ℝ), (jac x p.1 p.2).det ≠ 0 →
      (fderiv ℝ (eqs x a) p ∘L .inr ℝ ℝ (Fin n → ℝ)).IsInvertible := by
    intro p h
    rw [fderiv_eqs_inr x a]
    exact ⟨(jac x p.1 p.2).toContinuousLinearEquivOfDetNeZero h, rfl⟩
  have cd : ∀ p, ContDiffAt ℝ ∞ (eqs x a) p := fun p => (contDiff_eqs x a).contDiffAt
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have i0 := inv (0, a) (det_jac_zero x a hs)
  have z0 : eqs x a (0, a) = 0 := by
    funext i; simp [eqs, hs]
  set φ := (cd (0, a)).implicitFunction pn i0 with hφ
  have φ0 : φ 0 = a := (cd (0, a)).implicitFunction_apply_self pn i0
  have sol : ∀ᶠ t in 𝓝 (0 : ℝ), eqs x a (t, φ t) = 0 := by
    have := (cd (0, a)).eventually_apply_implicitFunction pn i0
    rwa [z0] at this
  have φ1 : ContDiffAt ℝ 1 φ 0 :=
    ((cd (0, a)).contDiffAt_implicitFunction pn i0).of_le (by exact_mod_cast le_top)
  have cont : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt φ t :=
    (φ1.eventually (by simp)).mono fun t h => h.continuousAt
  have pos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < φ t i := by
    rw [eventually_all]
    intro i
    have : ContinuousAt (fun t => φ t i) 0 := (continuousAt_apply i _).comp φ1.continuousAt
    exact this.eventually_const_lt (by show 0 < φ 0 i; rw [φ0]; exact ha i)
  have det : ∀ᶠ t in 𝓝 (0 : ℝ), (jac x t (φ t)).det ≠ 0 := by
    have c : Continuous fun p : ℝ × (Fin n → ℝ) => jac x p.1 p.2 := by
      have : (fun p : ℝ × (Fin n → ℝ) => jac x p.1 p.2)
          = fun p => fderiv ℝ (eqs x a) p ∘L .inr ℝ ℝ (Fin n → ℝ) :=
        funext fun p => (fderiv_eqs_inr x a p).symm
      rw [this]
      exact ((contDiff_eqs x a).continuous_fderiv (by simp)).clm_comp continuous_const
    have : ContinuousAt (fun t => (jac x t (φ t)).det) 0 :=
      (ContinuousLinearMap.continuous_det.comp c).continuousAt.comp
        (continuousAt_id.prodMk φ1.continuousAt)
    exact this.eventually_ne (by rw [φ0]; exact det_jac_zero x a hs)
  obtain ⟨τ, τ0, H⟩ := Metric.eventually_nhds_iff_ball.1 (sol.and (cont.and (pos.and det)))
  have mem : ∀ t ∈ Ioo (-τ) τ, t ∈ Metric.ball (0 : ℝ) τ := fun t ht => by
    rw [Real.ball_eq_Ioo]; simpa using ht
  refine ⟨τ, τ0, φ, fun t ht => ?_, φ0, fun t ht => ?_⟩
  · obtain ⟨et, ct, -, dt⟩ := H t (mem t ht)
    have it := inv (t, φ t) dt
    set ψ := (cd (t, φ t)).implicitFunction pn it with hψ
    have ψc : ContDiffAt ℝ ∞ ψ t := (cd (t, φ t)).contDiffAt_implicitFunction pn it
    have un := (cd (t, φ t)).eventually_apply_eq_iff_implicitFunction pn it
    have tend : Tendsto (fun t' => (t', φ t')) (𝓝 t) (𝓝 (t, φ t)) := (continuousAt_id.prodMk ct)
    have same : φ =ᶠ[𝓝 t] ψ := by
      have e2 : ∀ᶠ t' in 𝓝 t, eqs x a (t', φ t') = 0 := by
        have : ∀ᶠ t' in 𝓝 t, t' ∈ Metric.ball (0 : ℝ) τ := Metric.isOpen_ball.mem_nhds (mem t ht)
        exact this.mono fun t' h => (H t' h).1
      filter_upwards [tend.eventually un, e2] with t' h1 h2
      exact (h1.1 (h2.trans et.symm)).symm
    exact (ψc.congr_of_eventuallyEq same).contDiffWithinAt
  · obtain ⟨et, -, pt, -⟩ := H t (mem t ht)
    refine ⟨pt, fun i => ?_⟩
    have := congrFun et i
    simp only [eqs, Pi.zero_apply, sub_eq_zero] at this
    exact this

/-- the scalings are even under a symmetry of the array -/
lemma scaling_even (σ : Equiv.Perm (Fin n)) (hx : ∀ i, x (σ i) = -x i)
    (hσ : ∀ i, a (σ i) = a i) {s : ℝ → Fin n → ℝ} {t : ℝ} (pos : ∀ i, 0 < s t i)
    (eq : ∀ i, s t i * Gs s x t (x i) = a i) (i : Fin n) : s t (σ i) = s t i := by
  have E : ∀ i, s t i * ∑ j, Real.exp (t * ⟪x i, x j⟫) * s t j = a i := fun i => by
    rw [← eq i, Gs]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  have E' : ∀ i, s t (σ i) * ∑ j, Real.exp (t * ⟪x i, x j⟫) * s t (σ j) = a i := fun i => by
    rw [← hσ i, ← E (σ i), ← Equiv.sum_comp σ fun j => Real.exp (t * ⟪x (σ i), x j⟫) * s t j]
    simp only [hx, inner_neg_left, inner_neg_right, neg_neg]
  exact congrFun (scaling_unique (fun i j => Real.exp (t * ⟪x i, x j⟫)) (fun _ _ => Real.exp_pos _) a
    (fun i => s t (σ i)) (s t) (fun _ => pos _) pos E' E) i

end ift

end SGF.CodeArr

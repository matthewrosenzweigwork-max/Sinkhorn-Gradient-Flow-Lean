module

public import SinkhornGradientFlow.Independent.ArrayScaling
public import SinkhornGradientFlow.Independent.ArrayExpBound
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the self-scaled kernel

`K_t(z,y) = e^{t z·y}/G_t(y)` and the integrals `F_h(t,z) = ∫ K_t(z,y) h(y) dγ(y)`, smooth in `(t,z)`, with
their first two derivatives in `z`. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ}

local notation "B" => EuclideanSpace ℝ ι

/-- every exponential of the norm is integrable for the standard Gaussian -/
lemma integrable_exp_norm (c : ℝ) : Integrable (fun y : B => Real.exp (c * ‖y‖)) (stdGaussian B) := by
  obtain ⟨C, C0, h⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian B)
  refine (h.const_mul (Real.exp (c ^ 2 / (4 * C)))).mono' (by fun_prop) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have k : 0 ≤ C * (‖y‖ - c / (2 * C)) ^ 2 := by positivity
  have e : C * (‖y‖ - c / (2 * C)) ^ 2 = C * ‖y‖ ^ 2 - c * ‖y‖ + c ^ 2 / (4 * C) := by
    field_simp; ring
  linarith

/-- measurable with `|h y| ≤ H e^{d‖y‖}` -/
def ExpLe (h : B → ℝ) : Prop := Measurable h ∧ ∃ H d : ℝ, ∀ y, |h y| ≤ H * Real.exp (d * ‖y‖)

lemma ExpLe.of_bounded {h : B → ℝ} (m : Measurable h) {H : ℝ} (b : ∀ y, |h y| ≤ H) : ExpLe h :=
  ⟨m, H, 0, fun y => by simpa using b y⟩

lemma ExpLe.mul {h k : B → ℝ} (hh : ExpLe h) (hk : ExpLe k) : ExpLe fun y => h y * k y := by
  obtain ⟨m1, H, d, h1⟩ := hh
  obtain ⟨m2, K, e, h2⟩ := hk
  refine ⟨m1.mul m2, H * K, d + e, fun y => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, show H * K * (Real.exp (d * ‖y‖) * Real.exp (e * ‖y‖))
    = (H * Real.exp (d * ‖y‖)) * (K * Real.exp (e * ‖y‖)) by ring]
  exact mul_le_mul (h1 y) (h2 y) (abs_nonneg _) ((abs_nonneg _).trans (h1 y))

lemma expLe_inner (u : B) : ExpLe fun y : B => ⟪u, y⟫ := by
  refine ⟨by fun_prop, ‖u‖, 1, fun y => ?_⟩
  refine (abs_real_inner_le_norm u y).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [one_mul]; linarith [Real.add_one_le_exp ‖y‖]

lemma expLe_const (c : ℝ) : ExpLe fun _ : B => c := .of_bounded measurable_const fun _ => le_rfl

lemma ExpLe.integrable {h : B → ℝ} (hh : ExpLe h) : Integrable h (stdGaussian B) := by
  obtain ⟨m, H, d, b⟩ := hh
  exact ((integrable_exp_norm d).const_mul H).mono' m.aestronglyMeasurable (.of_forall b)

/-- the standing data: scalings smooth and positive near `0` -/
structure Scal (s : ℝ → Fin n → ℝ) (τ : ℝ) : Prop where
  τpos : 0 < τ
  smooth : ContDiffOn ℝ ∞ s (Ioo (-τ) τ)
  pos : ∀ t ∈ Ioo (-τ) τ, ∀ i, 0 < s t i
  ne : Nonempty (Fin n)

variable {s : ℝ → Fin n → ℝ} {x : Fin n → EuclideanSpace ℝ ι} {τ : ℝ}

lemma Scal.Gs_pos (S : Scal s τ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) (y : B) : 0 < Gs s x t y :=
  have := S.ne
  Finset.sum_pos (fun _ _ => mul_pos (S.pos t ht _) (Real.exp_pos _)) Finset.univ_nonempty

/-- `K_t(z,y)` -/
def ker (s : ℝ → Fin n → ℝ) (x : Fin n → B) (p : ℝ × B) (y : B) : ℝ :=
  Real.exp (p.1 * ⟪p.2, y⟫) * (Gs s x p.1 y)⁻¹

/-- `F_h(t,z)` -/
def Fh (s : ℝ → Fin n → ℝ) (x : Fin n → B) (h : B → ℝ) (p : ℝ × B) : ℝ :=
  ∫ y, ker s x p y * h y ∂(stdGaussian B)

/-- parameter boxes -/
def box (τ' R : ℝ) : Set (ℝ × B) := Ioo (-τ') τ' ×ˢ Metric.ball 0 R

lemma isOpen_box (τ' R : ℝ) : IsOpen (box (ι := ι) τ' R) := isOpen_Ioo.prod Metric.isOpen_ball

lemma clm_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (a : P →L[ℝ] ℝ) (p : P) (M : ℝ)
    (h0 : |a p| ≤ M) (h1 : ‖a‖ ≤ M) (k : ℕ) : ‖iteratedFDeriv ℝ k a p‖ ≤ M := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans h1
  match k with
  | 0 => rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  | 1 =>
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, a.fderiv]; exact h1
  | k + 2 =>
    rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (a : P → ℝ) = fun _ => a := funext fun q => a.fderiv
    rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simpa using M0

lemma exb_ker (S : Scal s τ) {τ' R : ℝ} (τ'0 : 0 < τ') (τ'τ : τ' < τ) (R0 : 0 < R) :
    Exb (box (ι := ι) τ' R) (ker s x) := by
  have := S.ne
  have hU := isOpen_box (ι := ι) τ' R
  set X := ∑ j, ‖x j‖ with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have xX : ∀ j, ‖x j‖ ≤ X := fun j => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  set A := 2 * (τ' + 1) * (R + X + 1) with hA
  have A0 : 0 ≤ A := by positivity
  have mt : ∀ p ∈ box (ι := ι) τ' R, |p.1| ≤ τ' := fun p hp =>
    (abs_lt.2 ⟨hp.1.1, hp.1.2⟩).le
  have mz : ∀ p ∈ box (ι := ι) τ' R, ‖p.2‖ ≤ R := fun p hp => (mem_ball_zero_iff.1 hp.2).le
  -- the two kinds of exponent
  have e1 : Exb (box (ι := ι) τ' R) fun p y => Real.exp (p.1 * ⟪p.2, y⟫) := by
    refine Exb.exp hU (by exact (contDiff_fst.fst.mul (contDiff_fst.snd.inner ℝ contDiff_snd)).contDiffOn)
      A A0 (fun y p hp => ?_) (fun y p hp i hi => ?_)
    · have h1 : |⟪p.2, y⟫| ≤ R * ‖y‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (mz p hp) (norm_nonneg _))
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul (mt p hp) h1 (abs_nonneg _) τ'0.le).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hA]; nlinarith
    · set a : ℝ × B →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ B with ha
      set b : ℝ × B →L[ℝ] ℝ := (innerSL ℝ y).comp (ContinuousLinearMap.snd ℝ ℝ B) with hb
      have ab : (fun p : ℝ × B => p.1 * ⟪p.2, y⟫) = fun p => a p * b p := by
        funext q; simp [ha, hb, real_inner_comm]
      have an : ∀ k, ‖iteratedFDeriv ℝ k a p‖ ≤ τ' + 1 := fun k => by
        refine clm_bound a p _ ?_ ?_ k
        · simpa [ha] using (mt p hp).trans (by linarith)
        · exact (ContinuousLinearMap.norm_fst_le ℝ ℝ B).trans (by linarith)
      have bn : ∀ k, ‖iteratedFDeriv ℝ k b p‖ ≤ (R + 1) * ‖y‖ := fun k => by
        refine clm_bound b p _ ?_ ?_ k
        · have : b p = ⟪y, p.2⟫ := by simp [hb]
          rw [this]
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [mz p hp]) (norm_nonneg _)
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [innerSL_apply_norm]
          refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ B) (norm_nonneg _)).trans ?_
          rw [mul_one]
          exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
      rw [iteratedFDerivWithin_of_isOpen i hU hp, ab]
      refine (norm_iteratedFDeriv_mul_le (N := ∞) a.contDiff b.contDiff p (le_nat i)).trans ?_
      have : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k a p‖
          * ‖iteratedFDeriv ℝ (i - k) b p‖ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ)
            * ((τ' + 1) * ((R + 1) * ‖y‖)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (an k) (bn _) (norm_nonneg _) (by positivity))
          (Nat.cast_nonneg _)
      refine this.trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      have h2 : (τ' + 1) * ((R + 1) * ‖y‖) ≤ ((τ' + 1) * (R + X + 1) * (1 + ‖y‖)) ^ i := by
        refine le_trans ?_ (le_self_pow₀ ?_ (by omega))
        · rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (norm_nonneg _)
            (by positivity)) (by positivity)
        · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
            (by linarith [norm_nonneg y])
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
      rw [← mul_pow, ← mul_pow, hA]; congr 1; ring
  have e2 : ∀ j, Exb (box (ι := ι) τ' R) fun p y => Real.exp (p.1 * ⟪y, x j⟫) := by
    intro j
    refine Exb.exp hU (by exact (contDiff_fst.fst.mul (contDiff_snd.inner ℝ contDiff_const)).contDiffOn)
      A A0 (fun y p hp => ?_) (fun y p hp i hi => ?_)
    · have h1 : |⟪y, x j⟫| ≤ X * ‖y‖ := by
        rw [mul_comm]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (xX j) (norm_nonneg _))
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul (mt p hp) h1 (abs_nonneg _) τ'0.le).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hA]; nlinarith
    · set a : ℝ × B →L[ℝ] ℝ := ⟪y, x j⟫ • ContinuousLinearMap.fst ℝ ℝ B with ha
      have ab : (fun p : ℝ × B => p.1 * ⟪y, x j⟫) = a := by
        funext q; simp [ha, mul_comm]
      have h1 : |⟪y, x j⟫| ≤ X * ‖y‖ := by
        rw [mul_comm]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (xX j) (norm_nonneg _))
      rw [iteratedFDerivWithin_of_isOpen i hU hp, ab]
      refine clm_bound a p _ ?_ ?_ i <;>
        refine le_trans ?_ (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by rw [hA]; nlinarith)
          (by linarith [norm_nonneg y])) (by omega))
      · have : |a p| = |p.1| * |⟪y, x j⟫| := by
          simp [ha, abs_mul, mul_comm]
        rw [this]
        refine (mul_le_mul (mt p hp) h1 (abs_nonneg _) τ'0.le).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul (by rw [hA]; nlinarith) (by linarith) (norm_nonneg _) A0
      · rw [ha]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_eq_abs]
        refine (mul_le_mul h1 (ContinuousLinearMap.norm_fst_le ℝ ℝ B) (norm_nonneg _)
          (by positivity)).trans ?_
        rw [mul_one]
        exact mul_le_mul (by rw [hA]; nlinarith) (by linarith) (norm_nonneg _) A0
  have cl : closure (box (ι := ι) τ' R) ⊆ Icc (-τ') τ' ×ˢ Metric.closedBall 0 R :=
    closure_minimal (prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
      (isClosed_Icc.prod Metric.isClosed_closedBall)
  have cpt : IsCompact (closure (box (ι := ι) τ' R)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure cl
  have Iτ : Icc (-τ') τ' ⊆ Ioo (-τ) τ := Icc_subset_Ioo (by linarith) τ'τ
  have sj : ∀ j, Exb (box (ι := ι) τ' R) fun p (_ : B) => s p.1 j := by
    intro j
    refine Exb.of_param (V := Ioo (-τ) τ ×ˢ univ) hU (isOpen_Ioo.prod isOpen_univ) ?_ cpt
      (cl.trans fun p hp => ⟨Iτ hp.1, mem_univ _⟩)
    exact ((contDiffOn_pi.1 S.smooth) j).comp contDiffOn_fst fun p hp => hp.1
  have G : Exb (box (ι := ι) τ' R) fun p y => Gs s x p.1 y :=
    Exb.sum hU.uniqueDiffOn Finset.univ fun j _ => (sj j).mul hU.uniqueDiffOn (e2 j)
  -- uniform lower bound of the scalings
  have low : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ t ∈ Icc (-τ') τ', ∀ j, m ≤ s t j := by
    have : ∀ j, ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (-τ') τ', m ≤ s t j := fun j => by
      obtain ⟨t0, ht0, mi⟩ := isCompact_Icc.exists_isMinOn (s := Icc (-τ') τ')
        (nonempty_Icc.2 (by linarith)) (((contDiffOn_pi.1 S.smooth) j).continuousOn.mono Iτ)
      exact ⟨s t0 j, S.pos t0 (Iτ ht0) j, fun t ht => mi ht⟩
    choose m m0 hm using this
    obtain ⟨j0, -, hj⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
    exact ⟨min (m j0) 1, lt_min (m0 _) one_pos, min_le_right _ _, fun t ht j =>
      (min_le_left _ _).trans ((hj j (Finset.mem_univ _)).trans (hm j t ht))⟩
  obtain ⟨m, m0, m1, hm⟩ := low
  have Gi := Exb.inv hU G m (τ' * X) m0 m1 (mul_nonneg τ'0.le X0) (fun y p hp => by
    obtain ⟨j⟩ := S.ne
    have tI : p.1 ∈ Icc (-τ') τ' := Ioo_subset_Icc_self hp.1
    have h1 : m * Real.exp (-(τ' * X * ‖y‖)) ≤ s p.1 j * Real.exp (p.1 * ⟪y, x j⟫) := by
      refine mul_le_mul (hm _ tI j) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (S.pos _ (Iτ tI) j).le
      have : |p.1 * ⟪y, x j⟫| ≤ τ' * X * ‖y‖ := by
        rw [abs_mul, mul_assoc]
        refine mul_le_mul (mt p hp) ?_ (abs_nonneg _) τ'0.le
        rw [mul_comm]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (xX j) (norm_nonneg _))
      exact (abs_le.1 this).1
    exact h1.trans (Finset.single_le_sum (f := fun j => s p.1 j * Real.exp (p.1 * ⟪y, x j⟫))
      (fun k _ => (mul_pos (S.pos _ (Iτ tI) k) (Real.exp_pos _)).le) (Finset.mem_univ j)))
  exact e1.mul hU.uniqueDiffOn Gi

/-- the open parameter domain -/
def dom (τ : ℝ) : Set (ℝ × B) := Ioo (-τ) τ ×ˢ univ

lemma isOpen_dom (τ : ℝ) : IsOpen (dom (ι := ι) τ) := isOpen_Ioo.prod isOpen_univ

lemma exists_box {τ : ℝ} {p : ℝ × B} (hp : p ∈ dom (ι := ι) τ) :
    ∃ τ' R : ℝ, 0 < τ' ∧ τ' < τ ∧ 0 < R ∧ p ∈ box τ' R := by
  have h : |p.1| < τ := abs_lt.2 ⟨hp.1.1, hp.1.2⟩
  refine ⟨(|p.1| + τ) / 2, ‖p.2‖ + 1, by linarith [abs_nonneg p.1], by linarith, by positivity, ?_,
    by simp⟩
  exact abs_lt.1 (by linarith)

theorem contDiffOn_Fh (S : Scal s τ) {h : B → ℝ} (hh : ExpLe h) : ContDiffOn ℝ ∞ (Fh s x h) (dom τ) := by
  intro p hp
  obtain ⟨τ', R, a, b, c, d⟩ := exists_box hp
  obtain ⟨m, H, e, bd⟩ := hh
  have := (exb_ker (x := x) S a b c).contDiffOn_integral (isOpen_box _ _) (μ := stdGaussian B)
    integrable_exp_norm m bd
  exact (this.contDiffAt ((isOpen_box _ _).mem_nhds d)).contDiffWithinAt

/-- the integrand of `F_h` is integrable and exponentially bounded -/
lemma expLe_ker (S : Scal s τ) {p : ℝ × B} (hp : p ∈ dom (ι := ι) τ) : ExpLe (ker s x p) := by
  obtain ⟨τ', R, a, b, c, d⟩ := exists_box hp
  have E := exb_ker (x := x) S a b c
  obtain ⟨C, k, C0, k0, hb⟩ := E.2 0
  refine ⟨?_, C, k, fun y => ?_⟩
  · have : ker s x p = fun y => Real.exp (p.1 * ⟪p.2, y⟫) * (∑ j, s p.1 j * Real.exp (p.1 * ⟪y, x j⟫))⁻¹ := rfl
    rw [this]; fun_prop
  · have := hb y p d
    rwa [iteratedFDerivWithin_of_isOpen 0 (isOpen_box _ _) d, norm_iteratedFDeriv_zero] at this
lemma ker_line (p : ℝ) (z u y : EuclideanSpace ℝ ι) (r : ℝ) :
    ker s x (p, z + r • u) y = ker s x (p, z) y * Real.exp (r * (p * ⟪u, y⟫)) := by
  simp only [ker, inner_add_left, real_inner_smul_left]
  rw [mul_add, Real.exp_add, show p * (r * ⟪u, y⟫) = r * (p * ⟪u, y⟫) by ring]; ring

/-- differentiation of `F_h` along a line in `z` -/
lemma hasDerivAt_Fh (S : Scal s τ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) {h : EuclideanSpace ℝ ι → ℝ} (hh : ExpLe h)
    (z u : EuclideanSpace ℝ ι) :
    HasDerivAt (fun r : ℝ => Fh s x h (t, z + r • u)) (t * Fh s x (fun y => ⟪u, y⟫ * h y) (t, z)) 0 := by
  have kz : ExpLe (ker s x (t, z)) := expLe_ker S ⟨ht, mem_univ _⟩
  have base : ExpLe fun y => ker s x (t, z) y * h y := kz.mul hh
  have d : ExpLe fun y => t * (⟪u, y⟫ * h y) * ker s x (t, z) y :=
    ((expLe_const t).mul ((expLe_inner u).mul hh)).mul kz
  have ex : ExpLe fun y : EuclideanSpace ℝ ι => Real.exp (|t| * ‖u‖ * ‖y‖) := by
    refine ⟨by fun_prop, 1, |t| * ‖u‖, fun y => ?_⟩
    rw [abs_of_pos (Real.exp_pos _), one_mul]
  have bd := (d.mul ex).integrable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian (EuclideanSpace ℝ ι))
    (F := fun (r : ℝ) y => ker s x (t, z + r • u) y * h y)
    (F' := fun (r : ℝ) y => t * (⟪u, y⟫ * h y) * ker s x (t, z) y * Real.exp (r * (t * ⟪u, y⟫)))
    (x₀ := 0) (bound := fun y => ‖t * (⟪u, y⟫ * h y) * ker s x (t, z) y * Real.exp (|t| * ‖u‖ * ‖y‖)‖)
    (s := Ioo (-1) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun r => by
      have := (base.1.mul (show Measurable fun y : EuclideanSpace ℝ ι => Real.exp (r * (t * ⟪u, y⟫)) by fun_prop))
      refine this.aestronglyMeasurable.congr (.of_forall fun y => ?_)
      simp only [Pi.mul_apply, ker_line]; ring)
    (by simpa using base.integrable)
    (by
      refine Measurable.aestronglyMeasurable ?_
      simpa using d.1)
    (.of_forall fun y r hr => by
      rw [norm_mul, norm_mul (t * (⟪u, y⟫ * h y) * ker s x (t, z) y)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      have r1 : |r| ≤ 1 := (abs_lt.2 ⟨hr.1, hr.2⟩).le
      rw [abs_mul, abs_mul, mul_assoc]
      refine (mul_le_of_le_one_left (by positivity) r1).trans ?_
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u y) (abs_nonneg _))
    bd.norm
    (.of_forall fun y r _ => by
      simp only [ker_line]
      have := ((((hasDerivAt_id r).mul_const (t * ⟪u, y⟫)).exp).const_mul (ker s x (t, z) y)).mul_const (h y)
      refine this.congr_deriv ?_
      simp only [id]; ring)
  refine key.2.congr_deriv ?_
  simp only [zero_mul, Real.exp_zero, mul_one, Fh]
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by ring)

lemma differentiable_Fh (S : Scal s τ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) {h : EuclideanSpace ℝ ι → ℝ}
    (hh : ExpLe h) : ContDiff ℝ ∞ fun z => Fh s x h (t, z) := by
  rw [← contDiffOn_univ]
  exact (contDiffOn_Fh S hh).comp (contDiffOn_const.prodMk contDiffOn_id) fun z _ => ⟨ht, mem_univ _⟩

lemma fderiv_Fh (S : Scal s τ) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) {h : EuclideanSpace ℝ ι → ℝ} (hh : ExpLe h)
    (z u : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun z => Fh s x h (t, z)) z u = t * Fh s x (fun y => ⟪u, y⟫ * h y) (t, z) := by
  have d : DifferentiableAt ℝ (fun z => Fh s x h (t, z)) z :=
    ((differentiable_Fh S ht hh).differentiable (by simp)) z
  have l : HasDerivAt (fun r : ℝ => z + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) d.hasFDerivAt l (by simp)
  exact this.unique (hasDerivAt_Fh S ht hh z u)

end SGF.CodeArr

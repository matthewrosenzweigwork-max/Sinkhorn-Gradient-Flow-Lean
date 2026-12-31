module

public import SinkhornGradientFlow.Independent.ArrayPoly
public import SinkhornGradientFlow.Independent.ArrayHadamard

/-! # Lemma `ng:lem:code-array` (line 15969), step 7: the moment expansion of `F_h`

`F_h(t,z) = Σ_{k ≤ 32} t^k Σ_{|α| = k} c_α(t,z) m_α(h) + t^{33} Q_h(t,z)` with `Q_h` smooth. -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.CodeArr

variable {ι : Type} [Fintype ι] {n : ℕ}
variable {s : ℝ → Fin n → ℝ} {x : Fin n → EuclideanSpace ℝ ι} {τ : ℝ}

/-- `m_α(h) = ∫ y^α h dγ` -/
def mom (α : ι →₀ ℕ) (h : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  ∫ y, monomialAt α y * h y ∂(stdGaussian (EuclideanSpace ℝ ι))

lemma norm_pow_le_exp (k : ℕ) (y : EuclideanSpace ℝ ι) : ‖y‖ ^ k ≤ k ! * Real.exp ‖y‖ := by
  have := Real.pow_div_factorial_le_exp ‖y‖ (norm_nonneg _) k
  rwa [div_le_iff₀ (by positivity), mul_comm] at this

lemma expLe_monomial (α : ι →₀ ℕ) : ExpLe fun y : EuclideanSpace ℝ ι => monomialAt α y := by
  refine ⟨by unfold monomialAt; fun_prop, α.degree !, 1, fun y => ?_⟩
  rw [one_mul]
  exact (abs_monomialAt_le α y).trans (norm_pow_le_exp _ y)

/-- the Taylor polynomial of `K_t(z,·)` -/
def taylorK (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (p : ℝ × EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) : ℝ := ∑ k ∈ range 33, ev (dk s x p k) y * p.1 ^ k

/-- the coefficient `c_α(t,z)` of `y^α` -/
def cof (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (α : ι →₀ ℕ) (p : ℝ × EuclideanSpace ℝ ι) : ℝ :=
  (dk s x p α.degree).coeff α

lemma ev_dk_eq (p : ℝ × EuclideanSpace ℝ ι) (k : ℕ) (y : EuclideanSpace ℝ ι) :
    ev (dk s x p k) y = ∑ α ∈ degs ι k, cof s x α p * monomialAt α y := by
  rw [ev_homogeneous (dk_homogeneous s x p k)]
  exact sum_congr rfl fun α hα => by rw [cof, mem_degs.1 hα]

lemma contDiffOn_cof (S : Scal s τ) (α : ι →₀ ℕ) : ContDiffOn ℝ ∞ (cof s x α) (dom τ) :=
  smco_dk S _ α

/-- the pointwise Taylor estimate -/
lemma ker_taylor (S : Scal s τ) {τ' R : ℝ} (τ'0 : 0 < τ') (τ'τ : τ' < τ) (R0 : 0 < R) :
    ∃ C c : ℝ, ∀ p ∈ box (ι := ι) τ' R, ∀ y, |ker s x p y - taylorK s x p y|
      ≤ |p.1| ^ 33 * (C * Real.exp (c * ‖y‖)) := by
  have := S.ne
  set X := ∑ j, ‖x j‖ with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => norm_nonneg _
  have xX : ∀ j, ‖x j‖ ≤ X := fun j => single_le_sum (fun _ _ => norm_nonneg _) (mem_univ j)
  have Iτ : Icc (-τ') τ' ⊆ Ioo (-τ) τ := Icc_subset_Ioo (by linarith) τ'τ
  set Kc : Set (ℝ × EuclideanSpace ℝ ι) := Icc (-τ') τ' ×ˢ Metric.closedBall 0 R with hKc
  have cpt : IsCompact Kc := isCompact_Icc.prod (isCompact_closedBall _ _)
  have KD : Kc ⊆ dom τ := fun q hq => ⟨Iτ hq.1, mem_univ _⟩
  have Mk : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Kc, ∑ α ∈ degs ι k, |(dk s x p k).coeff α| ≤ M := by
    intro k
    have c : ContinuousOn (fun p => ∑ α ∈ degs ι k, |(dk s x p k).coeff α|) Kc :=
      continuousOn_finsetSum _ fun α _ => ((smco_dk S k α).continuousOn.mono KD).abs
    obtain ⟨M, hM⟩ := cpt.exists_bound_of_continuousOn c
    exact ⟨max M 0, le_max_right _ _, fun p hp => (le_abs_self _).trans ((hM p hp).trans (le_max_left _ _))⟩
  choose M M0 hM using Mk
  have sc : ∀ j, ContinuousOn (fun t => s t j) (Icc (-τ') τ') := fun j =>
    ((contDiffOn_pi.1 S.smooth) j).continuousOn.mono Iτ
  obtain ⟨Ss, hSs⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-τ') τ')
    (f := fun t => ∑ j, s t j) (continuousOn_finsetSum _ fun j _ => sc j)
  obtain ⟨m, m0, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (-τ') τ', ∀ j, m ≤ s t j := by
    have : ∀ j, ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (-τ') τ', m ≤ s t j := fun j => by
      obtain ⟨t0, ht0, mi⟩ := isCompact_Icc.exists_isMinOn (s := Icc (-τ') τ')
        (nonempty_Icc.2 (by linarith)) (sc j)
      exact ⟨s t0 j, S.pos t0 (Iτ ht0) j, fun t ht => mi ht⟩
    choose m m0 hm using this
    obtain ⟨j0, -, hj⟩ := exists_min_image Finset.univ m Finset.univ_nonempty
    exact ⟨m j0, m0 _, fun t ht j => (hj j (Finset.mem_univ _)).trans (hm j t ht)⟩
  set Sm := max Ss 0 with hSm
  have Sm0 : 0 ≤ Sm := le_max_right _ _
  set K := R ^ 33 + ∑ k ∈ range 33, M k * (Sm * X ^ (33 - k)) with hK
  have K0 : 0 ≤ K := add_nonneg (by positivity) (sum_nonneg fun k _ => mul_nonneg (M0 k) (by positivity))
  refine ⟨K * (33 ! : ℝ) * m⁻¹, τ' * (R + X) + τ' * X + 1, fun p hp y => ?_⟩
  set t := p.1 with ht
  have tτ : |t| ≤ τ' := (abs_lt.2 ⟨hp.1.1, hp.1.2⟩).le
  have tI : t ∈ Icc (-τ') τ' := Ioo_subset_Icc_self hp.1
  have zR : ‖p.2‖ ≤ R := (mem_ball_zero_iff.1 hp.2).le
  have pK : p ∈ Kc := ⟨tI, mem_closedBall_zero_iff.2 zR⟩
  set H := Gs s x t y with hH
  have Hpos : 0 < H := S.Gs_pos (Iτ tI) y
  have h0ne : h0 s t ≠ 0 := (sum_pos (fun j _ => S.pos _ (Iτ tI) j) univ_nonempty).ne'
  set b := ⟪p.2, y⟫ with hb
  set a : Fin n → ℝ := fun j => ⟪x j, y⟫ with ha
  have Ha : H = ∑ j, s t j * Real.exp (t * a j) := by
    rw [hH, Gs]; exact sum_congr rfl fun j _ => by rw [real_inner_comm]
  have id := remainder_identity (s t) a (fun k => ev (dk s x p k) y) (fun k => ev (hm s x t k) y) t b 32
    (fun k => ev_hm t k y) (fun k => ev_conv p h0ne k y)
  rw [show (32 + 1 : ℕ) = 33 from rfl] at id
  have T : taylorK s x p y = ∑ k ∈ range 33, ev (dk s x p k) y * t ^ k := rfl
  have bb : |b| ≤ R * ‖y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right zR (norm_nonneg _))
  have aa : ∀ j, |a j| ≤ X * ‖y‖ := fun j =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (xX j) (norm_nonneg _))
  have tb : |t * b| ≤ τ' * (R * ‖y‖) := by
    rw [abs_mul]; exact mul_le_mul tτ bb (abs_nonneg _) τ'0.le
  have ta : ∀ j, |t * a j| ≤ τ' * (X * ‖y‖) := fun j => by
    rw [abs_mul]; exact mul_le_mul tτ (aa j) (abs_nonneg _) τ'0.le
  set E1 := Real.exp (τ' * (R + X) * ‖y‖) with hE1
  have first : |Real.exp (t * b) - ∑ k ∈ range 33, (t * b) ^ k / k !| ≤ |t| ^ 33 * ‖y‖ ^ 33 * (R ^ 33 * E1) := by
    refine (exp_tail _ _).trans ?_
    have h1 : |t * b| ^ 33 ≤ |t| ^ 33 * (R ^ 33 * ‖y‖ ^ 33) := by
      rw [abs_mul, mul_pow, ← mul_pow R]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) bb _) (by positivity)
    have h2 : Real.exp |t * b| ≤ E1 := by
      refine Real.exp_le_exp.2 (tb.trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) τ'0.le) (norm_nonneg _)
    refine (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by ring))
  have each : ∀ k ∈ range 33, |ev (dk s x p k) y * t ^ k
      * ∑ j, s t j * (Real.exp (t * a j) - ∑ m ∈ range (33 - k), (t * a j) ^ m / m !)|
      ≤ |t| ^ 33 * ‖y‖ ^ 33 * (M k * (Sm * X ^ (33 - k)) * E1) := by
    intro k hk
    have k33 : k + (33 - k) = 33 := Nat.add_sub_cancel' (mem_range.1 hk).le
    have d : |ev (dk s x p k) y| ≤ M k * ‖y‖ ^ k :=
      (abs_ev_le (dk_homogeneous s x p k) y).trans
        (mul_le_mul_of_nonneg_right (hM k p pK) (by positivity))
    have tail : |∑ j, s t j * (Real.exp (t * a j) - ∑ m ∈ range (33 - k), (t * a j) ^ m / m !)|
        ≤ Sm * (|t| ^ (33 - k) * (X ^ (33 - k) * ‖y‖ ^ (33 - k)) * E1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ j ∈ (Finset.univ : Finset (Fin n)), |s t j * (Real.exp (t * a j) - ∑ m ∈ range (33 - k), (t * a j) ^ m / m !)|
          ≤ s t j * (|t| ^ (33 - k) * (X ^ (33 - k) * ‖y‖ ^ (33 - k)) * E1) := by
        intro j _
        rw [abs_mul, abs_of_pos (S.pos _ (Iτ tI) j)]
        refine mul_le_mul_of_nonneg_left ((exp_tail _ _).trans ?_) (S.pos _ (Iτ tI) j).le
        refine mul_le_mul ?_ (Real.exp_le_exp.2 ((ta j).trans ?_)) (Real.exp_pos _).le (by positivity)
        · rw [abs_mul, mul_pow, ← mul_pow X]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (aa j) _) (by positivity)
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) τ'0.le) (norm_nonneg _)
      refine (sum_le_sum this).trans ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (le_abs_self _).trans ((hSs t tI).trans (le_max_left _ _))
    rw [abs_mul, abs_mul, abs_pow]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right d (by positivity)) tail (abs_nonneg _)
      (mul_nonneg (mul_nonneg (M0 k) (by positivity)) (by positivity))).trans (le_of_eq ?_)
    rw [show |t| ^ 33 = |t| ^ k * |t| ^ (33 - k) by rw [← pow_add, k33],
      show ‖y‖ ^ 33 = ‖y‖ ^ k * ‖y‖ ^ (33 - k) by rw [← pow_add, k33]]
    ring
  have num : |Real.exp (t * b) - H * taylorK s x p y| ≤ |t| ^ 33 * ‖y‖ ^ 33 * (K * E1) := by
    rw [T, Ha, id]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add first ((abs_sum_le_sum_abs _ _).trans (sum_le_sum each))).trans (le_of_eq ?_)
    rw [← mul_sum, ← sum_mul, hK]; ring
  have kq : ker s x p y - taylorK s x p y = (Real.exp (t * b) - H * taylorK s x p y) * H⁻¹ := by
    rw [ker, ← ht, ← hH, ← hb]
    field_simp
  have Hinv : H⁻¹ ≤ m⁻¹ * Real.exp (τ' * X * ‖y‖) := by
    obtain ⟨j⟩ := S.ne
    have h1 : m * Real.exp (-(τ' * X * ‖y‖)) ≤ H := by
      have h2 : m * Real.exp (-(τ' * X * ‖y‖)) ≤ s t j * Real.exp (t * a j) := by
        refine mul_le_mul (hmin _ tI j) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (S.pos _ (Iτ tI) j).le
        have := (ta j)
        rw [← mul_assoc] at this
        exact (abs_le.1 this).1
      rw [Ha]
      exact h2.trans (single_le_sum (f := fun j => s t j * Real.exp (t * a j))
        (fun k _ => (mul_pos (S.pos _ (Iτ tI) k) (Real.exp_pos _)).le) (mem_univ j))
    have := inv_anti₀ (mul_pos m0 (Real.exp_pos _)) h1
    rwa [mul_inv, ← Real.exp_neg, neg_neg] at this
  rw [kq, abs_mul, abs_of_pos (inv_pos.2 Hpos)]
  refine (mul_le_mul num Hinv (inv_nonneg.2 Hpos.le)
    (mul_nonneg (by positivity) (mul_nonneg K0 (Real.exp_pos _).le))).trans ?_
  have e : Real.exp ((τ' * (R + X) + τ' * X + 1) * ‖y‖)
      = E1 * Real.exp (τ' * X * ‖y‖) * Real.exp ‖y‖ := by
    rw [hE1, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (norm_pow_le_exp 33 y)
    (show 0 ≤ |t| ^ 33 * (K * E1) * (m⁻¹ * Real.exp (τ' * X * ‖y‖)) from by
      have := (Real.exp_pos (τ' * X * ‖y‖)).le
      have : 0 ≤ E1 := (Real.exp_pos _).le
      have := inv_nonneg.2 m0.le
      positivity)
  refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))

/-- the polynomial part of the expansion -/
def polyF (s : ℝ → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (mm : (ι →₀ ℕ) → ℝ)
    (p : ℝ × EuclideanSpace ℝ ι) : ℝ := ∑ k ∈ range 33, p.1 ^ k * ∑ α ∈ degs ι k, cof s x α p * mm α

lemma contDiffOn_polyF (S : Scal s τ) (mm : (ι →₀ ℕ) → ℝ) : ContDiffOn ℝ ∞ (polyF s x mm) (dom τ) :=
  ContDiffOn.sum fun k _ => ((contDiff_fst.pow k).contDiffOn).mul
    (ContDiffOn.sum fun α _ => (contDiffOn_cof S α).mul contDiffOn_const)

lemma exists_box0 {τ : ℝ} (τ0 : 0 < τ) (z : EuclideanSpace ℝ ι) :
    ∃ τ' R : ℝ, 0 < τ' ∧ τ' < τ ∧ 0 < R ∧ box τ' R ∈ 𝓝 ((0 : ℝ), z) := by
  refine ⟨τ / 2, ‖z‖ + 1, by positivity, by linarith, by positivity, (isOpen_box _ _).mem_nhds ?_⟩
  exact ⟨⟨by linarith, by positivity⟩, by simp⟩

/-- **the expansion of `F_h`** -/
theorem expand_Fh (S : Scal s τ) {h : EuclideanSpace ℝ ι → ℝ} (hh : ExpLe h) :
    ∃ Q : ℝ × EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ Q (dom τ) ∧
      ∀ p ∈ dom τ, Fh s x h p = polyF s x (fun α => mom α h) p + p.1 ^ 33 * Q p := by
  set Rf := fun p => Fh s x h p - polyF s x (fun α => mom α h) p with hRf
  have sm : ContDiffOn ℝ ∞ Rf (dom τ) := (contDiffOn_Fh S hh).sub (contDiffOn_polyF S _)
  obtain ⟨Q, Qs, hQ⟩ := exists_factor (V := EuclideanSpace ℝ ι) (τ := τ) 33 Rf sm (fun p0 _ => by
    obtain ⟨τ', R, a, b, c, nb⟩ := exists_box0 S.τpos p0.2
    obtain ⟨C, c', hC⟩ := ker_taylor (x := x) S a b c
    have intB : Integrable (fun y => C * Real.exp (c' * ‖y‖) * |h y|) (stdGaussian (EuclideanSpace ℝ ι)) := by
      have e : ExpLe fun y : EuclideanSpace ℝ ι => C * Real.exp (c' * ‖y‖) * |h y| := by
        refine ((expLe_const C).mul ⟨by fun_prop, 1, c', fun y => ?_⟩).mul ⟨?_, ?_⟩
        · rw [abs_of_pos (Real.exp_pos _), one_mul]
        · exact continuous_abs.measurable.comp hh.1
        · obtain ⟨H, d, b⟩ := hh.2
          exact ⟨H, d, fun y => by rw [abs_abs]; exact b y⟩
      exact e.integrable
    refine ⟨∫ y, C * Real.exp (c' * ‖y‖) * |h y| ∂(stdGaussian (EuclideanSpace ℝ ι)), ?_⟩
    filter_upwards [nb] with p hp
    have pD : p ∈ dom τ := ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    have i1 : Integrable (fun y => ker s x p y * h y) (stdGaussian (EuclideanSpace ℝ ι)) :=
      ((expLe_ker S pD).mul hh).integrable
    have im : ∀ α : ι →₀ ℕ, Integrable (fun y => monomialAt α y * h y) (stdGaussian (EuclideanSpace ℝ ι)) :=
      fun α => ((expLe_monomial α).mul hh).integrable
    have tk : (fun y => taylorK s x p y * h y)
        = fun y => ∑ k ∈ range 33, p.1 ^ k * ∑ α ∈ degs ι k, cof s x α p * (monomialAt α y * h y) := by
      funext y
      rw [taylorK, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [ev_dk_eq, mul_comm (∑ α ∈ degs ι k, _), mul_assoc, sum_mul]
      congr 1
      exact sum_congr rfl fun α _ => by ring
    have i2 : Integrable (fun y => taylorK s x p y * h y) (stdGaussian (EuclideanSpace ℝ ι)) := by
      rw [tk]
      exact integrable_finsetSum _ fun k _ => (integrable_finsetSum _ fun α _ => (im α).const_mul _).const_mul _
    have e : polyF s x (fun α => mom α h) p = ∫ y, taylorK s x p y * h y ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
      rw [tk, integral_finsetSum _ fun k _ => (integrable_finsetSum _ fun α _ => (im α).const_mul _).const_mul _]
      refine sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finsetSum _ fun α _ => (im α).const_mul _]
      congr 1
      exact sum_congr rfl fun α _ => by rw [integral_const_mul]; rfl
    simp only [hRf]
    rw [e, Fh, ← integral_sub i1 i2, ← Real.norm_eq_abs, mul_comm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (intB.const_mul _) (.of_forall fun y => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC p hp y) (abs_nonneg _))
  refine ⟨Q, Qs, fun p hp => ?_⟩
  rw [← hQ p hp]; simp only [hRf]; ring

/-- **the expansion for a finite target** with `a_j K_t(z,x_j)` summing to `F` -/
theorem expand_finite (S : Scal s τ) (a : Fin n → ℝ) (y : Fin n → EuclideanSpace ℝ ι) :
    ∃ Q : ℝ × EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ Q (dom τ) ∧
      ∀ p ∈ dom τ, ∑ j, a j * ker s x p (y j)
        = polyF s x (fun α => ∑ j, a j * monomialAt α (y j)) p + p.1 ^ 33 * Q p := by
  have ks : ∀ j, ContDiffOn ℝ ∞ (fun p => ker s x p (y j)) (dom τ) := by
    intro j p hp
    obtain ⟨τ', R, a', b, c, d⟩ := exists_box hp
    exact (((exb_ker (x := x) S a' b c).slice (y j)).contDiffAt ((isOpen_box _ _).mem_nhds d)).contDiffWithinAt
  set Rf := fun p => (∑ j, a j * ker s x p (y j))
    - polyF s x (fun α => ∑ j, a j * monomialAt α (y j)) p with hRf
  have sm : ContDiffOn ℝ ∞ Rf (dom τ) :=
    (ContDiffOn.sum fun j _ => contDiffOn_const.mul (ks j)).sub (contDiffOn_polyF S _)
  obtain ⟨Q, Qs, hQ⟩ := exists_factor (V := EuclideanSpace ℝ ι) (τ := τ) 33 Rf sm (fun p0 _ => by
    obtain ⟨τ', R, a', b, c, nb⟩ := exists_box0 S.τpos p0.2
    obtain ⟨C, c', hC⟩ := ker_taylor (x := x) S a' b c
    refine ⟨∑ j, |a j| * (C * Real.exp (c' * ‖y j‖)), ?_⟩
    filter_upwards [nb] with p hp
    have e : Rf p = ∑ j, a j * (ker s x p (y j) - taylorK s x p (y j)) := by
      simp only [hRf, mul_sub, sum_sub_distrib]
      congr 1
      have : ∀ j, a j * taylorK s x p (y j)
          = ∑ k ∈ range 33, p.1 ^ k * ∑ α ∈ degs ι k, cof s x α p * (a j * monomialAt α (y j)) := by
        intro j
        rw [taylorK, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [ev_dk_eq, sum_mul, mul_sum, mul_sum]
        exact sum_congr rfl fun α _ => by ring
      rw [sum_congr rfl fun j _ => this j, sum_comm, polyF]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun α _ => by rw [mul_sum]
    rw [e, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_assoc, mul_comm (C * _)]
    exact mul_le_mul_of_nonneg_left (hC p hp (y j)) (abs_nonneg _))
  refine ⟨Q, Qs, fun p hp => ?_⟩
  rw [← hQ p hp]; simp only [hRf]; ring

end SGF.CodeArr

module
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Flow.LabelPlan
import SinkhornGradientFlow.Independent.MomentExpansion

/-! # Polynomial growth in the radius of a ball

Used for l. 18408–18415: polynomials in the moments and in the observation are bounded and Lipschitz with a constant that is a power
of the radius `1 + L`. One natural number serves as the factor and as the exponent. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat
noncomputable section
namespace SGF

theorem grow_mono {N M : ℕ} (h : N ≤ M) {L : ℝ} (hL : 0 ≤ L) : (N : ℝ) * (1 + L) ^ N ≤ M * (1 + L) ^ M :=
  mul_le_mul (Nat.cast_le.2 h) (pow_le_pow_right₀ (by linarith) h) (by positivity) (by positivity)

theorem grow_add_le (N M : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (N : ℝ) * (1 + L) ^ N + M * (1 + L) ^ M ≤ (N + M : ℕ) * (1 + L) ^ (N + M) := by
  have h1 : (1 + L) ^ N ≤ (1 + L) ^ (N + M) := pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)
  have h2 : (1 + L) ^ M ≤ (1 + L) ^ (N + M) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  push_cast
  rw [add_mul]
  gcongr

theorem grow_mul_le (N M : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ((N : ℝ) * (1 + L) ^ N) * (M * (1 + L) ^ M) ≤ (N * M + (N + M) : ℕ) * (1 + L) ^ (N * M + (N + M)) := by
  calc _ = ((N * M : ℕ) : ℝ) * (1 + L) ^ (N + M) := by push_cast; ring
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 (Nat.le_add_right _ _)) (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)) (by positivity) (by positivity)

theorem grow_sum_le {ι : Type*} (s : Finset ι) (N : ι → ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∑ i ∈ s, (N i : ℝ) * (1 + L) ^ N i ≤ (∑ i ∈ s, N i : ℕ) * (1 + L) ^ (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (grow_add_le _ _ hL)

/-- a polynomial at two points of polynomial growth -/
theorem exists_eval_grow {σ : Type*} (P : MvPolynomial σ ℝ) (b : σ → ℕ) : ∃ N : ℕ, ∀ (L δ : ℝ) (u u' : σ → ℝ), 0 ≤ L → 0 ≤ δ →
    (∀ v, |u v| ≤ b v * (1 + L) ^ b v) → (∀ v, |u' v| ≤ b v * (1 + L) ^ b v) → (∀ v, |u v - u' v| ≤ b v * (1 + L) ^ b v * δ) →
      |MvPolynomial.eval u P| ≤ N * (1 + L) ^ N ∧ |MvPolynomial.eval u' P| ≤ N * (1 + L) ^ N ∧
        |MvPolynomial.eval u P - MvPolynomial.eval u' P| ≤ N * (1 + L) ^ N * δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨⌈|a|⌉₊, fun L δ u u' hL hδ h1 h2 h3 => ?_⟩
    simp only [MvPolynomial.eval_C, sub_self, abs_zero]
    have h4 : |a| ≤ ⌈|a|⌉₊ * (1 + L) ^ ⌈|a|⌉₊ :=
      (Nat.le_ceil _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
    exact ⟨h4, h4, by positivity⟩
  | add P Q hP hQ =>
    obtain ⟨N, hN⟩ := hP
    obtain ⟨M, hM⟩ := hQ
    refine ⟨N + M, fun L δ u u' hL hδ h1 h2 h3 => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hN L δ u u' hL hδ h1 h2 h3
    obtain ⟨b1, b2, b3⟩ := hM L δ u u' hL hδ h1 h2 h3
    have h4 := grow_add_le N M hL
    simp only [map_add]
    refine ⟨(abs_add_le _ _).trans ((add_le_add a1 b1).trans h4), (abs_add_le _ _).trans ((add_le_add a2 b2).trans h4), ?_⟩
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add a3 b3).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h4 hδ
  | mul_X P v hP =>
    obtain ⟨N, hN⟩ := hP
    set M := N * b v + (N + b v)
    refine ⟨M + M, fun L δ u u' hL hδ h1 h2 h3 => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hN L δ u u' hL hδ h1 h2 h3
    have h4 := grow_mul_le N (b v) hL
    have h5 : (M : ℝ) * (1 + L) ^ M ≤ (M + M : ℕ) * (1 + L) ^ (M + M) := grow_mono (Nat.le_add_right _ _) hL
    have h0 : 0 ≤ (N : ℝ) * (1 + L) ^ N := by positivity
    have h0' : 0 ≤ (b v : ℝ) * (1 + L) ^ b v := by positivity
    simp only [map_mul, MvPolynomial.eval_X]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul]; exact (mul_le_mul a1 (h1 v) (abs_nonneg _) h0).trans (h4.trans h5)
    · rw [abs_mul]; exact (mul_le_mul a2 (h2 v) (abs_nonneg _) h0).trans (h4.trans h5)
    · have h6 : MvPolynomial.eval u P * u v - MvPolynomial.eval u' P * u' v =
          (MvPolynomial.eval u P - MvPolynomial.eval u' P) * u v + MvPolynomial.eval u' P * (u v - u' v) := by ring
      rw [h6]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ (N * (1 + L) ^ N * δ) * (b v * (1 + L) ^ b v) + (N * (1 + L) ^ N) * (b v * (1 + L) ^ b v * δ) :=
            add_le_add (mul_le_mul a3 (h1 v) (abs_nonneg _) (by positivity)) (mul_le_mul a2 (h3 v) (abs_nonneg _) h0)
        _ = 2 * ((N * (1 + L) ^ N) * (b v * (1 + L) ^ b v)) * δ := by ring
        _ ≤ (M * (1 + L) ^ M + M * (1 + L) ^ M) * δ := by gcongr; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (grow_add_le M M hL) hδ

variable {ι : Type} [Fintype ι]

theorem abs_coord_le (x : EuclideanSpace ℝ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- a polynomial of the position on a ball -/
theorem exists_eval_ball (P : MvPolynomial ι ℝ) : ∃ N : ℕ, ∀ (L : ℝ) (x y : EuclideanSpace ℝ ι), 0 ≤ L → ‖x‖ ≤ L → ‖y‖ ≤ L →
    |MvPolynomial.eval (fun i => x i) P| ≤ N * (1 + L) ^ N ∧
      |MvPolynomial.eval (fun i => x i) P - MvPolynomial.eval (fun i => y i) P| ≤ N * (1 + L) ^ N * ‖x - y‖ := by
  obtain ⟨N, hN⟩ := exists_eval_grow P fun _ => 1
  refine ⟨N, fun L x y hL hx hy => ?_⟩
  have h : ∀ z : EuclideanSpace ℝ ι, ‖z‖ ≤ L → ∀ i, |z i| ≤ (1 : ℕ) * (1 + L) ^ 1 := fun z hz i => by
    rw [Nat.cast_one, one_mul, pow_one]; linarith [abs_coord_le z i]
  obtain ⟨h1, -, h2⟩ := hN L ‖x - y‖ _ _ hL (norm_nonneg _) (h x hx) (h y hy) fun i => by
    rw [Nat.cast_one, one_mul, pow_one]
    refine (abs_coord_le (x - y) i).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  exact ⟨h1, h2⟩

theorem exists_monomial_ball (α : ι →₀ ℕ) : ∃ N : ℕ, ∀ (L : ℝ) (x y : EuclideanSpace ℝ ι), 0 ≤ L → ‖x‖ ≤ L → ‖y‖ ≤ L →
    |monomialAt α x| ≤ N * (1 + L) ^ N ∧ |monomialAt α x - monomialAt α y| ≤ N * (1 + L) ^ N * ‖x - y‖ := by
  obtain ⟨N, hN⟩ := exists_eval_ball (MvPolynomial.monomial α (1 : ℝ))
  refine ⟨N, fun L x y hL hx hy => ?_⟩
  classical
  rw [← SGF.Mom.eval_monomial_one, ← SGF.Mom.eval_monomial_one]
  exact hN L x y hL hx hy

/-- moments of two bounded variables -/
theorem exists_rawMoment_grow (α : ι →₀ ℕ) : ∃ N : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Lp (EuclideanSpace ℝ ι) 2 P) (L : ℝ), 0 ≤ L → (∀ᵐ w ∂P, ‖X w‖ ≤ L) → (∀ᵐ w ∂P, ‖Y w‖ ≤ L) →
      |rawMoment (lawOf X).meas α| ≤ N * (1 + L) ^ N ∧
        |rawMoment (lawOf X).meas α - rawMoment (lawOf Y).meas α| ≤ N * (1 + L) ^ N * ‖X - Y‖ := by
  obtain ⟨N, hN⟩ := exists_monomial_ball α
  refine ⟨N, fun Ω _ P _ X Y L hL hX hY => ?_⟩
  have hm : Continuous (monomialAt α) := by unfold monomialAt; fun_prop
  have e : ∀ Z : Lp (EuclideanSpace ℝ ι) 2 P, rawMoment (lawOf Z).meas α = ∫ w, monomialAt α (Z w) ∂P := fun Z => by
    rw [rawMoment, lawOf_meas, integral_map (Lp.aestronglyMeasurable Z).aemeasurable hm.aestronglyMeasurable]
  have hi : ∀ Z : Lp (EuclideanSpace ℝ ι) 2 P, (∀ᵐ w ∂P, ‖Z w‖ ≤ L) → Integrable (fun w => monomialAt α (Z w)) P := fun Z hZ =>
    Integrable.mono' (integrable_const (N * (1 + L) ^ N)) (hm.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Z))
      (hZ.mono fun w hw => (hN L (Z w) (Z w) hL hw hw).1)
  rw [e, e]
  constructor
  · have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun w => monomialAt α (X w)) (hX.mono fun w hw => (hN L (X w) (X w) hL hw hw).1)
    simpa using h1
  · rw [← integral_sub (hi X hX) (hi Y hY)]
    have h2 : Integrable (fun w => ‖X w - Y w‖) P := (((Lp.memLp X).sub (Lp.memLp Y)).integrable (by norm_num)).norm
    refine (norm_integral_le_of_norm_le (f := fun w => monomialAt α (X w) - monomialAt α (Y w)) (h2.const_mul (N * (1 + L) ^ N))
      (by filter_upwards [hX, hY] with w h3 h4 using (hN L (X w) (Y w) hL h3 h4).2)).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 : eLpNorm (⇑X - ⇑Y) 1 P ≤ eLpNorm (⇑X - ⇑Y) 2 P := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub X Y)]
    refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono ((Lp.memLp X).sub (Lp.memLp Y)).eLpNorm_ne_top h5)
    rw [eLpNorm_one_eq_lintegral_eNorm ((Lp.memLp X).sub (Lp.memLp Y)).aestronglyMeasurable]
    exact integral_norm_eq_lintegral_eNorm ((Lp.memLp X).sub (Lp.memLp Y)).aestronglyMeasurable

/-- moments under a Gaussian moment -/
theorem exists_rawMoment_gaussianMoment {a : ℝ} (ha : 0 < a) (C₁ : ℝ) (α : ι →₀ ℕ) : ∃ N : ℕ, ∀ p : PTwo (EuclideanSpace ℝ ι),
    GaussianMomentLE a C₁ p.meas → |rawMoment p.meas α| ≤ N := by
  obtain ⟨N, hN⟩ := exists_monomial_ball α
  have hb : ∀ s : ℝ, 0 ≤ s → N * (1 + s) ^ N ≤ N * (2 ^ N * (1 + N ! / a ^ N)) * Real.exp (a * s ^ 2) := fun s hs => by
    have h1 : (a * s ^ 2) ^ N / N ! ≤ Real.exp (a * s ^ 2) := Real.pow_div_factorial_le_exp _ (by positivity) _
    have h2 : 1 ≤ Real.exp (a * s ^ 2) := Real.one_le_exp (by positivity)
    have h3 : (1 + s) ^ N ≤ 2 ^ N * (1 + (s ^ 2) ^ N) := by
      rcases le_total s 1 with h | h
      · calc (1 + s) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [show 0 ≤ (s ^ 2) ^ N by positivity])
      · calc (1 + s) ^ N ≤ (2 * s ^ 2) ^ N := pow_le_pow_left₀ (by positivity) (by nlinarith) _
          _ = 2 ^ N * (s ^ 2) ^ N := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    have h4 : (s ^ 2) ^ N ≤ N ! / a ^ N * Real.exp (a * s ^ 2) := by
      rw [mul_pow, div_le_iff₀ (by positivity)] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul, one_mul]; linarith
  set D := (N : ℝ) * (2 ^ N * (1 + N ! / a ^ N))
  have hD : 0 ≤ D := by positivity
  refine ⟨⌈D * max C₁ 0⌉₊, fun p hp => le_trans ?_ (Nat.le_ceil _)⟩
  have hi : Integrable (fun y => Real.exp (a * ‖y‖ ^ 2)) p.meas :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp)
  have h1 : ∫ y, Real.exp (a * ‖y‖ ^ 2) ∂p.meas ≤ max C₁ 0 := by
    have h2 := hp
    unfold GaussianMomentLE at h2
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 (h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  refine (norm_integral_le_of_norm_le (f := monomialAt α) (hi.const_mul D) (ae_of_all _ fun y => ?_)).trans ?_
  · exact ((hN ‖y‖ y y (norm_nonneg _) le_rfl le_rfl).1).trans (hb _ (norm_nonneg _))
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h1 hD

end SGF

module

public import SinkhornGradientFlow.Slow.SiteRank

/-! # Proposition C.11: polynomials and their gradients on balls; the basis polynomials -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText

section general

variable {ι : Type} [Fintype ι]

/-- the bounds of a function and its gradient on balls, with constants `C`, `N` -/
structure BallBounds (f : EuclideanSpace ℝ ι → ℝ) (C : ℝ) (N : ℕ) : Prop where
  val : ∀ R ≥ 1, ∀ x, ‖x‖ ≤ R → |f x| ≤ C * R ^ N
  grad : ∀ R ≥ 1, ∀ x, ‖x‖ ≤ R → ‖gradient f x‖ ≤ C * R ^ N
  lip : ∀ R ≥ 1, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |f x - f y| ≤ C * R ^ N * ‖x - y‖
  gradLip : ∀ R ≥ 1, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖gradient f x - gradient f y‖ ≤ C * R ^ N * ‖x - y‖
  taylor : ∀ R ≥ 1, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |f y - f x - ⟪gradient f x, y - x⟫| ≤ C * R ^ N * ‖x - y‖ ^ 2

theorem eval_growth (p : MvPolynomial ι ℝ) : ∃ C ≥ 0, ∃ N : ℕ, ∀ R ≥ (1 : ℝ), ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ R → |MvPolynomial.eval (fun i => x i) p| ≤ C * R ^ N := by
  refine ⟨∑ d ∈ p.support, |p.coeff d|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ∑ d ∈ p.support, Finsupp.degree d, fun R hR x hx => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (abs_monomialAt_le d fun i => (abs_apply_le x i).trans hx).trans (pow_le_pow_right₀ hR (Finset.single_le_sum (f := fun d : ι →₀ ℕ => Finsupp.degree d) (fun _ _ => Nat.zero_le _) hd))

theorem segment_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y z : E} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : z ∈ segment ℝ x y) : ‖z‖ ≤ R := by
  have := (convex_closedBall (0 : E) R).segment_subset (by simpa using hx) (by simpa using hy) hz
  simpa using this

theorem eval_lip (p : MvPolynomial ι ℝ) : ∃ C ≥ 0, ∃ N : ℕ, ∀ R ≥ (1 : ℝ), ∀ x y : EuclideanSpace ℝ ι, ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖gradient (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => x i) p) x‖ ≤ C * R ^ N ∧
    |MvPolynomial.eval (fun i => x i) p - MvPolynomial.eval (fun i => y i) p| ≤ C * R ^ N * ‖x - y‖ := by
  classical
  choose C C0 N h using fun i => eval_growth (MvPolynomial.pderiv i p)
  have g : ∀ R ≥ (1 : ℝ), ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ R → ‖gradient (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => x i) p) x‖ ≤ Fintype.card ι * (∑ i, C i) * R ^ ∑ i, N i := fun R hR x hx => by
    have S0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => C0 i
    rw [mul_assoc]
    refine norm_le_of_apply_le (mul_nonneg S0 (pow_nonneg (zero_le_one.trans hR) _)) fun i => ?_
    rw [(hasGradientAt_eval p x).gradient]
    refine (h i R hR x hx).trans (mul_le_mul (Finset.single_le_sum (fun i _ => C0 i) (Finset.mem_univ i))
      (pow_le_pow_right₀ hR (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i))) (pow_nonneg (zero_le_one.trans hR) _) S0)
  refine ⟨Fintype.card ι * ∑ i, C i, mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => C0 i), ∑ i, N i, fun R hR x y hx hy => ⟨g R hR x hx, ?_⟩⟩
  have := (convex_segment y x).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => x i) p)
    (fun z _ => (hasGradientAt_eval p z).hasFDerivAt.hasFDerivWithinAt) (C := Fintype.card ι * (∑ i, C i) * R ^ ∑ i, N i) (fun z hz => by
      rw [LinearIsometryEquiv.norm_map, ← (hasGradientAt_eval p z).gradient]
      exact g R hR z (segment_ball hy hx hz)) (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  exact this

theorem ballBounds_eval (p : MvPolynomial ι ℝ) : ∃ C ≥ 0, ∃ N : ℕ, BallBounds (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => x i) p) C N := by
  classical
  obtain ⟨C₁, C₁0, N₁, h₁⟩ := eval_growth p
  obtain ⟨C₂, C₂0, N₂, h₂⟩ := eval_lip p
  choose C C0 N h using fun i => eval_lip (MvPolynomial.pderiv i p)
  have S0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => C0 i
  set K := (Fintype.card ι : ℝ) * ∑ i, C i with hK
  have K0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) S0
  set M := N₁ + N₂ + ∑ i, N i with hM
  have up : ∀ {c : ℝ} {n : ℕ}, 0 ≤ c → c ≤ C₁ + C₂ + K → n ≤ M → ∀ R ≥ (1 : ℝ), c * R ^ n ≤ (C₁ + C₂ + K) * R ^ M := fun c0 hc hn R hR =>
    mul_le_mul hc (pow_le_pow_right₀ hR hn) (pow_nonneg (zero_le_one.trans hR) _) (by positivity)
  have gl : ∀ R ≥ (1 : ℝ), ∀ x y : EuclideanSpace ℝ ι, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖gradient (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => x i) p) x -
      gradient (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => x i) p) y‖ ≤ (C₁ + C₂ + K) * R ^ M * ‖x - y‖ := fun R hR x y hx hy => by
    have R0 := zero_le_one.trans hR
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (up K0 (by linarith) (show ∑ i, N i ≤ M by omega) R hR) (norm_nonneg _))
    rw [hK, mul_assoc, mul_assoc]
    refine norm_le_of_apply_le (by positivity) fun i => ?_
    rw [(hasGradientAt_eval p x).gradient, (hasGradientAt_eval p y).gradient, ← mul_assoc]
    refine ((h i R hR x y hx hy).2).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Finset.single_le_sum (fun i _ => C0 i) (Finset.mem_univ i))
      (pow_le_pow_right₀ hR (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i))) (pow_nonneg R0 _) S0) (norm_nonneg _))
  refine ⟨C₁ + C₂ + K, by positivity, M, ⟨fun R hR x hx => (h₁ R hR x hx).trans (up C₁0 (by linarith) (by omega) R hR),
    fun R hR x hx => (h₂ R hR x x hx hx).1.trans (up C₂0 (by linarith) (by omega) R hR),
    fun R hR x y hx hy => (h₂ R hR x y hx hy).2.trans (mul_le_mul_of_nonneg_right (up C₂0 (by linarith) (by omega) R hR) (norm_nonneg _)), gl, fun R hR x y hx hy => ?_⟩⟩
  have := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => x i) p)
    (φ := InnerProductSpace.toDual ℝ _ (gradient (fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (fun i => x i) p) x))
    (fun z _ => (hasGradientAt_eval p z).hasFDerivAt.hasFDerivWithinAt) (C := (C₁ + C₂ + K) * R ^ M * ‖x - y‖) (fun z hz => by
      rw [← map_sub, LinearIsometryEquiv.norm_map, ← (hasGradientAt_eval p z).gradient]
      refine (gl R hR z x (segment_ball hx hy hz) hx).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hR) _)))
      obtain ⟨a, ha, rfl⟩ := segment_eq_image' ℝ x y ▸ hz
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.1, norm_sub_rev x y]
      exact mul_le_of_le_one_left (norm_nonneg _) ha.2) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [InnerProductSpace.toDual_apply_apply, norm_sub_rev y x, mul_assoc, ← sq] at this
  exact this

theorem BallBounds.mono {f : EuclideanSpace ℝ ι → ℝ} {C C' : ℝ} {N N' : ℕ} (h : BallBounds f C N) (hC : C ≤ C') (hC' : 0 ≤ C') (hN : N ≤ N') : BallBounds f C' N' := by
  have up : ∀ R ≥ (1 : ℝ), C * R ^ N ≤ C' * R ^ N' := fun R hR => mul_le_mul hC (pow_le_pow_right₀ hR hN) (pow_nonneg (zero_le_one.trans hR) _) hC'
  exact ⟨fun R hR x hx => (h.val R hR x hx).trans (up R hR), fun R hR x hx => (h.grad R hR x hx).trans (up R hR),
    fun R hR x y hx hy => (h.lip R hR x y hx hy).trans (mul_le_mul_of_nonneg_right (up R hR) (norm_nonneg _)),
    fun R hR x y hx hy => (h.gradLip R hR x y hx hy).trans (mul_le_mul_of_nonneg_right (up R hR) (norm_nonneg _)),
    fun R hR x y hx hy => (h.taylor R hR x y hx hy).trans (mul_le_mul_of_nonneg_right (up R hR) (sq_nonneg _))⟩

/-- uniform bounds for a finite family -/
theorem ballBounds_family {A : Type*} (I : Finset A) (f : A → EuclideanSpace ℝ ι → ℝ) (hf : ∀ α, ∃ p : MvPolynomial ι ℝ, f α = fun x => MvPolynomial.eval (fun i => x i) p) :
    ∃ C ≥ 1, ∃ N : ℕ, ∀ α ∈ I, BallBounds (f α) C N := by
  choose p hp using hf
  choose C C0 N h using fun α => ballBounds_eval (p α)
  have S0 : 0 ≤ ∑ α ∈ I, C α := Finset.sum_nonneg fun α _ => C0 α
  refine ⟨1 + ∑ α ∈ I, C α, by linarith, ∑ α ∈ I, N α, fun α hα => ?_⟩
  rw [hp α]
  exact (h α).mono ((Finset.single_le_sum (fun α _ => C0 α) hα).trans (by linarith)) (by linarith) (Finset.single_le_sum (fun α _ => Nat.zero_le (N α)) hα)

end general

variable {J e e' : ℕ} [NeZero J]

namespace Data

variable {D : Data J e e'}

/-- the basis functions are polynomials -/
theorem Selection.bas_poly (s : D.Selection) (γ : Ix J e e') : ∃ p : MvPolynomial (Bx J e e' ⊕ Unit) ℝ, s.bas γ = fun x => MvPolynomial.eval (fun i => x i) p := by
  classical
  by_cases h : zPart γ ∈ s.sel
  · exact ⟨MvPolynomial.monomial γ 1, funext fun x => by rw [s.bas_of_mem h, monomialAt_eq_eval]⟩
  · refine ⟨MvPolynomial.monomial γ 1 - ∑ β ∈ s.sel with Finsupp.degree β ≤ Finsupp.degree (zPart γ), MvPolynomial.C (s.c (zPart γ) β) * MvPolynomial.monomial (mkIx β (hPart γ)) 1, funext fun x => ?_⟩
    rw [s.bas_of_notMem h, map_sub, map_sum, monomialAt_eq_eval]
    simp only [map_mul, MvPolynomial.eval_C, monomialAt_eq_eval]

theorem bas_bounds (s : D.Selection) (I : Finset (Ix J e e')) : ∃ C ≥ 1, ∃ N : ℕ, ∀ γ ∈ I, BallBounds (s.bas γ) C N := ballBounds_family I _ s.bas_poly

theorem monomial_bounds (I : Finset (Ix J e e')) : ∃ C ≥ 1, ∃ N : ℕ, ∀ γ ∈ I, BallBounds (monomialAt γ : Jt J e e' → ℝ) C N :=
  ballBounds_family I _ fun γ => ⟨_, monomialAt_eq_eval γ⟩

theorem Selection.contDiff_bas (s : D.Selection) (γ : Ix J e e') {n : WithTop ℕ∞} : ContDiff ℝ n (s.bas γ) := by
  obtain ⟨p, hp⟩ := s.bas_poly γ
  rw [hp]
  exact contDiff_eval p

end Data

end SGF.SlowText

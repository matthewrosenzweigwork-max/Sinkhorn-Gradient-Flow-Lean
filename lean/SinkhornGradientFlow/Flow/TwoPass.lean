module
public import SinkhornGradientFlow.Flow.Characteristic
import SinkhornGradientFlow.Flow.CurveCompare
import SinkhornGradientFlow.Flow.EndNumbers

/-! # The bootstrap of l. 18400–18442

A first pass with the square root of the distance of the laws shows that the solution stays within `1` of the approximate solution at
every label; a second pass with the Lipschitz bound in the law gives `t^28`. No continuity of the supremum distance is needed. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText

theorem min_exp_le {c l τ : ℝ} (hl : 0 ≤ l) (hc : l ≤ c) : min 1 (Real.exp (c * τ)) ≤ Real.exp (l * τ) := by
  rcases le_total 0 τ with h | h
  · exact (min_le_left _ _).trans (Real.one_le_exp (mul_nonneg hl h))
  · exact (min_le_right _ _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hc h))

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the residual written with one exponential rate -/
theorem residual_rate {x β l A s : ℝ} (hβ : 0 ≤ β) (hl : 0 ≤ l) (hl2 : l ≤ 47 * 0.98) (hs : 0 ≤ s) :
    Real.exp (-20000 * x) + β * min 1 (Real.exp (47 * 0.98 * (s - A))) ≤ (Real.exp (-20000 * x) + β * Real.exp (-(l * A))) * Real.exp (l * s) := by
  have h1 := min_exp_le (τ := s - A) hl hl2
  have h2 : Real.exp (l * (s - A)) = Real.exp (-(l * A)) * Real.exp (l * s) := by rw [← Real.exp_add]; ring_nf
  have h3 : 1 ≤ Real.exp (l * s) := Real.one_le_exp (mul_nonneg hl hs)
  rw [add_mul, mul_assoc β, ← h2]
  exact add_le_add (le_mul_of_one_le_right (Real.exp_pos _).le h3) (mul_le_mul_of_nonneg_left h1 hβ)

theorem two_pass {ε : Coeff} {p : PTwo V} (hp : IsStronglyLogConcave 0.91 p) {X R R' : ℝ → Lp V 2 P} (hX : IsCharacteristicCurve (fun _ => ε) p X)
    (dR : ∀ s, HasDerivAt R (R' s) s) {r r' : Ω → ℝ → V} (dr : ∀ w s, HasDerivAt (r w) (r' w s) s) (eR : ∀ τ, R τ =ᵐ[P] fun w => r w τ)
    (eR' : ∀ τ, R' τ =ᵐ[P] fun w => r' w τ) {x β Q C T : ℝ} (hε : ε.1 = Real.exp x) (hx : 0 ≤ x) (hw : 4 ≤ Real.exp (0.05 * x)) (hT : T = 5016 * x)
    (hTw : T ≤ Real.exp (0.05 * x)) (hβ0 : 0 ≤ β) (hβ : β ≤ Real.exp (0.05 * x) * Real.exp (-47 * x)) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.exp (0.05 * x))
    (hC0 : 0 ≤ C) (hC : C ≤ Real.exp (0.05 * x)) (h0 : X 0 = R (-(5000 * x)))
    (hres : ∀ τ w, ‖ε.1 • velocity ε (lawOf (R τ)) p (r w τ) - r' w τ‖ ≤ Real.exp (-20000 * x) + β * min 1 (Real.exp (47 * 0.98 * τ)))
    (hone : ∀ s ∈ Icc 0 T, ‖X (ε.1 * s) - R (s - 5000 * x)‖ ≤ 1 → ∀ w, ‖velocity ε (lawOf (X (ε.1 * s))) p (r w (s - 5000 * x)) -
      velocity ε (lawOf (R (s - 5000 * x))) p (r w (s - 5000 * x))‖ ≤ C * Real.exp (x / 4) * √‖X (ε.1 * s) - R (s - 5000 * x)‖)
    (htwo : ∀ s ∈ Icc 0 T, (∀ᵐ w ∂P, ‖X (ε.1 * s) w - r w (s - 5000 * x)‖ ≤ 1) → ∀ w, ε.1 * ‖velocity ε (lawOf (X (ε.1 * s))) p (r w (s - 5000 * x)) -
      velocity ε (lawOf (R (s - 5000 * x))) p (r w (s - 5000 * x))‖ ≤ Real.exp x * Q * ‖X (ε.1 * s) - R (s - 5000 * x)‖) :
    ∀ s ∈ Icc 0 T, ∀ᵐ w ∂P, ‖X (ε.1 * s) w - r w (s - 5000 * x)‖ ≤ Real.exp (-28 * x) := by
  set A := 5000 * x
  set lam : ℝ := (0.91 : ℝ)⁻¹ with hlam
  have hl0 : 0 ≤ lam := by norm_num [hlam]
  have hm : (0 : ℝ) < 0.91 := by norm_num
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  set ρ₁ := Real.exp (-20000 * x) + β * Real.exp (-(lam * A)) with hρ₁
  set ρ₂ := Real.exp (-20000 * x) + β * Real.exp (-(2 * lam * A)) with hρ₂
  have r1 : 0 ≤ ρ₁ := by positivity
  have r2 : 0 ≤ ρ₂ := by positivity
  have hx0 := Real.exp_pos x
  -- the comparison in L²
  have hresL : ∀ τ, ‖ε.1 • drift ε p (R τ) - R' τ‖ ≤ Real.exp (-20000 * x) + β * min 1 (Real.exp (47 * 0.98 * τ)) := fun τ => by
    have hb : 0 ≤ Real.exp (-20000 * x) + β * min 1 (Real.exp (47 * 0.98 * τ)) := by
      have : 0 ≤ min 1 (Real.exp (47 * 0.98 * τ)) := le_min zero_le_one (Real.exp_pos _).le
      positivity
    refine (Lp.norm_le_of_ae_bound hb ?_).trans_eq (by simp [measureUnivNNReal])
    filter_upwards [Lp.coeFn_sub (ε.1 • drift ε p (R τ)) (R' τ), Lp.coeFn_smul ε.1 (drift ε p (R τ)), coeFn_drift ε p (R τ), eR τ, eR' τ] with w e1 e2 e3 e4 e5
    rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, e4, e5]
    exact hres τ w
  have L1 := hX.norm_sub_approx_le hm hp (A := A) (T := T) dR (l := lam) le_rfl r1 h0 fun s hs =>
    (hresL _).trans (residual_rate hβ0 hl0 (by norm_num [hlam]) hs.1)
  have L2 := hX.norm_sub_approx_le hm hp (A := A) (T := T) dR (l := 2 * lam) (by linarith) r2 h0 fun s hs =>
    (hresL _).trans (residual_rate hβ0 (by positivity) (by norm_num [hlam]) hs.1)
  have N1 := numbers_first hx hw hT hTw hβ0 hβ hC0 hC
  have N2 := numbers_sup hx hw hT hTw hβ0 hβ hQ0 hQ
  have hgrow : ∀ s ∈ Icc 0 T, ∀ ρ, 0 ≤ ρ → Real.exp (lam * s) * (ρ * s) ≤ Real.exp (lam * T) * (ρ * T) := fun s hs ρ hρ => by
    have := hs.1; have := hs.2
    gcongr
  have L1' : ∀ s ∈ Icc 0 T, ‖X (ε.1 * s) - R (s - A)‖ ≤ 1 := fun s hs => by
    refine ((L1 s hs).trans (hgrow s hs ρ₁ r1)).trans (le_trans ?_ N1)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hT0) (Real.exp_pos _).le
    exact le_add_of_nonneg_right (by positivity)
  have h0' : X 0 =ᵐ[P] fun w => r w (-A) := by rw [h0]; exact eR _
  have split : ∀ s w, ‖ε.1 • velocity ε (lawOf (X (ε.1 * s))) p (r w (s - A)) - r' w (s - A)‖ ≤
      (Real.exp (-20000 * x) + β * min 1 (Real.exp (47 * 0.98 * (s - A)))) +
        ε.1 * ‖velocity ε (lawOf (X (ε.1 * s))) p (r w (s - A)) - velocity ε (lawOf (R (s - A))) p (r w (s - A))‖ := fun s w => by
    have e : ε.1 • velocity ε (lawOf (X (ε.1 * s))) p (r w (s - A)) - r' w (s - A) =
        (ε.1 • velocity ε (lawOf (R (s - A))) p (r w (s - A)) - r' w (s - A)) +
          ε.1 • (velocity ε (lawOf (X (ε.1 * s))) p (r w (s - A)) - velocity ε (lawOf (R (s - A))) p (r w (s - A))) := by rw [smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (hres _ w) ?_)
    rw [norm_smul, Real.norm_of_nonneg ε.2.le]
  -- first pass
  have P1 := hX.ae_norm_sub_approx_le hm hp (A := A) (T := T) dr (l := lam) (ρ := ρ₁ + Real.exp x * (C * Real.exp (x / 4) * √(ρ₂ * T))) le_rfl (by positivity) hT0 h0' fun s hs w => by
    refine (split s w).trans ?_
    rw [add_mul]
    refine add_le_add (residual_rate hβ0 hl0 (by norm_num [hlam]) hs.1) ?_
    rw [hε, mul_assoc (Real.exp x)]
    refine mul_le_mul_of_nonneg_left ((hε ▸ hone s hs (L1' s hs) w).trans ?_) hx0.le
    have : √‖X (Real.exp x * s) - R (s - A)‖ ≤ √(ρ₂ * T) * Real.exp (lam * s) := by
      refine Real.sqrt_le_left (by positivity) |>.2 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
      have := L2 s hs
      rw [hε] at this
      refine this.trans ?_
      rw [mul_comm, show ((2 : ℕ) : ℝ) * (lam * s) = 2 * lam * s by push_cast; ring]
      have := hs.2
      gcongr
    calc _ ≤ C * Real.exp (x / 4) * (√(ρ₂ * T) * Real.exp (lam * s)) := by gcongr
      _ = _ := by ring
  have P1' : ∀ s ∈ Icc 0 T, ∀ᵐ w ∂P, ‖X (ε.1 * s) w - r w (s - A)‖ ≤ 1 := fun s hs => by
    filter_upwards [P1 s hs] with w hw'
    exact (hw'.trans (hgrow s hs _ (by positivity))).trans N1
  -- second pass
  have P2 := hX.ae_norm_sub_approx_le hm hp (A := A) (T := T) dr (l := lam) (ρ := ρ₁ * (1 + Real.exp x * Q * T)) le_rfl (by positivity) hT0 h0' fun s hs w => by
    refine (split s w).trans ?_
    rw [mul_add, mul_one, add_mul]
    refine add_le_add (residual_rate hβ0 hl0 (by norm_num [hlam]) hs.1) ((htwo s hs (P1' s hs) w).trans ?_)
    have := L1 s hs
    have := hs.2
    calc _ ≤ Real.exp x * Q * (Real.exp (lam * s) * (ρ₁ * T)) := by
          refine mul_le_mul_of_nonneg_left ((L1 s hs).trans ?_) (by positivity)
          gcongr
      _ = _ := by ring
  intro s hs
  filter_upwards [P2 s hs] with w hw'
  exact (hw'.trans (hgrow s hs _ (by positivity))).trans N2

end SGF.EndText

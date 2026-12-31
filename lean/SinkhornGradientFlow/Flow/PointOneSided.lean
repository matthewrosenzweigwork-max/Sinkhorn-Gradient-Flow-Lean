module
public import SinkhornGradientFlow.Flow.Characteristic
import SinkhornGradientFlow.Strict.RowPotential
import SinkhornGradientFlow.Flow.CrossRow
import SinkhornGradientFlow.Flow.RowCov
import SinkhornGradientFlow.Nested.LinearizedComparison

/-! # The one-sided bound at a fixed law, and curves with an exponentially growing residual, l. 18416–18430 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
section point
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m : ℝ}

/-- the conditional mean is monotone -/
theorem inner_condMean_sub_nonneg (ε : Coeff) {q ν : PTwo V} (hν : HasGaussianMoment ν.meas ∨ ν = q) (x y : V) :
    0 ≤ ⟪x - y, condMean ε q ν x - condMean ε q ν y⟫ := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q ν
  have h1 := h.inner_condMean_le hν y x
  have h2 := h.inner_condMean_le hν x y
  rw [← neg_sub x y, inner_neg_left] at h2
  rw [inner_sub_right]; linarith

/-- the conditional mean for a strongly log-concave law increases at most with the rate `1/(m ε)` -/
theorem inner_condMean_sub_le (ε : Coeff) (hm : 0 < m) {q p : PTwo V} (hp : IsStronglyLogConcave m p) (x y : V) :
    ⟪x - y, condMean ε q p x - condMean ε q p y⟫ ≤ (m * ε.1)⁻¹ * ‖x - y‖ ^ 2 := by
  obtain ⟨f, g, h⟩ := exists_isDualPair ε q p
  have hg : HasGaussianMoment p.meas := hp.hasGaussianMoment hm
  have hε := ε.2
  set v := x - y
  have hd : ∀ z, DifferentiableAt ℝ (condMean ε q p) z := fun z => (SGF.analyticOnNhd_condMean ε (.inl hg) z (mem_univ z)).differentiableAt
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ⟪v, condMean ε q p (y + s • v)⟫) ⟪v, fderiv ℝ (condMean ε q p) (y + s • v) v⟫ s := fun s => by
    have d1 : HasDerivAt (fun s : ℝ => y + s • v) v s := by simpa using ((hasDerivAt_id s).smul_const v).const_add y
    have d2 := (hd (y + s • v)).hasFDerivAt.comp_hasDerivAt s d1
    simpa using (hasDerivAt_const s v).inner ℝ d2
  have h2 : ∀ z, ⟪v, fderiv ℝ (condMean ε q p) z v⟫ ≤ (m * ε.1)⁻¹ * ‖v‖ ^ 2 := fun z => by
    have e := h.inner_fderiv_condMean (.inl hg) z v
    have b := h.variance_inner_rowLaw_cross_le hp hm z v
    rw [← e, mul_comm, ← le_div_iff₀ hε] at b
    exact b.trans_eq (by field_simp)
  obtain ⟨s, -, hs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => ⟪v, condMean ε q p (y + s • v)⟫) _ (zero_lt_one' ℝ)
    (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s _ => h1 s
  have h3 := h2 (y + s • v)
  rw [hs] at h3
  rw [inner_sub_right]
  simpa [v] using h3

/-- the one-sided bound of the velocity at a fixed law -/
theorem inner_velocity_sub_le (ε : Coeff) (hm : 0 < m) {q p : PTwo V} (hp : IsStronglyLogConcave m p) (x y : V) :
    ⟪x - y, velocity ε q p x - velocity ε q p y⟫ ≤ (m * ε.1)⁻¹ * ‖x - y‖ ^ 2 := by
  have h1 := inner_condMean_sub_le ε hm (q := q) hp x y
  have h2 := inner_condMean_sub_nonneg ε (q := q) (ν := q) (.inr rfl) x y
  have e : velocity ε q p x - velocity ε q p y = (condMean ε q p x - condMean ε q p y) - (condMean ε q q x - condMean ε q q y) := by
    simp only [velocity]; abel
  rw [e, inner_sub_right]; linarith

end point

/-- a curve with one-sided growth rate `l` and a residual `ρ e^{l τ}` -/
theorem norm_le_of_exp_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X X' : ℝ → E} {l ρ T : ℝ} (hρ : 0 ≤ ρ)
    (hX : ContinuousOn X (Icc 0 T)) (dX : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X' t) (Ici t) t)
    (h : ∀ t ∈ Ico 0 T, ⟪X t, X' t⟫ ≤ l * ‖X t‖ ^ 2 + ρ * Real.exp (l * t) * ‖X t‖) :
    ∀ t ∈ Icc 0 T, ‖X t‖ ≤ Real.exp (l * t) * (‖X 0‖ + ρ * t) := by
  intro t ht
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have key := Lin.norm_sub_le_of_residual (X := fun s => Real.exp (-l * s) • X s) (Z := fun _ => (0 : E)) (Z' := fun _ => 0)
    (X' := fun s => Real.exp (-l * s) • X' s + (Real.exp (-l * s) * -l) • X s) (T := t) (K := 0) le_rfl (r := fun _ => ρ) continuousOn_const
    (fun _ _ => hρ) ((by fun_prop : Continuous fun s : ℝ => Real.exp (-l * s)).continuousOn.smul (hX.mono hs)) continuousOn_const (fun s hs => ?_)
    (fun s _ => hasDerivWithinAt_const _ _ _) (fun s hs => ?_) t ⟨ht.1, le_rfl⟩
  · simp only [sub_zero, zero_mul, mul_zero, Real.exp_zero, one_smul, one_mul, intervalIntegral.integral_const, smul_eq_mul] at key
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at key
    calc ‖X t‖ = Real.exp (l * t) * (Real.exp (-l * t) * ‖X t‖) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · have d : HasDerivAt (fun u : ℝ => Real.exp (-l * u)) (Real.exp (-l * s) * -l) s := by
      simpa using ((hasDerivAt_id s).const_mul (-l)).exp
    exact d.hasDerivWithinAt.smul (dX s ⟨hs.1, hs.2.trans_le ht.2⟩)
  · have h1 := h s ⟨hs.1, hs.2.trans_le ht.2⟩
    have hp := Real.exp_pos (-l * s)
    simp only [sub_zero, zero_mul, zero_add]
    rw [inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg hp.le]
    simp only [RCLike.conj_to_real]
    have e : Real.exp (-l * s) * Real.exp (l * s) = 1 := by rw [← Real.exp_add]; simp
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hp hp).le
    calc _ = Real.exp (-l * s) * Real.exp (-l * s) * ⟪X s, X' s⟫ - l * (Real.exp (-l * s) * Real.exp (-l * s)) * ‖X s‖ ^ 2 := by ring
      _ ≤ Real.exp (-l * s) * Real.exp (-l * s) * (l * ‖X s‖ ^ 2 + ρ * Real.exp (l * s) * ‖X s‖) - l * (Real.exp (-l * s) * Real.exp (-l * s)) * ‖X s‖ ^ 2 := by linarith
      _ = ρ * (Real.exp (-l * s) * Real.exp (l * s)) * (Real.exp (-l * s) * ‖X s‖) := by ring
      _ = _ := by rw [e, mul_one]

end SGF

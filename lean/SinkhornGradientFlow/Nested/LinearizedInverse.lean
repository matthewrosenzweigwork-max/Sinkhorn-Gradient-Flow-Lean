module
public import SinkhornGradientFlow.Linear.Generator

/-! # N121, l. 5165: `(I - P²)⁻¹` is well defined on the functions of mean zero -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Lin
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m L : ℝ} {ε : Coeff} {p : PTwo V}

/-- `(I - P²)⁻¹` is well defined on the functions of mean zero in `L²(p)`, l. 5165: the solution of `u - P²u = f` is unique -/
theorem mean_zero_solution_unique (hm : 0 < m) (hp : IsStronglyLogConcave m p) {u u' : V → ℝ} (hu : MemLp u 2 p.meas) (hu' : MemLp u' 2 p.meas)
    (h0 : ∫ x, u x ∂p.meas = 0) (h0' : ∫ x, u' x ∂p.meas = 0)
    (h : ∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = u' x - avg ε p (avg ε p u') x) : u =ᵐ[p.meas] u' := by
  have hG := hp.hasGaussianMoment hm
  have iu := hu.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have iu' := hu'.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  set w : V → ℝ := fun x => u x - u' x with hw
  have hw2 : MemLp w 2 p.meas := hu.sub hu'
  have hw0 : ∫ x, w x ∂p.meas = 0 := by rw [hw, integral_sub iu iu', h0, h0', sub_zero]
  have lin {a a' : V → ℝ} (ha : MemLp a 2 p.meas) (ha' : MemLp a' 2 p.meas) (x : V) :
      avg ε p (fun x => a x - a' x) x = avg ε p a x - avg ε p a' x := by
    simp only [avg, mul_sub]
    exact integral_sub (integrable_kern_mul hG ha x) (integrable_kern_mul hG ha' x)
  have k1 := (integral_avg_sq_add_le (ε := ε) hm hp hG hu).1
  have k1' := (integral_avg_sq_add_le (ε := ε) hm hp hG hu').1
  have k2 := (integral_avg_sq_add_le (ε := ε) hm hp hG hw2).1
  have e1 : avg ε p w = fun x => avg ε p u x - avg ε p u' x := funext fun x => lin hu hu' x
  have e2 : ∀ᵐ x ∂p.meas, avg ε p (avg ε p w) x = w x := by
    filter_upwards [h] with x hx
    rw [e1, lin k1 k1' x, hw]; dsimp only; linarith
  have z1 : ∫ x, avg ε p w x ∂p.meas = 0 := (integral_avg (hw2.integrable (by norm_num))).2.trans hw0
  have b1 := integral_avg_sq_le (ε := ε) hm hp hG hw2 hw0
  have b2 := integral_avg_sq_le (ε := ε) hm hp hG k2 z1
  rw [integral_congr_ae (g := fun x => w x ^ 2) (e2.mono fun x hx => by dsimp only; rw [hx])] at b2
  have hε := ε.2
  have c0 : 0 < (m * ε.1) ^ 2 := by positivity
  have n1 : 0 ≤ ∫ x, avg ε p w x ^ 2 ∂p.meas := integral_nonneg fun x => sq_nonneg _
  have n2 : 0 ≤ ∫ x, w x ^ 2 ∂p.meas := integral_nonneg fun x => sq_nonneg _
  have hz : ∫ x, w x ^ 2 ∂p.meas = 0 := by nlinarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hw2.integrable_sq).1 hz] with x hx
  have : (u x - u' x) ^ 2 = 0 := hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- `(I - P²)⁻¹` on the functions of mean zero in `L²(p)`: existence and uniqueness -/
theorem mean_zero_solution (hm : 0 < m) (hmL : m < L) (hp : p ∈ targetClass ⊤ m L) {F : V → ℝ} (hF : MemLp F 2 p.meas)
    (hF0 : ∫ x, F x ∂p.meas = 0) :
    ∃ u : V → ℝ, (MemLp u 2 p.meas ∧ ∫ x, u x ∂p.meas = 0 ∧ ∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = F x) ∧
      ∀ u' : V → ℝ, MemLp u' 2 p.meas → ∫ x, u' x ∂p.meas = 0 → (∀ᵐ x ∂p.meas, u' x - avg ε p (avg ε p u') x = F x) → u' =ᵐ[p.meas] u := by
  obtain ⟨U, hU⟩ := exists_isPotential hm hp
  have hlc := hU.isStronglyLogConcave
  have hG : HasGaussianMoment p.meas := hlc.hasGaussianMoment hm
  obtain ⟨S, hS1, -, hS3, hS4⟩ := exists_centred_smoothing (ε := ε) hm hlc hG (exists_integrable_kern_diag hm hmL hp)
  obtain ⟨u, hu⟩ := exists_solution hS1 hF.toLp
  set w := ContinuousLinearMap.adjoint S (S u) with hw
  have hu0 : ∫ x, u x ∂p.meas = 0 := by
    have h1 : u = hF.toLp + ContinuousLinearMap.adjoint S (S w) := (sub_eq_iff_eq_add.1 hu)
    rw [← inner_oneL, h1, inner_add_right, inner_oneL, inner_oneL, hS3 w, integral_congr_ae hF.coeFn_toLp, hF0, add_zero]
  have hwa : w =ᵐ[p.meas] avg ε p u := hS4 u hu0
  have h2 : ∀ᵐ x ∂p.meas, u x - avg ε p (avg ε p u) x = F x := by
    filter_upwards [hS4 w (hS3 u), Lp.coeFn_sub u (ContinuousLinearMap.adjoint S (S w)), hF.coeFn_toLp] with x h1 h2 h3
    rw [← h3, ← hu, h2, Pi.sub_apply, h1, avg_congr hwa]
  refine ⟨u, ⟨Lp.memLp u, hu0, h2⟩, fun u' a1 a2 a3 => mean_zero_solution_unique (ε := ε) hm hlc a1 (Lp.memLp u) a2 hu0 ?_⟩
  filter_upwards [h2, a3] with x b1 b2
  rw [b1, b2]
end SGF.Lin

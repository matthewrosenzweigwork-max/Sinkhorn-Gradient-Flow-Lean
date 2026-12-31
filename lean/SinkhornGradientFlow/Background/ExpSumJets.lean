module
public import SinkhornGradientFlow.Background.GoodScale

/-! # Weighted means of exponentials with close weights

Support for Proposition 5.5 (manuscript, Section 5.4, line 6640). The mean of numbers `e_j` with `|e_j| ≤ τ` and weights
proportional to `b_j e^{⟨y, z_j⟩}` is small in `y` with all derivatives if `τ` is small against the powers of `max |z_j|`;
this gives the factor of the log ratio that comes from the change of the weights of the sites. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- derivatives of an exponential -/
theorem norm_iteratedFDeriv_exp_inner_le (g : ℝ) (z y : V) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : V => g * Real.exp ⟪y, z⟫) y‖ ≤ ‖z‖ ^ k * (|g| * Real.exp ⟪y, z⟫) := by
  have h := norm_iteratedFDeriv_expInt_le (X := Unit) (ν := Measure.dirac ()) (T := fun _ => z) (w := fun _ => g) (t := y)
    aestronglyMeasurable_const aestronglyMeasurable_const (integrable_const _) k
  simp only [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at h
  simpa only [mul_comm] using h

/-- a finite sum of exponentials -/
def expSum {ι : Type*} (S : Finset ι) (g : ι → ℝ) (z : ι → V) (y : V) : ℝ := ∑ j ∈ S, g j * Real.exp ⟪y, z j⟫

variable {ι : Type*} {S : Finset ι} {g b e : ι → ℝ} {z : ι → V}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_expSum {n : WithTop ℕ∞} : ContDiff ℝ n (expSum S g z) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.inner ℝ contDiff_const).exp

theorem jetLe_expSum {R : ℝ} (hR : 1 ≤ R) (hz : ∀ j ∈ S, ‖z j‖ ≤ R) (n : ℕ) (y : V) :
    JetLe n (expSum S g z) y (R ^ n * expSum S (fun j => |g j|) z y) := fun k hk => by
  have h1 : iteratedFDeriv ℝ k (expSum S g z) y =
      ∑ j ∈ S, iteratedFDeriv ℝ k (fun y => g j * Real.exp ⟪y, z j⟫) y := by
    have h2 := iteratedFDeriv_sum (𝕜 := ℝ) (i := k) (u := S) (f := fun j (y : V) => g j * Real.exp ⟪y, z j⟫)
      (fun j _ => contDiff_const.mul (contDiff_id.inner ℝ contDiff_const).exp)
    exact (congrFun h2 y).trans (Finset.sum_apply _ _ _)
  rw [h1, expSum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  refine (norm_iteratedFDeriv_exp_inner_le _ _ _ _).trans ?_
  have h3 : ‖z j‖ ^ k ≤ R ^ n := (pow_le_pow_left₀ (norm_nonneg _) (hz j hj) k).trans (pow_le_pow_right₀ hR hk)
  gcongr

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem expSum_pos (hS : S.Nonempty) (hb : ∀ j ∈ S, 0 < b j) (y : V) : 0 < expSum S b z y :=
  Finset.sum_pos (fun j hj => mul_pos (hb j hj) (Real.exp_pos _)) hS

/-- the weighted mean of small numbers is small with its derivatives -/
theorem jetLe_mean {R τ : ℝ} (hS : S.Nonempty) (hR : 1 ≤ R) (hz : ∀ j ∈ S, ‖z j‖ ≤ R) (hb : ∀ j ∈ S, 0 < b j)
    (he : ∀ j ∈ S, |e j| ≤ τ) (n : ℕ) (y : V) :
    JetLe n (fun y => expSum S (fun j => b j * e j) z y / expSum S b z y) y
      (2 ^ n * (R ^ n * τ) * (n ! * (n ! * (1 : ℝ)⁻¹ ^ (n + 1)) * (R ^ n) ^ n)) := by
  have hpos := expSum_pos (z := z) hS hb
  set B := expSum S b z y with hB
  have hB0 : 0 < B := hpos y
  have h0 : ∀ {g : ι → ℝ} {t : ℝ}, (∀ j ∈ S, |g j| ≤ t * b j) →
      JetLe n (fun y => B⁻¹ * expSum S g z y) y (R ^ n * t) := fun {g t} hg => by
    refine ((jetLe_expSum hR hz n y).const_mul B⁻¹ contDiff_expSum).mono ?_
    rw [abs_of_pos (inv_pos.2 hB0), inv_mul_le_iff₀ hB0]
    have h1 : expSum S (fun j => |g j|) z y ≤ t * B := by
      rw [hB, expSum, expSum, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by rw [← mul_assoc]; gcongr; exact hg j hj
    calc _ ≤ R ^ n * (t * B) := by gcongr
      _ = _ := by ring
  have h1 := h0 (g := fun j => b j * e j) (t := τ) fun j hj => by
    rw [abs_mul, abs_of_pos (hb j hj), mul_comm]
    exact mul_le_mul_of_nonneg_right (he j hj) (hb j hj).le
  have h2 := h0 (g := b) (t := 1) fun j hj => by rw [abs_of_pos (hb j hj), one_mul]
  have h3 := h1.div h2 (contDiff_const.mul contDiff_expSum) (contDiff_const.mul contDiff_expSum)
    (fun x => mul_pos (inv_pos.2 hB0) (hpos x)) one_pos le_rfl (by rw [← hB, inv_mul_cancel₀ hB0.ne'])
    (by rw [mul_one]; exact one_le_pow₀ hR)
  rw [mul_one] at h3
  refine (congrArg (fun f => JetLe n f y _) (funext fun x => ?_)).mp h3
  rw [mul_div_mul_left _ _ (inv_pos.2 hB0).ne']
end SGF

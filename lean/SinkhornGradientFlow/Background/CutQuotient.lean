module
public import SinkhornGradientFlow.Defs.Basic
import SinkhornGradientFlow.Background.RateJets

/-! # Quotients of exponential sums

Shared by the arrays of Section 5.4 (manuscript, l. 6640-6700) and of Section 8.2: each derivative of a weighted mean of exponentials with sites in the ball
of radius `M` costs one factor `M`, for all `M > 0`. The case `M = 1` is the `jetLe_mean`; the general case follows by a dilation. -/

public section
open MeasureTheory ProbabilityTheory Filter Topology Set SGF
open scoped ContDiff Nat InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.Cut
variable {d : ℕ}

private theorem jetLe_log_zero {F τ : ℝ} (hp : 0 < F) (hb : 1 / 2 ≤ F) (h4 : |F - 1| ≤ τ) : ‖Real.log F‖ ≤ 2 * τ := by
  have h6 := Real.log_le_sub_one_of_pos hp
  have h7 := Real.one_sub_inv_le_log_of_pos hp
  have h8 : 1 - F⁻¹ = (F - 1) * F⁻¹ := by field_simp
  have h9 : F⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp two_pos]; linarith
  have h0 : 0 ≤ τ := (abs_nonneg _).trans h4
  have h10 : |(F - 1) * F⁻¹| ≤ τ * 2 := by rw [abs_mul, abs_of_pos (inv_pos.2 hp)]; gcongr
  rw [← h8] at h10
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [(abs_le.1 h10).1], by linarith [(abs_le.1 h4).2]⟩

/-- the derivatives of `log F` for `|F - 1| ≤ τ ≤ 1/2` with derivatives of order `B τ` -/
private theorem jetLe_log_of_mul {n : ℕ} {F : E d → ℝ} (hF : ContDiff ℝ ∞ F) {τ B : ℝ} (hB : 1 ≤ B) (h1 : ∀ x, |F x - 1| ≤ τ)
    (h : ∀ x, JetLe n (fun x => F x - 1) x (B * τ)) (h0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (x : E d) :
    JetLe n (fun x => Real.log (F x)) x ((2 + 2 ^ n * (n ! * (n ! * (1 / 2 : ℝ)⁻¹ ^ (n + 1)) * (B + 1) ^ n) * B) * τ) := by
  have hb : ∀ x, 1 / 2 ≤ F x := fun x => by linarith [(abs_le.1 (h1 x)).1]
  have hpos : ∀ x, 0 < F x := fun x => by linarith [hb x]
  have hF1 : ContDiff ℝ ∞ fun x => F x - 1 := hF.sub contDiff_const
  have hB0 : 0 < B := by linarith
  rintro (_ | j) hj
  · rw [norm_iteratedFDeriv_zero]
    have k := jetLe_log_zero (hpos x) (hb x) (h1 x)
    refine k.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h4 : fderiv ℝ (fun x => Real.log (F x)) = fun x => (F x)⁻¹ • fderiv ℝ F x := by
      funext x
      exact fderiv.log (hF.differentiable (by simp)).differentiableAt (hpos x).ne'
    have h5 : JetLe n F x (B + 1) := by
      have := (h x).add (jetLe_const n 1 x) hF1 contDiff_const
      simp only [sub_add_cancel, abs_one] at this
      exact this.mono (by nlinarith)
    have h6 : JetLe j (fun x => (F x)⁻¹) x (n ! * (n ! * (1 / 2 : ℝ)⁻¹ ^ (n + 1)) * (B + 1) ^ n) :=
      (h5.inv hF hpos (by norm_num) (by norm_num) (hb x) (by linarith)).of_le (by omega)
    have h7 : JetLe j (fun x => fderiv ℝ F x) x (B * τ) := fun i hi => by
      have h8 : fderiv ℝ F = fderiv ℝ fun x => F x - 1 := by funext x; rw [fderiv_sub_const]
      rw [show (fun x => fderiv ℝ F x) = fderiv ℝ F from rfl, h8, norm_iteratedFDeriv_fderiv]
      exact h x _ (by omega)
    rw [← norm_iteratedFDeriv_fderiv, h4]
    refine (h6.smul h7 (contDiff_inv_of_pos hF hpos) (hF.fderiv_right (by simp)) j le_rfl).trans ?_
    have h9 : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
    calc _ ≤ 2 ^ n * (n ! * (n ! * (1 / 2 : ℝ)⁻¹ ^ (n + 1)) * (B + 1) ^ n) * (B * τ) := by gcongr
      _ ≤ _ := by rw [add_mul, mul_assoc _ B τ]; exact le_add_of_nonneg_left (by positivity)

section sums
variable {ι : Type} {S : Finset ι} {z : ι → E d}

/-- the derivatives of a sum of exponentials, with the exact power of the radius -/
private theorem norm_expSum_le {M : ℝ} (hz : ∀ j ∈ S, ‖z j‖ ≤ M) (g : ι → ℝ) (i : ℕ) (w : E d) :
    ‖iteratedFDeriv ℝ i (expSum S g z) w‖ ≤ M ^ i * expSum S (fun j => |g j|) z w := by
  have h1 : iteratedFDeriv ℝ i (expSum S g z) w = ∑ j ∈ S, iteratedFDeriv ℝ i (fun y => g j * Real.exp ⟪y, z j⟫) w := by
    have h2 := iteratedFDeriv_sum (𝕜 := ℝ) (i := i) (u := S) (f := fun j (y : E d) => g j * Real.exp ⟪y, z j⟫)
      (fun j _ => contDiff_const.mul (contDiff_id.inner ℝ contDiff_const).exp)
    exact (congrFun h2 w).trans (Finset.sum_apply _ _ _)
  rw [h1, expSum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => (norm_iteratedFDeriv_exp_inner_le (g j) (z j) w i).trans ?_)
  have := pow_le_pow_left₀ (norm_nonneg _) (hz j hj) i
  gcongr

private theorem expSum_dilate {M : ℝ} (hM : 0 < M) (g : ι → ℝ) (w : E d) : expSum S g (fun j => M⁻¹ • z j) (M • w) = expSum S g z w := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hM.ne']

private theorem norm_dilate_le {f h : E d → ℝ} (hf : ContDiff ℝ ∞ f) {M : ℝ} (hM : 0 < M) (e : ∀ w, h w = f (M • w)) {k : ℕ} {A : ℝ} (hA : ∀ y, JetLe k f y A)
    {i : ℕ} (hi : i ≤ k) (w : E d) : ‖iteratedFDeriv ℝ i h w‖ ≤ A * M ^ i := by
  rw [show h = fun w => f (M • w) from funext e, iteratedFDeriv_comp_const_smul M (hf.of_le (le_infty i)), norm_smul, norm_pow, Real.norm_of_nonneg hM.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hA _ i hi) (by positivity)
end sums

theorem quotient_of_sums (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (S : Finset ι) (b e : ι → ℝ) (z : ι → E d) (M τ : ℝ), S.Nonempty → (∀ j ∈ S, 0 < b j) → 0 < M →
    (∀ j ∈ S, ‖z j‖ ≤ M) → 0 ≤ τ → (∀ j ∈ S, |e j - 1| ≤ τ) → ∀ i ≤ k, ∀ w : E d,
      ‖iteratedFDeriv ℝ i (fun w => ∑ j ∈ S, b j * Real.exp ⟪z j, w⟫) w‖ ≤ M ^ i * ∑ j ∈ S, b j * Real.exp ⟪z j, w⟫ ∧
      ‖iteratedFDeriv ℝ i (fun w => ∑ j ∈ S, b j * e j * Real.exp ⟪z j, w⟫ - ∑ j ∈ S, b j * Real.exp ⟪z j, w⟫) w‖ ≤ M ^ i * τ * ∑ j ∈ S, b j * Real.exp ⟪z j, w⟫ ∧
      ‖iteratedFDeriv ℝ i (fun w => (∑ j ∈ S, b j * e j * Real.exp ⟪z j, w⟫) / (∑ j ∈ S, b j * Real.exp ⟪z j, w⟫) - 1) w‖ ≤ C * M ^ i * τ ∧
      (τ ≤ 1 / 2 → ‖iteratedFDeriv ℝ i (fun w => Real.log ((∑ j ∈ S, b j * e j * Real.exp ⟪z j, w⟫) / ∑ j ∈ S, b j * Real.exp ⟪z j, w⟫)) w‖ ≤ C * M ^ i * τ) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 ^ k * (k ! * (k ! : ℝ)) := ⟨_, rfl⟩
  have hB : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ k ! := by exact_mod_cast k.factorial_pos
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    rw [hBdef]; exact one_le_mul_of_one_le_of_one_le h2 (one_le_mul_of_one_le_of_one_le h1 h1)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 + 2 ^ k * (k ! * (k ! * (1 / 2 : ℝ)⁻¹ ^ (k + 1)) * (B + 1) ^ k) * B := ⟨_, rfl⟩
  refine ⟨B + C, by rw [hCdef]; positivity, fun {ι} S b e z M τ hS hb hM hz hτ he i hi w => ?_⟩
  have hC : 0 < C := by rw [hCdef]; positivity
  have eg (g : ι → ℝ) (w : E d) : ∑ j ∈ S, g j * Real.exp ⟪z j, w⟫ = expSum S g z w :=
    Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
  have ed (z : ι → E d) (w : E d) : expSum S (fun j => b j * e j) z w - expSum S b z w = expSum S (fun j => b j * (e j - 1)) z w := by
    simp only [expSum]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [eg, ed]
  have hpos (z : ι → E d) := expSum_pos (z := z) hS hb
  have b1 (z : ι → E d) (w : E d) : expSum S (fun j => |b j * (e j - 1)|) z w ≤ τ * expSum S b z w := by
    rw [expSum, expSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul, abs_of_pos (hb j hj), ← mul_assoc, mul_comm τ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he j hj) (hb j hj).le) (Real.exp_pos _).le
  -- the dilated sums, with sites in the unit ball
  obtain ⟨z', hz'def⟩ : ∃ z' : ι → E d, z' = fun j => M⁻¹ • z j := ⟨_, rfl⟩
  have hz' : ∀ j ∈ S, ‖z' j‖ ≤ 1 := fun j hj => by
    rw [hz'def, norm_smul, Real.norm_of_nonneg (inv_pos.2 hM).le, inv_mul_le_iff₀ hM, mul_one]; exact hz j hj
  have hdil (g : ι → ℝ) (w : E d) : expSum S g z w = expSum S g z' (M • w) := by rw [hz'def, expSum_dilate hM]
  have q1 (z : ι → E d) (w : E d) : expSum S (fun j => b j * e j) z w / expSum S b z w - 1 = expSum S (fun j => b j * (e j - 1)) z w / expSum S b z w := by
    rw [← ed, sub_div, div_self (hpos z w).ne']
  have jet (y : E d) : JetLe k (fun y => expSum S (fun j => b j * e j) z' y / expSum S b z' y - 1) y (B * τ) := by
    have := jetLe_mean hS le_rfl hz' hb he k y
    simp only [q1]
    refine this.mono (le_of_eq ?_)
    rw [hBdef]; simp only [one_pow, inv_one]; ring
  have cd : ContDiff ℝ ∞ fun y => expSum S (fun j => b j * e j) z' y / expSum S b z' y := contDiff_expSum.div contDiff_expSum fun y => (hpos z' y).ne'
  have zero (y : E d) : |expSum S (fun j => b j * e j) z' y / expSum S b z' y - 1| ≤ τ := by
    rw [q1, abs_div, abs_of_pos (hpos z' y), div_le_iff₀ (hpos z' y)]
    refine le_trans ?_ (b1 z' y)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine ⟨?_, ?_, ?_, fun hτ1 => ?_⟩
  · refine (norm_expSum_le hz b i w).trans (le_of_eq ?_)
    congr 1; exact Finset.sum_congr rfl fun j hj => by simp only [abs_of_pos (hb j hj)]
  · refine (norm_expSum_le hz _ i w).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (b1 z w) (by positivity)
  · refine (norm_dilate_le (cd.sub contDiff_const) hM (fun w => by rw [hdil, hdil]) jet hi w).trans ?_
    calc _ = B * M ^ i * τ := by ring
      _ ≤ _ := by gcongr; linarith
  · have hF (y : E d) : 0 < expSum S (fun j => b j * e j) z' y / expSum S b z' y := by linarith [(abs_le.1 (zero y)).1]
    refine (norm_dilate_le (cd.log fun y => (hF y).ne') hM (fun w => by rw [hdil, hdil]) (jetLe_log_of_mul cd hB zero jet hτ hτ1) hi w).trans ?_
    rw [← hCdef]
    calc _ = C * M ^ i * τ := by ring
      _ ≤ _ := by gcongr; linarith

end SGF.Cut

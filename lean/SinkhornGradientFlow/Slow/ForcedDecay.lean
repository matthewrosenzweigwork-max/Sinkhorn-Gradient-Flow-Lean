module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # A finite linear system with a nonnegative compression (l. 18262–18284)

`y' = -A y + f`, where the range of `A` is in the kernel of the projection `P` and `A` is nonnegative on that kernel. The
solution grows at most linearly in time. -/

public section

open Set Filter Topology

noncomputable section

namespace SGF.SlowText.Data

/-- the square root of a function with `N' ≤ 2 c √N` grows at most linearly -/
theorem sqrt_growth {N N' : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T) (hN : ∀ u ∈ Icc 0 T, 0 ≤ N u) (hd : ∀ u ∈ Icc 0 T, HasDerivWithinAt N (N' u) (Icc 0 T) u)
    (h : ∀ u ∈ Icc 0 T, N' u ≤ 2 * c * √(N u)) (hc : 0 ≤ c) : √(N T) ≤ √(N 0) + c * T := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have p : ∀ u ∈ Icc 0 T, 0 < N u + δ ^ 2 := fun u hu => add_pos_of_nonneg_of_pos (hN u hu) (pow_pos hδ 2)
  have d : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => √(N u + δ ^ 2)) (N' u / (2 * √(N u + δ ^ 2))) (Icc 0 T) u := fun u hu => ((hd u hu).add_const _).sqrt (p u hu).ne'
  have b : ∀ u ∈ Icc 0 T, N' u / (2 * √(N u + δ ^ 2)) ≤ c := fun u hu => by
    have q := Real.sqrt_pos.2 (p u hu)
    rw [div_le_iff₀ (by positivity)]
    calc N' u ≤ 2 * c * √(N u) := h u hu
      _ ≤ 2 * c * √(N u + δ ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))) (by positivity)
      _ = _ := by ring
  have m := image_le_of_deriv_right_le_deriv_boundary (f := fun u => √(N u + δ ^ 2)) (f' := fun u => N' u / (2 * √(N u + δ ^ 2))) (a := 0) (b := T)
    (B := fun u => √(N 0 + δ ^ 2) + c * u) (B' := fun _ => c) (fun u hu => (d u hu).continuousWithinAt)
    (fun u hu => (d u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)) (by simp) (by fun_prop)
    (fun u _ => (((hasDerivAt_id u).const_mul c).const_add _).hasDerivWithinAt.congr_deriv (mul_one c)) (fun u hu => b u ⟨hu.1, hu.2.le⟩) ⟨hT, le_rfl⟩
  have h0 := hN 0 ⟨le_rfl, hT⟩
  calc √(N T) ≤ √(N T + δ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ √(N 0 + δ ^ 2) + c * T := m
    _ ≤ √(N 0) + δ + c * T := by
        refine add_le_add (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) le_rfl
        nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (N 0)]
    _ = _ := by ring

variable {ι : Type*} [Fintype ι]

/-- weighted Cauchy–Schwarz inequality with a bound of the second factor -/
theorem weighted_cs {m : ι → ℝ} (hm : ∀ j, 0 ≤ m j) (z g : ι → ℝ) {c : ℝ} (hg : ∀ j, |g j| ≤ c) (hc : 0 ≤ c) :
    ∑ j, m j * (z j * g j) ≤ √(∑ j, m j) * c * √(∑ j, m j * z j ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => √(m j) * z j) (fun j => √(m j) * g j)
  have e1 : ∀ j, √(m j) * z j * (√(m j) * g j) = m j * (z j * g j) := fun j => by
    calc _ = √(m j) * √(m j) * (z j * g j) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hm j)]
  have e2 : ∀ x : ι → ℝ, ∀ j, (√(m j) * x j) ^ 2 = m j * x j ^ 2 := fun x j => by rw [mul_pow, Real.sq_sqrt (hm j)]
  simp only [e1, e2] at h
  refine h.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (Finset.sum_nonneg fun j _ => hm j)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hm j)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hg j) 2

/-- a nonnegative system with source grows at most linearly in the weighted norm -/
theorem weighted_growth {m : ι → ℝ} (hm : ∀ j, 0 ≤ m j) {z g a : ℝ → ι → ℝ} {c T : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    (hd : ∀ u ∈ Icc 0 T, HasDerivWithinAt z (-a u + g u) (Icc 0 T) u) (ha : ∀ u ∈ Icc 0 T, 0 ≤ ∑ j, m j * (z u j * a u j)) (hg : ∀ u ∈ Icc 0 T, ∀ j, |g u j| ≤ c) :
    √(∑ j, m j * z T j ^ 2) ≤ √(∑ j, m j * z 0 j ^ 2) + √(∑ j, m j) * c * T := by
  refine sqrt_growth (N := fun u => ∑ j, m j * z u j ^ 2) (N' := fun u => 2 * (-∑ j, m j * (z u j * a u j) + ∑ j, m j * (z u j * g u j))) hT
    (fun u _ => Finset.sum_nonneg fun j _ => mul_nonneg (hm j) (sq_nonneg _)) (fun u hu => ?_) (fun u hu => ?_) (mul_nonneg (Real.sqrt_nonneg _) hc)
  · have h1 : ∀ j ∈ (Finset.univ : Finset ι), HasDerivWithinAt (fun u => m j * z u j ^ 2) (m j * (((2 : ℕ) : ℝ) * z u j ^ (2 - 1) * (-a u j + g u j))) (Icc 0 T) u := fun j _ =>
      (((hasDerivWithinAt_pi.1 (hd u hu) j).fun_pow 2).const_mul (m j)).congr_deriv rfl
    refine (HasDerivWithinAt.fun_sum h1).congr_deriv ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  · have h1 := weighted_cs hm (z u) (g u) (hg u hu) hc
    have h2 := ha u hu
    calc _ ≤ 2 * (√(∑ j, m j) * c * √(∑ j, m j * z u j ^ 2)) := by linarith
      _ = _ := by ring

/-- **l. 18262–18280** in general form: linear growth for `y' = -A y + f` -/
theorem forced_decay {m : ι → ℝ} (hm : ∀ j, 0 < m j) (A P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hPA : ∀ y, P (A y) = 0) (hPP : ∀ y, P (P y) = P y)
    (hA : ∀ z, P z = 0 → 0 ≤ ∑ j, m j * (z j * A z j)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (T B ε : ℝ) (y f : ℝ → ι → ℝ), 0 ≤ T → 0 ≤ ε →
    (∀ u ∈ Icc 0 T, HasDerivWithinAt y (-A (y u) + f u) (Icc 0 T) u) → (∀ u ∈ Icc 0 T, ‖f u‖ ≤ ε) → ‖y 0‖ ≤ B →
      ‖y T‖ ≤ C * (1 + T) * B + C * (1 + T) ^ 2 * ε := by
  set A' := LinearMap.toContinuousLinearMap A with hA'
  set P' := LinearMap.toContinuousLinearMap P with hP'
  have eA : ∀ y, A' y = A y := fun y => rfl
  have eP : ∀ y, P' y = P y := fun y => rfl
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ ∀ y, ‖A y‖ ≤ a * ‖y‖ := ⟨‖A'‖, norm_nonneg _, fun y => eA y ▸ A'.le_opNorm y⟩
  obtain ⟨p, p0, hp⟩ : ∃ p : ℝ, 0 ≤ p ∧ ∀ y, ‖P y‖ ≤ p * ‖y‖ := ⟨‖P'‖, norm_nonneg _, fun y => eP y ▸ P'.le_opNorm y⟩
  set μ := √(∑ j, m j) with hμ
  have μ0 : 0 ≤ μ := Real.sqrt_nonneg _
  set κ := ∑ j, (√(m j))⁻¹ with hκ
  have κ0 : 0 ≤ κ := Finset.sum_nonneg fun j _ => inv_nonneg.2 (Real.sqrt_nonneg _)
  refine ⟨κ * μ * (1 + p) + κ * μ * (a * p) + p + κ * μ * (a * p + 1 + p), by positivity, fun T B ε y f hT hε hy hf hB => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans hB
  -- the constant part
  set q : ℝ → ι → ℝ := fun u => P (y u) with hq
  have dq : ∀ u ∈ Icc 0 T, HasDerivWithinAt q (P (f u)) (Icc 0 T) u := fun u hu => by
    have h1 := P'.hasFDerivAt.comp_hasDerivWithinAt u (hy u hu)
    refine h1.congr_deriv ?_
    rw [eP, map_add, map_neg, hPA, neg_zero, zero_add]
  have bq : ∀ u ∈ Icc 0 T, ‖q u‖ ≤ p * B + p * ε * T := fun u hu => by
    have h1 := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le dq (fun v hv => (hp _).trans (mul_le_mul_of_nonneg_left (hf v hv) p0)) ⟨le_rfl, hT⟩ hu
    rw [sub_zero, Real.norm_of_nonneg hu.1] at h1
    have h2 : ‖q 0‖ ≤ p * B := (hp _).trans (mul_le_mul_of_nonneg_left hB p0)
    calc ‖q u‖ = ‖(q u - q 0) + q 0‖ := by rw [sub_add_cancel]
      _ ≤ p * ε * u + p * B := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hu.2 (mul_nonneg p0 hε)]
  -- the rest
  set z : ℝ → ι → ℝ := fun u => y u - q u with hz
  have Pz : ∀ u, P (z u) = 0 := fun u => by simp only [hz, hq, map_sub, hPP, sub_self]
  have dz : ∀ u ∈ Icc 0 T, HasDerivWithinAt z (-A (z u) + (-A (q u) + f u - P (f u))) (Icc 0 T) u := fun u hu => by
    refine ((hy u hu).sub (dq u hu)).congr_deriv ?_
    simp only [hz, map_sub]
    abel
  set c := a * (p * B + p * ε * T) + ε + p * ε with hc
  have c0 : 0 ≤ c := by positivity
  have bg : ∀ u ∈ Icc 0 T, ∀ j, |(-A (q u) + f u - P (f u)) j| ≤ c := fun u hu j => by
    refine (norm_le_pi_norm (-A (q u) + f u - P (f u)) j).trans ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ (hf u hu))) ((hp _).trans (mul_le_mul_of_nonneg_left (hf u hu) p0))))
    rw [norm_neg]
    exact (ha _).trans (mul_le_mul_of_nonneg_left (bq u hu) a0)
  have gr := weighted_growth (fun j => (hm j).le) hT c0 dz (fun u _ => hA _ (Pz u)) bg
  have z0 : √(∑ j, m j * z 0 j ^ 2) ≤ μ * ((1 + p) * B) := by
    have h1 : ‖z 0‖ ≤ (1 + p) * B := by
      refine (norm_sub_le _ _).trans ?_
      have h2 : ‖q 0‖ ≤ p * B := (hp _).trans (mul_le_mul_of_nonneg_left hB p0)
      linarith
    have h3 : 0 ≤ (1 + p) * B := by positivity
    rw [hμ, ← Real.sqrt_sq h3, ← Real.sqrt_mul (Finset.sum_nonneg fun j _ => (hm j).le)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hm j).le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (z 0) j).trans h1) 2
  have zT : ‖z T‖ ≤ κ * √(∑ j, m j * z T j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg κ0 (Real.sqrt_nonneg _))).2 fun j => ?_
    have s0 := Real.sqrt_pos.2 (hm j)
    have h1 : √(m j) * |z T j| ≤ √(∑ j, m j * z T j ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (hm j).le, sq_abs]
      exact Finset.single_le_sum (f := fun j => m j * z T j ^ 2) (fun j _ => mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ j)
    have h2 : (√(m j))⁻¹ ≤ κ := Finset.single_le_sum (f := fun j => (√(m j))⁻¹) (fun j _ => inv_nonneg.2 (Real.sqrt_nonneg _)) (Finset.mem_univ j)
    calc ‖z T j‖ = (√(m j))⁻¹ * (√(m j) * |z T j|) := by rw [inv_mul_cancel_left₀ s0.ne', Real.norm_eq_abs]
      _ ≤ _ := mul_le_mul h2 h1 (by positivity) κ0
  have fin : ‖y T‖ ≤ κ * (μ * ((1 + p) * B) + μ * c * T) + (p * B + p * ε * T) := by
    calc ‖y T‖ = ‖z T + q T‖ := by simp only [hz, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (zT.trans (mul_le_mul_of_nonneg_left (gr.trans (add_le_add z0 le_rfl)) κ0)) (bq T ⟨hT, le_rfl⟩))
  refine fin.trans ?_
  have k1 : 0 ≤ κ * μ := mul_nonneg κ0 μ0
  have T1 : T ≤ (1 + T) ^ 2 := by nlinarith
  have T2 : T ^ 2 ≤ (1 + T) ^ 2 := by nlinarith
  have e : κ * (μ * ((1 + p) * B) + μ * c * T) + (p * B + p * ε * T) =
      (κ * μ * (1 + p) * 1 + κ * μ * (a * p) * T + p * 1) * B + (κ * μ * (a * p) * T ^ 2 + κ * μ * (1 + p) * T + p * T) * ε := by rw [hc]; ring
  rw [e]
  have k2 : 0 ≤ κ * μ * (1 + p) := by positivity
  have k3 : 0 ≤ κ * μ * (a * p) := by positivity
  have k4 : 0 ≤ κ * μ * (a * p + 1 + p) := by positivity
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ B0) (mul_le_mul_of_nonneg_right ?_ hε)
  · calc _ ≤ κ * μ * (1 + p) * (1 + T) + κ * μ * (a * p) * (1 + T) + p * (1 + T) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith) k2) (mul_le_mul_of_nonneg_left (by linarith) k3)) (mul_le_mul_of_nonneg_left (by linarith) p0)
      _ = (κ * μ * (1 + p) + κ * μ * (a * p) + p) * (1 + T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · calc _ ≤ κ * μ * (a * p) * (1 + T) ^ 2 + κ * μ * (1 + p) * (1 + T) ^ 2 + p * (1 + T) ^ 2 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left T2 k3) (mul_le_mul_of_nonneg_left T1 k2)) (mul_le_mul_of_nonneg_left T1 p0)
      _ = (κ * μ * (a * p + 1 + p) + p) * (1 + T) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end SGF.SlowText.Data

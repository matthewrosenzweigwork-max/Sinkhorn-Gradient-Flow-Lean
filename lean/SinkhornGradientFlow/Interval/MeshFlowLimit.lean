module
public import SinkhornGradientFlow.Interval.MeshFlow
import Mathlib.Tactic

/-! # The mesh kernels carry `f_0` to `f_1`

For (sc:kernel), manuscript lines 11031-11094: `f_1(x) = lim ∫ K_n(x,y) f_0(y) dy` along the midpoint meshes. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace SGF

/-- the weights of the mesh for `𝒱` -/
def midpointWeight (W : ℝ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ := expWeight (1 / ((n + 1 : ℕ) : ℝ)) fun j => weightV W (midTime n j)

namespace IsHeatWeight
variable {W : ℝ → ℝ} {m C : ℝ} (h : IsHeatWeight W m C) {ψ η : ℝ → ℝ} {M : ℝ} (hψ : IsTestFn ψ η M)
include h

theorem isMeshWeight_midpointWeight (n j : ℕ) : IsMeshWeight (midpointWeight W n j) (Real.exp (1 / ((n + 1 : ℕ) : ℝ) * (1 / m))) where
  continuous := by
    have := h.continuous_weightV' ⟨((isMesh_midTime n).mem j).1.le, ((isMesh_midTime n).mem j).2.le⟩
    unfold midpointWeight expWeight; fun_prop
  pos _ := Real.exp_pos _
  le z := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (h.weightV_le ⟨((isMesh_midTime n).mem j).1.le, ((isMesh_midTime n).mem j).2.le⟩ z) (by positivity))

include hψ

/-- the comparison along the mesh -/
theorem exists_meshFlow_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ≤ δ₀ →
    Integrable (testF W ψ η 0) → ∀ x, |testF W ψ η 1 x - ∫ y, meshKernel (midTime n) (midpointWeight W n) (n + 1) x y * testF W ψ η 0 y| ≤
      Real.exp (1 / m) * (2 * (1 / ((n + 1 : ℕ) : ℝ)) * K + 2 * ε) * quadAvg (1 - m / 4) 1 x := by
  obtain ⟨K, hK0, H⟩ := h.exists_step_compose hψ
  have hm := h.convex.pos
  have hm1 := h.le_one
  refine ⟨K, hK0, fun ε hε => ?_⟩
  obtain ⟨δ₀, hδ₀, hδ₁, H⟩ := H ε hε
  refine ⟨δ₀, hδ₀, hδ₁, fun n hn hgi => ?_⟩
  set δ : ℝ := 1 / ((n + 1 : ℕ) : ℝ) with hδ
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := hn.trans hδ₁
  have hT := isMesh_midTime n
  have hw := h.isMeshWeight_midpointWeight n
  have hTj {j : ℕ} (hj : j ≤ n) : midTime n j = (j + 1 / 2) * δ := by rw [midTime_of_le hj, hδ]; push_cast; ring
  have hNδ : ((n + 1 : ℕ) : ℝ) * δ = 1 := by rw [hδ]; field_simp
  set g := testF W ψ η 0 with hg
  have hgc : Continuous g := h.continuous_testF hψ ⟨le_rfl, zero_le_one⟩
  let F : ℕ → ℝ → ℝ := fun j z => ∫ y, meshLeft (midTime n) (midpointWeight W n) j z y * g y
  let E : ℕ → ℝ := fun j => Real.exp (j * (δ * (1 / m))) * (δ * K + (j + 1) * (δ * ε))
  have hE0 (j : ℕ) : 0 ≤ E j := by positivity
  have hFc (j : ℕ) : Continuous (F j) :=
    (integral_kernelComp_heatStep one_pos (hw 0) (meshLeft_spec hT hw j).2 hgc hgi 0).1
  have F0 (z : ℝ) : F 0 z = gaussAvg g (midTime n 0) z := by
    rw [gaussAvg_eq_integral g hgc (hT.mem 0).1]; rfl
  have FS (j : ℕ) (z : ℝ) : F (j + 1) z = gaussAvg (fun y => midpointWeight W n j y * F j y) (midTime n (j + 1) - midTime n j) z :=
    (integral_kernelComp_heatStep (sub_pos.2 (hT.strictMono (Nat.lt_succ_self j))) (hw j) (meshLeft_spec hT hw j).2 hgc hgi z).2
  have key : ∀ j ≤ n, ∀ z, |testF W ψ η (midTime n j) z - F j z| ≤ E j * quadAvg (1 - m / 4) (midTime n j) z := by
    intro j
    induction j with
    | zero =>
      intro _ z
      have ht0 : midTime n 0 = δ / 2 := by rw [hTj (Nat.zero_le _)]; push_cast; ring
      have := H (δ / 2) ⟨by positivity, by linarith⟩ 0 ⟨le_rfl, zero_le_one⟩ 0 le_rfl (by linarith) g 0 hgc le_rfl
        (fun z => by simp [hg]) z
      simp only [zero_add, zero_mul, Real.exp_zero, one_mul, sub_zero, add_zero, abs_of_pos (half_pos hδ0)] at this
      rw [F0, ht0]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (quadAvg_pos (by nlinarith) z).le)
      simp only [E, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, zero_add]
      nlinarith [mul_nonneg hδ0.le hK0, mul_pos hδ0 hε]
    | succ j ih =>
      intro hj z
      have hj' : j ≤ n := (Nat.le_succ j).trans hj
      have hdiff : midTime n (j + 1) = midTime n j + δ := by rw [hTj hj, hTj hj']; push_cast; ring
      have := H δ ⟨hδ0, hn⟩ δ ⟨hδ0.le, hδ1⟩ (midTime n j) (hT.mem j).1.le (by rw [← hdiff]; exact (hT.mem _).2.le)
        (F j) (E j) (hFc j) (hE0 j) (ih hj') z
      rw [FS, hdiff, add_sub_cancel_left]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (quadAvg_pos ?_ z).le)
      · simp only [E, sub_self, abs_zero, zero_mul, add_zero, Nat.cast_succ]
        have e : Real.exp ((j + 1) * (δ * (1 / m))) = Real.exp (δ * (1 / m)) * Real.exp (j * (δ * (1 / m))) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : 1 ≤ Real.exp ((j + 1) * (δ * (1 / m))) := Real.one_le_exp (by positivity)
        have h2 : δ * ε ≤ Real.exp ((j + 1) * (δ * (1 / m))) * (δ * ε) := le_mul_of_one_le_left (by positivity) h1
        rw [← mul_assoc, ← e]
        linarith
      · have h1 : midTime n j + δ ≤ 1 := by rw [← hdiff]; exact (hT.mem _).2.le
        have h2 := (hT.mem j).1
        nlinarith
  intro x
  have hlast : midTime n n + δ / 2 = 1 := by
    rw [hTj le_rfl]; push_cast at hNδ; linarith
  have hfin := H (δ / 2) ⟨by positivity, by linarith⟩ δ ⟨hδ0.le, hδ1⟩ (midTime n n) (hT.mem n).1.le hlast.le
    (F n) (E n) (hFc n) (hE0 n) (key n le_rfl) x
  have e2 : ∫ y, meshKernel (midTime n) (midpointWeight W n) (n + 1) x y * g y =
      gaussAvg (fun y => midpointWeight W n n y * F n y) (1 - midTime n n) x :=
    (integral_kernelComp_heatStep (sub_pos.2 (hT.mem n).2) (hw n) (meshLeft_spec hT hw n).2 hgc hgi x).2
  rw [hlast] at hfin
  rw [e2, show 1 - midTime n n = δ / 2 by linarith]
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (quadAvg_pos (by linarith) x).le)
  have h3 : |δ / 2 - δ| = δ / 2 := by rw [abs_of_neg (by linarith)]; ring
  have e : Real.exp (δ * (1 / m)) * Real.exp (n * (δ * (1 / m))) = Real.exp (1 / m) := by
    rw [← Real.exp_add]; congr 1; push_cast at hNδ
    calc _ = (n + 1) * δ * (1 / m) := by ring
      _ = _ := by rw [hNδ, one_mul]
  simp only [E]
  rw [h3, ← mul_assoc, e]
  have h1 : 1 ≤ Real.exp (1 / m) := Real.one_le_exp (by positivity)
  have h4 : (n + 1) * (δ * ε) = ε := by push_cast at hNδ; rw [← mul_assoc, hNδ, one_mul]
  have h5 : δ * ε ≤ ε := mul_le_of_le_one_left hε.le hδ1
  have h6 : 0 ≤ δ * K := by positivity
  rw [h4]
  have h7 : δ / 2 * ε + δ / 2 * K ≤ Real.exp (1 / m) * (δ * K + ε) :=
    le_trans (by nlinarith) (le_mul_of_one_le_left (by positivity) h1)
  nlinarith

/-- **convergence along the mesh** -/
theorem tendsto_meshFlow (hgi : Integrable (testF W ψ η 0)) (x : ℝ) :
    Tendsto (fun n : ℕ => ∫ y, meshKernel (midTime n) (midpointWeight W n) (n + 1) x y * testF W ψ η 0 y) atTop
      (𝓝 (testF W ψ η 1 x)) := by
  obtain ⟨K, hK0, H⟩ := h.exists_meshFlow_le hψ
  have hm := h.convex.pos
  have hq : 0 < quadAvg (1 - m / 4) 1 x := quadAvg_pos (by linarith) x
  set q := quadAvg (1 - m / 4) 1 x
  have he := Real.exp_pos (1 / m)
  rw [Metric.tendsto_atTop]
  intro r hr
  set ε := r / (8 * Real.exp (1 / m) * q) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ₀, hδ₀, -, H⟩ := H ε hε0
  have hδ₁ : 0 < min δ₀ (ε / (K + 1)) := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hδ₁
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ min δ₀ (ε / (K + 1)) := by
    refine le_trans ?_ hn₀.le
    push_cast
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    gcongr
  have h2 := H n (h1.trans (min_le_left _ _)) hgi x
  have h3 : 1 / ((n + 1 : ℕ) : ℝ) * K ≤ ε := by
    have h4 := h1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  refine h2.trans_lt ?_
  calc _ ≤ Real.exp (1 / m) * (4 * ε) * q := by gcongr; linarith
    _ = r / 2 := by rw [hε]; field_simp; norm_num
    _ < r := by linarith

end IsHeatWeight
end SGF

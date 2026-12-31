module
public import SinkhornGradientFlow.Background.CutKernel

/-! # The sums over the sites are continuous in finitely many motions

Support for Section 5.4 (manuscript, l. 6537-6538, N141) and Section 8.2 (l. 10214-10220, N218). Only the finitely many retained
sites move, so the difference of two sums over the array is a finite sum, and no summability enters. -/

public section
open MeasureTheory Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Cut
open SGF.Arr

/-- sums that differ in finitely many terms -/
theorem tendsto_tsum_of_finset {ι : Type*} {f : ℕ → ι → ℝ} {f' : ι → ℝ} (F : Finset ι) (h : ∀ j ∈ F, Tendsto (fun n => f n j) atTop (𝓝 (f' j)))
    (h' : ∀ n, ∀ j ∉ F, f n j = f' j) : Tendsto (fun n => ∑' j, f n j) atTop (𝓝 (∑' j, f' j)) := by
  have hs : ∀ n, Summable fun j => f n j - f' j := fun n => summable_of_ne_finset_zero (s := F) fun j hj => by rw [h' n j hj, sub_self]
  by_cases hf : Summable f'
  · have e : ∀ n, ∑' j, f n j = ∑ j ∈ F, (f n j - f' j) + ∑' j, f' j := fun n => by
      have e1 : ∑' j, (f n j - f' j) = ∑ j ∈ F, (f n j - f' j) := tsum_eq_sum fun j hj => by rw [h' n j hj, sub_self]
      rw [← e1, ← (hs n).tsum_add hf]
      exact tsum_congr fun j => (sub_add_cancel _ _).symm
    have h1 : Tendsto (fun n => ∑ j ∈ F, (f n j - f' j)) atTop (𝓝 (∑ j ∈ F, (0 : ℝ))) :=
      tendsto_finsetSum _ fun j hj => by simpa using (h j hj).sub_const (f' j)
    simp_rw [e]
    simpa using h1.add_const (∑' j, f' j)
  · have hn : ∀ n, ¬ Summable (f n) := fun n hn => hf ((hn.sub (hs n)).congr fun j => sub_sub_cancel _ _)
    simp_rw [tsum_eq_zero_of_not_summable hf, fun n => tsum_eq_zero_of_not_summable (hn n)]
    exact tendsto_const_nhds

variable {d N : ℕ} {𝓛 : Submodule ℤ (E d)} {om : Fin N → ℝ} {w : Fin N → E d} {a : ℝ} {F : Finset (Fin N × 𝓛)} {X : ℕ → Fin N × 𝓛 → E d} {Y : Fin N × 𝓛 → E d}

theorem tendsto_sites (hX : ∀ n, ∀ j ∉ F, X n j = 0) (hY : ∀ j ∉ F, Y j = 0) (hXY : ∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) {f : E d → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∑' j, mass 𝓛 om a j * f (pos 𝓛 w a j + X n j)) atTop (𝓝 (∑' j, mass 𝓛 om a j * f (pos 𝓛 w a j + Y j))) :=
  tendsto_tsum_of_finset F (fun j _ => ((hf.tendsto _).comp ((hXY j).const_add _)).const_mul _) fun n j hj => by rw [hX n j hj, hY j hj]

theorem tendsto_smooth {φ : E d → ℝ} {s s' : ℝ} (hφ : IsSymbol φ s s') (ha : 0 < a) (hX : ∀ n, ∀ j ∉ F, X n j = 0) (hY : ∀ j ∉ F, Y j = 0)
    (hXY : ∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) (y : E d) : Tendsto (fun n => smooth φ om w a (X n) y) atTop (𝓝 (smooth φ om w a Y y)) := by
  have h := (contDiff_ker hφ ha).continuous
  exact tendsto_sites hX hY hXY (f := fun z => ker φ a (y - z)) (by fun_prop)

theorem continuous_g : Continuous (g : E d → ℝ) := by unfold g; fun_prop

theorem tendsto_heatSum {u : E d → ℝ} (hu : Continuous u) (hX : ∀ n, ∀ j ∉ F, X n j = 0) (hY : ∀ j ∉ F, Y j = 0)
    (hXY : ∀ j, Tendsto (fun n => X n j) atTop (𝓝 (Y j))) (y : E d) : Tendsto (fun n => heatSum u om w a (X n) y) atTop (𝓝 (heatSum u om w a Y y)) := by
  have h := continuous_g (d := d)
  exact tendsto_sites hX hY hXY (f := fun z => u z * g (y - z)) (by fun_prop)

theorem integrable_ker {ψ : E d → ℝ} {q q' : ℝ} (hψ : IsSymbol ψ q q') (ha : 0 < a) : Integrable (ker ψ a) := by
  obtain ⟨C, hC, h⟩ := ker_abs_le hψ (d + 1)
  have h1 : Integrable fun x : E d => (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ)) := integrable_one_add_norm (by simp)
  have h2 := (h1.comp_smul (R := a⁻¹) (inv_pos.2 ha).ne').const_mul (C * a⁻¹ ^ d)
  refine h2.mono' (contDiff_ker hψ ha).continuous.aestronglyMeasurable (ae_of_all _ fun x => (h a ha x).trans_eq ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 ha).le, inv_mul_eq_div, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow (1 + _)]

/-- the cutoff in frequency is continuous for bounded pointwise convergence -/
theorem tendsto_cutoff {ψ : E d → ℝ} {q q' : ℝ} (hψ : IsSymbol ψ q q') (ha : 0 < a) {ρ : ℕ → E d → ℝ} {ρ' : E d → ℝ} {B : ℝ} (hm : ∀ n, Continuous (ρ n))
    (hB : ∀ n x, |ρ n x| ≤ B) (h : ∀ x, Tendsto (fun n => ρ n x) atTop (𝓝 (ρ' x))) (y : E d) :
    Tendsto (fun n => ∫ x, ker ψ a (y - x) * ρ n x) atTop (𝓝 (∫ x, ker ψ a (y - x) * ρ' x)) := by
  have h1 := (integrable_ker hψ ha).comp_sub_left y
  refine tendsto_integral_of_dominated_convergence (fun x => ‖ker ψ a (y - x)‖ * B) (fun n => h1.1.mul (hm n).aestronglyMeasurable) (h1.norm.mul_const _)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (h x).const_mul _)
  rw [norm_mul]; gcongr; exact hB n x
end SGF.Cut

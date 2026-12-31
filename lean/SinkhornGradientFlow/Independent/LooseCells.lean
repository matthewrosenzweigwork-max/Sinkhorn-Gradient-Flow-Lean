module
public import SinkhornGradientFlow.Independent.LooseClass
public import SinkhornGradientFlow.Quantizer.MovingCuts
import Mathlib.Analysis.Convex.Deriv

/-! # N300: integrals over the cells when the target varies (manuscript, l. 13507–13521)

The densities have one Gaussian bound, so `∫ (1 + x²) |p_i - p| → 0`. Hence the mass, the mean and the error of a cell converge
if the endpoints do, also along every finer filter. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section

namespace SGF.LimitText

/-- convergence of targets in the class, as obtained in `loose_compact` -/
structure Conv (U : ℕ → ℝ → ℝ) (p : ℕ → PTwo ℝ) (U₀ : ℝ → ℝ) (p₀ : PTwo ℝ) : Prop where
  loose : ∀ i, IsLoose (U i) (p i)
  limit : IsLoose U₀ p₀
  potential : TendstoLocallyUniformly U U₀ atTop
  law : Tendsto (fun i => wassersteinEDist 4 (p i).meas p₀.meas) atTop (𝓝 0)

theorem IsLoose.strictConvexOn {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p) : StrictConvexOn ℝ univ U :=
  StrictMono.strictConvexOn_univ_of_deriv h.contDiff.continuous fun x y hxy => by linarith [(h.deriv_sub hxy.le).1]

theorem IsLoose.setIntegral {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p) (F : ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ y in A, F y ∂p.meas = ∫ y in A, Real.exp (-U y) * F y := by
  rw [show p.meas = _ from h.potential, setIntegral_tilted' _ _ hA]
  simp only [h.mass, div_one, smul_eq_mul]

theorem IsLoose.integrable {U : ℝ → ℝ} {p : PTwo ℝ} (h : IsLoose U p) {F : ℝ → ℝ} (hF : Continuous F) (hb : ∀ x, |F x| ≤ 1 + x ^ 2) :
    Integrable fun y => Real.exp (-U y) * F y := by
  obtain ⟨c, C, hc, hC, hB⟩ := loose_bounds
  have h1 : Integrable fun x : ℝ => C * (x ^ 0 * Real.exp (-(c * x ^ 2)) + x ^ 2 * Real.exp (-(c * x ^ 2))) :=
    ((integrable_pow_gauss hc 0).add (integrable_pow_gauss hc 2)).const_mul C
  have hc' := h.contDiff.continuous
  refine h1.mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  refine (mul_le_mul ((hB U p h).2.2 x) (hb x) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

namespace Conv

variable {U : ℕ → ℝ → ℝ} {p : ℕ → PTwo ℝ} {U₀ : ℝ → ℝ} {p₀ : PTwo ℝ} (h : Conv U p U₀ p₀)
include h

theorem tendsto_gap : Tendsto (fun i => ∫ x, (1 + x ^ 2) * |Real.exp (-U i x) - Real.exp (-U₀ x)|) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, hB⟩ := loose_bounds
  have h1 : Integrable fun x : ℝ => 2 * C * (x ^ 0 * Real.exp (-(c * x ^ 2)) + x ^ 2 * Real.exp (-(c * x ^ 2))) :=
    ((integrable_pow_gauss hc 0).add (integrable_pow_gauss hc 2)).const_mul (2 * C)
  have hc0 := h.limit.contDiff.continuous
  have key := tendsto_integral_of_dominated_convergence (F := fun i x => (1 + x ^ 2) * |Real.exp (-U i x) - Real.exp (-U₀ x)|)
    (f := fun _ => 0) _ (fun i => ?_) h1 (fun i => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · simpa only [integral_zero] using key
  · have := (h.loose i).contDiff.continuous
    fun_prop
  · have k1 := (hB _ _ (h.loose i)).2.2 x
    have k2 := (hB _ _ h.limit).2.2 x
    have k3 : |Real.exp (-U i x) - Real.exp (-U₀ x)| ≤ 2 * C * Real.exp (-(c * x ^ 2)) := by
      rw [abs_le]; constructor <;> linarith [Real.exp_pos (-U i x), Real.exp_pos (-U₀ x)]
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + x ^ 2)]
    refine (mul_le_mul_of_nonneg_left k3 (by positivity)).trans (le_of_eq ?_)
    ring
  · have k1 : Tendsto (fun i => U i x) atTop (𝓝 (U₀ x)) := (h.potential.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    have k2 := (((Real.continuous_exp.tendsto _).comp k1.neg).sub_const (Real.exp (-U₀ x))).abs.const_mul (1 + x ^ 2)
    simpa using k2

theorem abs_setIntegral_sub_le {F : ℝ → ℝ} (hF : Continuous F) (hb : ∀ x, |F x| ≤ 1 + x ^ 2) (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    |∫ y in A, F y ∂(p i).meas - ∫ y in A, F y ∂p₀.meas| ≤ ∫ x, (1 + x ^ 2) * |Real.exp (-U i x) - Real.exp (-U₀ x)| := by
  have i1 := (h.loose i).integrable hF hb
  have i2 := h.limit.integrable hF hb
  rw [(h.loose i).setIntegral F hA, h.limit.setIntegral F hA, ← integral_sub i1.integrableOn i2.integrableOn]
  have i3 : Integrable fun x : ℝ => (1 + x ^ 2) * |Real.exp (-U i x) - Real.exp (-U₀ x)| := by
    have hF' : Continuous fun x : ℝ => 1 + x ^ 2 := by fun_prop
    have hb' (x : ℝ) : |1 + x ^ 2| ≤ 1 + x ^ 2 := (abs_of_nonneg (by positivity)).le
    refine ((((h.loose i).integrable hF' hb').sub (h.limit.integrable hF' hb')).abs).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + x ^ 2), mul_comm]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (i1.sub i2).norm.integrableOn i3.integrableOn hA fun x _ => ?_).trans
    (setIntegral_le_integral i3 (.of_forall fun x => by positivity)))
  simp only [Pi.sub_apply]
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)

/-- integrals over a cell converge with the endpoints and the target -/
theorem tendsto_setIntegral {F : ℝ → ℝ} (hF : Continuous F) (hb : ∀ x, |F x| ≤ 1 + x ^ 2) {g : Filter ℕ} (hg : g ≤ atTop) {u v : ℕ → EReal}
    {u₀ v₀ : EReal} (hu : Tendsto u g (𝓝 u₀)) (hv : Tendsto v g (𝓝 v₀)) (huv : ∀ᶠ i in g, u i ≤ v i) (h0 : u₀ ≤ v₀) :
    Tendsto (fun i => ∫ y in cell (u i) (v i), F y ∂(p i).meas) g (𝓝 (∫ y in cell u₀ v₀, F y ∂p₀.meas)) := by
  have iF : Integrable F p₀.meas := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (integrable_sq_PTwo p₀ 0)) hF.aestronglyMeasurable (.of_forall fun x => ?_)
    simpa using hb x
  have k1 := (h.limit.potential.continuousOn_setIntegral_cell iF (u₀, v₀) h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu.prodMk_nhds hv, huv⟩)
  have k2 : Tendsto (fun i => ∫ y in cell (u i) (v i), F y ∂(p i).meas - ∫ y in cell (u i) (v i), F y ∂p₀.meas) g (𝓝 0) :=
    squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact h.abs_setIntegral_sub_le hF hb i (measurableSet_cell _ _)) (h.tendsto_gap.mono_left hg)
  refine (k2.add k1).congr' (.of_forall fun i => ?_) |>.trans (by rw [zero_add])
  simp

theorem tendsto_real_cell {g : Filter ℕ} (hg : g ≤ atTop) {u v : ℕ → EReal} {u₀ v₀ : EReal} (hu : Tendsto u g (𝓝 u₀)) (hv : Tendsto v g (𝓝 v₀))
    (huv : ∀ᶠ i in g, u i ≤ v i) (h0 : u₀ ≤ v₀) : Tendsto (fun i => (p i).meas.real (cell (u i) (v i))) g (𝓝 (p₀.meas.real (cell u₀ v₀))) := by
  have := h.tendsto_setIntegral (F := fun _ => 1) continuous_const (fun x => by simp [sq_nonneg]) hg hu hv huv h0
  simpa using this

theorem tendsto_cellMean {g : Filter ℕ} (hg : g ≤ atTop) {u v : ℕ → EReal} {u₀ v₀ : EReal} (hu : Tendsto u g (𝓝 u₀)) (hv : Tendsto v g (𝓝 v₀))
    (huv : ∀ᶠ i in g, u i ≤ v i) (h0 : u₀ < v₀) : Tendsto (fun i => cellMean (p i).meas (u i) (v i)) g (𝓝 (cellMean p₀.meas u₀ v₀)) := by
  refine ((h.tendsto_real_cell hg hu hv huv h0.le).inv₀ (h.limit.potential.cell_pos h0).ne').mul
    (h.tendsto_setIntegral continuous_id (fun x => ?_) hg hu hv huv h0.le)
  rw [abs_le]; constructor <;> simp only [id] <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]

theorem tendsto_cellError {g : Filter ℕ} (hg : g ≤ atTop) {u v : ℕ → EReal} {u₀ v₀ : EReal} (hu : Tendsto u g (𝓝 u₀)) (hv : Tendsto v g (𝓝 v₀))
    (huv : ∀ᶠ i in g, u i ≤ v i) (h0 : u₀ ≤ v₀) : Tendsto (fun i => cellError (p i).meas (u i) (v i)) g (𝓝 (cellError p₀.meas u₀ v₀)) := by
  have h2 := h.tendsto_setIntegral (F := fun y => (y - 0) ^ 2) (by fun_prop) (fun x => by simp [abs_of_nonneg (sq_nonneg x)]) hg hu hv huv h0
  rcases h0.eq_or_lt with rfl | h1
  · simp only [cellError_self, cell_eq_empty le_rfl, Measure.restrict_empty, integral_zero_measure] at h2 ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun x => cellError_nonneg _ _ _) ?_
    exact huv.mono fun i hi => (h.loose i).potential.cellError_le hi 0
  · have k {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U) {a b : EReal} (hx : a ≤ b) : cellError p.meas a b =
        ∫ y in cell a b, (y - 0) ^ 2 ∂p.meas - p.meas.real (cell a b) * cellMean p.meas a b ^ 2 := by
      rw [hp.setIntegral_sq_sub hx 0]; ring
    rw [k h.limit.potential h0]
    refine Tendsto.congr' (huv.mono fun i hi => (k (h.loose i).potential hi).symm) ?_
    exact h2.sub ((h.tendsto_real_cell hg hu hv huv h0).mul ((h.tendsto_cellMean hg hu hv huv h1).pow 2))

theorem tendsto_rankOf {g : Filter ℕ} (hg : g ≤ atTop) {u : ℕ → EReal} {u₀ : EReal} (hu : Tendsto u g (𝓝 u₀)) :
    Tendsto (fun i => rankOf (p i).meas (u i)) g (𝓝 (rankOf p₀.meas u₀)) := by
  rw [h.limit.potential.rankOf_eq]
  exact (h.tendsto_real_cell hg tendsto_const_nhds hu (.of_forall fun _ => bot_le) bot_le).congr fun i => ((h.loose i).potential.rankOf_eq _).symm

/-- convergence of the ranks implies convergence of the points -/
theorem tendsto_of_rankOf {x : ℕ → EReal} {x₀ : EReal} (hx : Tendsto (fun i => rankOf (p i).meas (x i)) atTop (𝓝 (rankOf p₀.meas x₀))) :
    Tendsto x atTop (𝓝 x₀) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (g.map x) (by simp)
  have hy' : Tendsto x g (𝓝 y) := hy
  have := tendsto_nhds_unique (h.tendsto_rankOf hg hy') (hx.mono_left hg)
  rwa [h.limit.potential.strictMono_rankOf.injective this] at hy'

end Conv

end SGF.LimitText

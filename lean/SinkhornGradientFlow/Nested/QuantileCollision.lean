module
public import SinkhornGradientFlow.Ranks.QuantileMap

/-! N156 (sc:collision), l. 8064–8068 of the manuscript: the two quantiles and their difference. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
noncomputable section
namespace SGF

/-- **(sc:collision)**, l. 8064–8068, all three limits: `X_{r_t}(u), X_{r_t}(v) → x` and `D_t = X_{r_t}(v) - X_{r_t}(u) → 0` for ranks `u`, `v` in the
interval `J_x` of the atom `x`; the filter covers continuous and discrete time -/
theorem quantile_collision {ι : Type*} {l : Filter ι} {r : ι → ProbabilityMeasure ℝ} {s : ProbabilityMeasure ℝ} (hr : Tendsto r l (𝓝 s)) {x u v : ℝ}
    (hu : u ∈ Ioo ((s : Measure ℝ).real (Iio x)) ((s : Measure ℝ).real (Iic x))) (hv : v ∈ Ioo ((s : Measure ℝ).real (Iio x)) ((s : Measure ℝ).real (Iic x))) :
    Tendsto (fun i => (r i : Measure ℝ).quantile u) l (𝓝 x) ∧ Tendsto (fun i => (r i : Measure ℝ).quantile v) l (𝓝 x) ∧
      Tendsto (fun i => (r i : Measure ℝ).quantile v - (r i : Measure ℝ).quantile u) l (𝓝 0) :=
  ⟨tendsto_quantile_atom hr hu, tendsto_quantile_atom hr hv, by simpa using (tendsto_quantile_atom hr hv).sub (tendsto_quantile_atom hr hu)⟩

end SGF

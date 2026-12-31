module
public import SinkhornGradientFlow.Flow.ProductPlan
public import SinkhornGradientFlow.Plans.OptimalPlan

/-! # The optimal plan of product laws

Manuscript lines 4843–4850: `π_{q,p} = ⊗ π_{r_i,s_i}` for `q = ⊗ r_i` and `p = ⊗ s_i`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {r s : Fin d → PTwo ℝ}

/-- a family of pairs of reals as a pair of vectors -/
def pairLp (w : Fin d → ℝ × ℝ) : E d × E d := (WithLp.toLp 2 fun i => (w i).1, WithLp.toLp 2 fun i => (w i).2)

theorem measurable_pairLp : Measurable (pairLp : (Fin d → ℝ × ℝ) → E d × E d) :=
  (measurable_toLp_pi.comp (by fun_prop : Measurable fun w : Fin d → ℝ × ℝ => fun i => (w i).1)).prodMk
    (measurable_toLp_pi.comp (by fun_prop : Measurable fun w : Fin d → ℝ × ℝ => fun i => (w i).2))

theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) {F : X → Y}
    (hF : Measurable F) {u : Y → ℝ≥0∞} (hu : Measurable u) :
    (μ.withDensity fun x => u (F x)).map F = (μ.map F).withDensity u := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hF hA, withDensity_apply _ (hF hA), withDensity_apply _ hA, setLIntegral_map hA hu hF]

theorem map_pairLp_prod (r s : Fin d → PTwo ℝ) :
    (Measure.pi fun i => (r i).meas.prod (s i).meas).map pairLp = (piLaw r).meas.prod (piLaw s).meas := by
  have h := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun i => (r i).meas) fun i => (s i).meas).map_eq
  rw [piLaw_meas, piLaw_meas, Measure.map_prod_map _ _ measurable_toLp_pi measurable_toLp_pi, ← h,
    Measure.map_map (measurable_toLp_pi.prodMap measurable_toLp_pi) (MeasurableEquiv.measurable _)]
  rfl

/-- **the optimal plan of the products is the product of the optimal plans** -/
theorem IsOptimalPlan.piLaw {π : Fin d → Measure (ℝ × ℝ)} (h : ∀ i, IsOptimalPlan ε (r i) (s i) (π i)) :
    IsOptimalPlan ε (piLaw r) (piLaw s) ((Measure.pi π).map pairLp) := by
  choose f g hfg using fun i => exists_isDualPair ε (r i) (s i)
  have hf (i : Fin d) := (hfg i).measurable_left
  have hg (i : Fin d) := (hfg i).measurable_right
  have hπ (i : Fin d) : π i = ((r i).meas.prod (s i).meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f i z.1 - g i z.2) / ε.1)) :=
    (existsUnique_optimalPlan ε (r i) (s i)).unique (h i) (hfg i).isOptimalPlan
  have hs (i : Fin d) : SigmaFinite (((r i).meas.prod (s i).meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f i z.1 - g i z.2) / ε.1))) := by
    refine SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  have hD := IsDualPair.piLaw hfg
  have key : (Measure.pi π).map pairLp = ((SGF.piLaw r).meas.prod (SGF.piLaw s).meas).withDensity fun z =>
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - ∑ i, f i (z.1 i) - ∑ i, g i (z.2 i)) / ε.1)) := by
    have hm (i : Fin d) : Measurable fun z : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - f i z.1 - g i z.2) / ε.1)) := by fun_prop
    rw [show π = _ from funext hπ, pi_withDensity _ hm, ← map_pairLp_prod,
      ← map_withDensity_comp _ measurable_pairLp (by fun_prop)]
    congr 2; funext w
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    exact congrArg ENNReal.ofReal (exp_sum_split ε f g (pairLp w).1 fun i => (w i).2).symm
  rw [key]
  exact hD.isOptimalPlan

end SGF

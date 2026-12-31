module
public import SinkhornGradientFlow.Comparison.HeatSemigroup
import Mathlib.Tactic

/-! # The mesh kernel and the Brownian bridge

Appendix A.2 (`sc:bridge`) of the manuscript, lines 11117–11135: the kernel of heat steps and weights along a mesh is
`g₁(x - y)` times the expectation, over the Brownian bridge from `y` to `x`, of the product of the weights along the
path. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set unitInterval
open scoped ENNReal NNReal

namespace SGF

/-- the value at time `s` of a path on `[0,∞)`, for real `s` -/
@[expose] noncomputable def pathAt (s : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ := ω s.toNNReal

theorem measurable_pathAt (s : ℝ) : Measurable (pathAt s) := ContinuousMap.measurable_eval _

theorem lintegral_gaussian_add {a : ℝ} (ha : 0 < a) (z : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (z + u) ∂gaussianReal 0 a.toNNReal = ∫⁻ x, f x * ENNReal.ofReal (heatPair a x z) := by
  have h1 : (gaussianReal 0 a.toNNReal).map (fun u => z + u) = gaussianReal z a.toNNReal := by
    rw [gaussianReal_map_const_add, zero_add]
  have hv : a.toNNReal ≠ 0 := (Real.toNNReal_pos.2 ha).ne'
  rw [← lintegral_map hf (by fun_prop), h1, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, mul_comm, heatPair_eq_gaussianPDFReal ha.le, gaussianPDF]

/-- the product of the weights at the times before `t j`, along the path from `y` -/
@[expose] noncomputable def pathWeight (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (y : ℝ) (j : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range j, ENNReal.ofReal (w i (y + pathAt (t i) ω))

variable {t : ℕ → ℝ} (ht : IsMesh t) {w : ℕ → ℝ → ℝ} {b : ℝ} (hw : ∀ j, IsMeshWeight (w j) b)
include ht hw

/-- one step after time `t j` -/
theorem lintegral_step (y : ℝ) (j : ℕ) {s : ℝ} (hs : t j < s) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (ih : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ ω, g (y + pathAt (t j) ω) * pathWeight t w y j ω ∂wienerMeasure =
      ∫⁻ z, g z * ENNReal.ofReal (meshLeft t w j z y)) :
    ∫⁻ ω, f (y + pathAt s ω) * pathWeight t w y (j + 1) ω ∂wienerMeasure =
      ∫⁻ x, f x * ENNReal.ofReal (kernelComp (heatStep (s - t j) (w j)) (meshLeft t w j) x y) := by
  have hB := isPreBrownianReal_eval_wienerMeasure
  have ha : 0 < s - t j := sub_pos.2 hs
  have ht0 := (ht.mem j).1
  set r : ℝ≥0 := (t j).toNNReal with hr
  have hsr : r + (s - t j).toNNReal = s.toNNReal := by
    rw [hr, ← Real.toNNReal_add ht0.le ha.le]; congr 1; ring
  -- the increment and the past
  let Δ : C(ℝ≥0, ℝ) → ℝ := fun ω => ω s.toNNReal - ω r
  let V : C(ℝ≥0, ℝ) → (Iic r → ℝ) := fun ω u => ω u
  have hΔ : Measurable Δ := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hV : Measurable V := measurable_pi_iff.2 fun u => ContinuousMap.measurable_eval _
  have hind : IndepFun Δ V wienerMeasure := by
    have hp : Measurable fun p : ℝ≥0 → ℝ => p (s - t j).toNNReal := measurable_pi_apply _
    have h1 := (hB.indepFun_shift r).comp hp measurable_id
    have h2 : (fun p : ℝ≥0 → ℝ => p (s - t j).toNNReal) ∘
        (fun (ω : C(ℝ≥0, ℝ)) (u : ℝ≥0) => ω (r + u) - ω r) = Δ := by
      funext ω; simp only [Function.comp, Δ, hsr]
    rw [h2] at h1
    exact h1
  have hlaw : wienerMeasure.map Δ = gaussianReal 0 (s - t j).toNNReal := by
    have := ((hB.shift r).hasLaw_eval (s - t j).toNNReal).map_eq
    simp only [hsr] at this
    exact this
  -- the weights as a function of the past
  have hti (i : ℕ) (hi : i ≤ j) : (t i).toNNReal ∈ Iic r := Real.toNNReal_le_toNNReal (ht.strictMono.monotone hi)
  let G : (Iic r → ℝ) → ℝ≥0∞ := fun v => ∏ i ∈ (Finset.range (j + 1)).attach,
    ENNReal.ofReal (w i.1 (y + v ⟨(t i.1).toNNReal, hti i.1 (Finset.mem_range_succ_iff.1 i.2)⟩))
  have hG : Measurable G := Finset.measurable_fun_prod _ fun i _ =>
    ((hw i.1).continuous.measurable.comp (measurable_const.add (measurable_pi_apply _))).ennreal_ofReal
  have hGV (ω) : G (V ω) = pathWeight t w y (j + 1) ω := by
    simp only [G, V, pathWeight]
    exact Finset.prod_attach (Finset.range (j + 1)) fun i => ENNReal.ofReal (w i (y + pathAt (t i) ω))
  let e : (Iic r → ℝ) → ℝ := fun v => y + v ⟨r, le_rfl⟩
  have he : Measurable e := measurable_const.add (measurable_pi_apply _)
  let F : ℝ × (Iic r → ℝ) → ℝ≥0∞ := fun p => f (e p.2 + p.1) * G p.2
  have hF : Measurable F := (hf.comp ((he.comp measurable_snd).add measurable_fst)).mul (hG.comp measurable_snd)
  have h1 : ∫⁻ ω, f (y + pathAt s ω) * pathWeight t w y (j + 1) ω ∂wienerMeasure =
      ∫⁻ ω, F (Δ ω, V ω) ∂wienerMeasure := by
    refine lintegral_congr fun ω => ?_
    simp only [F, hGV, e, V, Δ, pathAt]
    congr 2; ring
  have h2 : ∫⁻ ω, F (Δ ω, V ω) ∂wienerMeasure =
      ∫⁻ ω, (∫⁻ u, f (y + pathAt (t j) ω + u) ∂gaussianReal 0 (s - t j).toNNReal) * pathWeight t w y (j + 1) ω
        ∂wienerMeasure := by
    rw [← lintegral_map hF (hΔ.prodMk hV), (indepFun_iff_map_prod_eq_prod_map_map hΔ.aemeasurable hV.aemeasurable).1 hind,
      lintegral_prod_symm _ hF.aemeasurable, hlaw, lintegral_map hF.lintegral_prod_left' hV]
    refine lintegral_congr fun ω => ?_
    simp only [F, hGV]
    exact lintegral_mul_const _ (hf.comp (measurable_const.add measurable_id))
  have hK : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (heatPair (s - t j) p.1 p.2) :=
    (gaussianBounded_heatPair ha).1.measurable.ennreal_ofReal
  let g : ℝ → ℝ≥0∞ := fun z => (∫⁻ x, f x * ENNReal.ofReal (heatPair (s - t j) x z)) * ENNReal.ofReal (w j z)
  have hinner : Measurable fun p : ℝ × ℝ => f p.1 * ENNReal.ofReal (heatPair (s - t j) p.1 p.2) :=
    (hf.comp measurable_fst).mul hK
  have hg : Measurable g := hinner.lintegral_prod_left'.mul (hw j).continuous.measurable.ennreal_ofReal
  have h3 : ∀ ω, (∫⁻ u, f (y + pathAt (t j) ω + u) ∂gaussianReal 0 (s - t j).toNNReal) * pathWeight t w y (j + 1) ω =
      g (y + pathAt (t j) ω) * pathWeight t w y j ω := fun ω => by
    rw [lintegral_gaussian_add ha _ hf, pathWeight, Finset.prod_range_succ, mul_comm (∏ i ∈ _, _), ← mul_assoc]
    rfl
  rw [h1, h2, lintegral_congr h3, ih g hg]
  have hL := (meshLeft_spec ht hw j)
  have hLp (z : ℝ) : 0 < meshLeft t w j z y := by
    have := hL.1 1 (fun _ => z) (fun _ => y) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    simpa [Matrix.det_fin_one] using this
  have hLm : Measurable fun z => ENNReal.ofReal (meshLeft t w j z y) := (hL.2.continuous_left y).measurable.ennreal_ofReal
  have hS := gaussianBounded_heatStep ha (hw j)
  have h4 (x : ℝ) : ENNReal.ofReal (kernelComp (heatStep (s - t j) (w j)) (meshLeft t w j) x y) =
      ∫⁻ z, ENNReal.ofReal (heatPair (s - t j) x z) * ENNReal.ofReal (w j z) * ENNReal.ofReal (meshLeft t w j z y) := by
    rw [kernelComp, ofReal_integral_eq_lintegral_ofReal (hS.integrable_mul hL.2 x y)
      (.of_forall fun z => (mul_pos (mul_pos (heatPair_pos ha x z) ((hw j).pos z)) (hLp z)).le)]
    refine lintegral_congr fun z => ?_
    rw [heatStep, ENNReal.ofReal_mul (mul_pos (heatPair_pos ha x z) ((hw j).pos z)).le,
      ENNReal.ofReal_mul (heatPair_pos ha x z).le]
  have hjoint : Measurable fun p : ℝ × ℝ => f p.1 * ENNReal.ofReal (heatPair (s - t j) p.1 p.2) *
      (ENNReal.ofReal (w j p.2) * ENNReal.ofReal (meshLeft t w j p.2 y)) :=
    hinner.mul (((hw j).continuous.measurable.ennreal_ofReal.comp measurable_snd).mul (hLm.comp measurable_snd))
  calc ∫⁻ z, g z * ENNReal.ofReal (meshLeft t w j z y)
      = ∫⁻ z, ∫⁻ x, f x * ENNReal.ofReal (heatPair (s - t j) x z) *
          (ENNReal.ofReal (w j z) * ENNReal.ofReal (meshLeft t w j z y)) := by
        refine lintegral_congr fun z => ?_
        have : Measurable fun x => f x * ENNReal.ofReal (heatPair (s - t j) x z) := hinner.comp measurable_prodMk_right
        rw [lintegral_mul_const _ this]
        simp only [g]; ring
    _ = ∫⁻ x, ∫⁻ z, f x * ENNReal.ofReal (heatPair (s - t j) x z) *
          (ENNReal.ofReal (w j z) * ENNReal.ofReal (meshLeft t w j z y)) := by
        refine (lintegral_lintegral_swap ?_).symm
        exact hjoint.aemeasurable
    _ = _ := by
        refine lintegral_congr fun x => ?_
        have : Measurable fun z => ENNReal.ofReal (heatPair (s - t j) x z) * ENNReal.ofReal (w j z) *
            ENNReal.ofReal (meshLeft t w j z y) :=
          ((hK.comp measurable_prodMk_left).mul (hw j).continuous.measurable.ennreal_ofReal).mul hLm
        rw [h4, ← lintegral_const_mul _ this]
        exact lintegral_congr fun z => by ring

theorem lintegral_meshLeft (y : ℝ) (j : ℕ) : ∀ g : ℝ → ℝ≥0∞, Measurable g →
    ∫⁻ ω, g (y + pathAt (t j) ω) * pathWeight t w y j ω ∂wienerMeasure =
      ∫⁻ z, g z * ENNReal.ofReal (meshLeft t w j z y) := by
  induction j with
  | zero =>
    intro g hg
    have hB := isPreBrownianReal_eval_wienerMeasure
    have := (hB.hasLaw_eval (t 0).toNNReal).map_eq
    simp only [pathWeight, Finset.range_zero, Finset.prod_empty, mul_one, meshLeft]
    have hg' : Measurable fun u => g (y + u) := hg.comp (measurable_const.add measurable_id)
    rw [← lintegral_gaussian_add (ht.mem 0).1 y hg, ← this, lintegral_map hg' (ContinuousMap.measurable_eval _)]
    rfl
  | succ j ih => exact fun f hf => lintegral_step ht hw y j (ht.strictMono (Nat.lt_succ_self j)) hf ih

/-- the kernel up to time one -/
theorem lintegral_meshKernel (y : ℝ) (j : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (y + pathAt 1 ω) * pathWeight t w y (j + 1) ω ∂wienerMeasure =
      ∫⁻ x, f x * ENNReal.ofReal (meshKernel t w (j + 1) x y) :=
  lintegral_step ht hw y j (ht.mem j).2 hf (lintegral_meshLeft ht hw y j)

/-- the time `t i` as an element of the unit interval -/
@[expose] noncomputable def meshTime (ht : IsMesh t) (i : ℕ) : I := ⟨t i, (ht.mem i).1.le, (ht.mem i).2.le⟩

omit hw in
/-- the product of the weights along a bridge from `y` to `x` -/
theorem continuous_bridgeWeight (hc : ∀ j, Continuous (w j)) (n : ℕ) (y : ℝ) : Continuous fun p : ℝ × C(I, ℝ) =>
    ∏ i ∈ Finset.range n, w i ((1 - t i) * y + t i * p.1 + p.2 (meshTime ht i)) :=
  continuous_finsetProd _ fun i _ => (hc i).comp
    ((continuous_const.add (continuous_const.mul continuous_fst)).add ((continuous_eval_const _).comp continuous_snd))

omit ht in
theorem abs_prod_weight_le (n : ℕ) (a : ℕ → ℝ) : |∏ i ∈ Finset.range n, w i (a i)| ≤ b ^ n := by
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => b) (fun i _ => abs_nonneg _) fun i _ => ?_).trans (by simp)
  rw [abs_of_pos ((hw i).pos _)]
  exact (hw i).le _

/-- integration over the endpoint and the bridge -/
theorem lintegral_bridge_split (y : ℝ) (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (y + pathAt 1 ω) * pathWeight t w y n ω ∂wienerMeasure =
      ∫⁻ x, f x * (ENNReal.ofReal (heatPair 1 x y) * ∫⁻ v : C(I, ℝ), ENNReal.ofReal
        (∏ i ∈ Finset.range n, w i ((1 - t i) * y + t i * x + v (meshTime ht i))) ∂standardBrownianBridgeMeasure) := by
  have hB := isPreBrownianReal_eval_wienerMeasure
  have hind := hB.indepFun_brownianBridge 1
  set V : C(ℝ≥0, ℝ) → (Iic (1 : ℝ≥0) → ℝ) := fun ω u => brownianBridge (fun t (ω : C(ℝ≥0, ℝ)) => ω t) 1 u ω with hVd
  have hV : Measurable V := measurable_pi_iff.2 fun u =>
    measurable_brownianBridge (ContinuousMap.measurable_eval _) (ContinuousMap.measurable_eval _)
  have hE : Measurable fun ω : C(ℝ≥0, ℝ) => ω 1 := ContinuousMap.measurable_eval _
  have hti (i : ℕ) : (t i).toNNReal ∈ Iic (1 : ℝ≥0) := Real.toNNReal_le_one.2 (ht.mem i).2.le
  let G : ℝ × (Iic (1 : ℝ≥0) → ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (∏ i ∈ Finset.range n, w i ((1 - t i) * y + t i * p.1 + p.2 ⟨(t i).toNNReal, hti i⟩))
  have hG : Measurable G := Measurable.ennreal_ofReal (Finset.measurable_fun_prod _ fun i _ =>
    (hw i).continuous.measurable.comp ((measurable_const.add (measurable_const.mul measurable_fst)).add
      ((measurable_pi_apply _).comp measurable_snd)))
  let F : (Iic (1 : ℝ≥0) → ℝ) × ℝ → ℝ≥0∞ := fun p => f (y + p.2) * G (y + p.2, p.1)
  have hy : Measurable fun p : (Iic (1 : ℝ≥0) → ℝ) × ℝ => y + p.2 := measurable_const.add measurable_snd
  have hF : Measurable F := (hf.comp hy).mul (hG.comp (hy.prodMk measurable_fst))
  have h1 (ω : C(ℝ≥0, ℝ)) : f (y + pathAt 1 ω) * pathWeight t w y n ω = F (V ω, ω 1) := by
    have e1 : pathAt 1 ω = ω 1 := by rw [pathAt, Real.toNNReal_one]
    simp only [F, G, e1]
    congr 1
    rw [pathWeight, ENNReal.ofReal_prod_of_nonneg fun i _ => ((hw i).pos _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e2 : ((t i).toNNReal : ℝ) = t i := Real.coe_toNNReal _ (ht.mem i).1.le
    simp only [hVd, brownianBridge_apply, pathAt, e2, NNReal.coe_one, div_one]
    congr 2; ring
  have h2 (x : ℝ) : ∫⁻ v, G (x, v) ∂wienerMeasure.map V = ∫⁻ v : C(I, ℝ), ENNReal.ofReal
        (∏ i ∈ Finset.range n, w i ((1 - t i) * y + t i * x + v (meshTime ht i))) ∂standardBrownianBridgeMeasure := by
    have hm : Measurable fun v : C(I, ℝ) => ENNReal.ofReal
        (∏ i ∈ Finset.range n, w i ((1 - t i) * y + t i * x + v (meshTime ht i))) :=
      Measurable.ennreal_ofReal (Finset.measurable_fun_prod _ fun i _ =>
        (hw i).continuous.measurable.comp (measurable_const.add (ContinuousMap.measurable_eval _)))
    have hGx : Measurable fun v => G (x, v) := hG.comp measurable_prodMk_left
    rw [← hasLaw_standardBrownianBridgePath.map_eq, lintegral_map hm measurable_standardBrownianBridgePath, lintegral_map hGx hV]
    refine lintegral_congr fun ω => ?_
    have e1 (i : ℕ) : unitInterval.toNNReal (meshTime ht i) = (t i).toNNReal := by
      ext; exact (Real.coe_toNNReal _ (ht.mem i).1.le).symm
    simp only [G, hVd, standardBrownianBridgePath_apply, e1]
  have hJ : Measurable fun x => ∫⁻ v, G (x, v) ∂wienerMeasure.map V := hG.lintegral_prod_right'
  rw [lintegral_congr h1, ← lintegral_map hF (hV.prodMk hE),
    (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hE.aemeasurable).1 hind, lintegral_prod_symm _ hF.aemeasurable,
    (hB.hasLaw_eval 1).map_eq]
  have h3 (u : ℝ) : ∫⁻ v, F (v, u) ∂wienerMeasure.map V =
      (fun x => f x * ∫⁻ v, G (x, v) ∂wienerMeasure.map V) (y + u) := by
    have : Measurable fun v => G (y + u, v) := hG.comp measurable_prodMk_left
    exact lintegral_const_mul (f (y + u)) this
  have hfJ : Measurable fun x => f x * ∫⁻ v, G (x, v) ∂wienerMeasure.map V := hf.mul hJ
  have h4 := lintegral_gaussian_add one_pos y hfJ
  rw [Real.toNNReal_one] at h4
  rw [lintegral_congr h3]
  refine h4.trans (lintegral_congr fun x => ?_)
  rw [← h2]
  ring

/-- **the mesh kernel is a bridge expectation** -/
theorem meshKernel_eq_bridge (j : ℕ) (x y : ℝ) : meshKernel t w (j + 1) x y = heatKernel 1 (x - y) *
    ∫ v : C(I, ℝ), ∏ i ∈ Finset.range (j + 1), w i ((1 - t i) * y + t i * x + v (meshTime ht i))
      ∂standardBrownianBridgeMeasure := by
  have hs := meshKernel_spec ht hw (j + 1)
  have hcW := continuous_bridgeWeight ht (fun i => (hw i).continuous) (j + 1) y
  set Φ : ℝ → C(I, ℝ) → ℝ := fun x v => ∏ i ∈ Finset.range (j + 1), w i ((1 - t i) * y + t i * x + v (meshTime ht i)) with hΦ
  have hcx (x : ℝ) : Continuous (Φ x) := hcW.comp (Continuous.prodMk_right x)
  have hpos (x v) : 0 < Φ x v := Finset.prod_pos fun i _ => (hw i).pos _
  have hint (x : ℝ) : Integrable (Φ x) standardBrownianBridgeMeasure :=
    (integrable_const (b ^ (j + 1))).mono' (hcx x).aestronglyMeasurable (.of_forall fun v => abs_prod_weight_le hw _ _)
  have hcJ : Continuous fun x => ∫ v, Φ x v ∂standardBrownianBridgeMeasure :=
    continuous_of_dominated (fun x => (hcx x).aestronglyMeasurable) (fun x => .of_forall fun v => abs_prod_weight_le hw _ _)
      (integrable_const (b ^ (j + 1))) (.of_forall fun v => hcW.comp (Continuous.prodMk_left v))
  have hc1 : Continuous fun x => heatPair 1 x y := (gaussianBounded_heatPair one_pos).continuous_left y
  have hcK := hs.2.continuous_left y
  have hKp (z : ℝ) : 0 < meshKernel t w (j + 1) z y := by
    have := hs.1 1 (fun _ => z) (fun _ => y) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    simpa [Matrix.det_fin_one] using this
  have e (x : ℝ) : ENNReal.ofReal (heatPair 1 x y) * ∫⁻ v, ENNReal.ofReal (Φ x v) ∂standardBrownianBridgeMeasure =
      ENNReal.ofReal (heatPair 1 x y * ∫ v, Φ x v ∂standardBrownianBridgeMeasure) := by
    rw [ENNReal.ofReal_mul (heatPair_pos one_pos x y).le, ofReal_integral_eq_lintegral_ofReal (hint x)
      (.of_forall fun v => (hpos x v).le)]
  have hae : (fun x => ENNReal.ofReal (meshKernel t w (j + 1) x y)) =ᵐ[volume]
      fun x => ENNReal.ofReal (heatPair 1 x y * ∫ v, Φ x v ∂standardBrownianBridgeMeasure) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hcK.measurable.ennreal_ofReal
      (hc1.mul hcJ).measurable.ennreal_ofReal fun s hs _ => ?_
    have hf : Measurable (s.indicator fun _ : ℝ => (1 : ℝ≥0∞)) := measurable_const.indicator hs
    have h1 := (lintegral_meshKernel ht hw y j hf).symm.trans (lintegral_bridge_split ht hw y (j + 1) hf)
    change ∫⁻ x, _ = ∫⁻ x, _ * (_ * ∫⁻ v, ENNReal.ofReal (Φ x v) ∂standardBrownianBridgeMeasure) at h1
    simp only [e] at h1
    rw [← lintegral_indicator hs, ← lintegral_indicator hs]
    convert h1 using 2 <;>
    · funext x
      by_cases hx : x ∈ s <;> simp [hx]
  have hae' : (fun x => meshKernel t w (j + 1) x y) =ᵐ[volume]
      fun x => heatPair 1 x y * ∫ v, Φ x v ∂standardBrownianBridgeMeasure :=
    hae.mono fun x hx => (ENNReal.ofReal_eq_ofReal_iff (hKp x).le
      (mul_nonneg (heatPair_pos one_pos x y).le (integral_nonneg fun v => (hpos x v).le))).1 hx
  exact congrFun ((Continuous.ae_eq_iff_eq volume hcK (hc1.mul hcJ)).1 hae') x

end SGF

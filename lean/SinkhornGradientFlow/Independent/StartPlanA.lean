module

public import SinkhornGradientFlow.Independent.StartResp
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.Measure.Tilted

/-! # Proof of Lemma C.10: the plan `π₀` and its rows (lines 17038 to 17049) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-! ### generic facts -/

/-- minimality of a plan with a density of product form -/
lemma klDiv_le_of_exp {α : Type*} [MeasurableSpace α] {ρ π π' : Measure α} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure π] [IsProbabilityMeasure π'] {h : α → ℝ}
    (hπ : π = ρ.withDensity fun x => ENNReal.ofReal (Real.exp (h x))) (mh : Measurable h)
    (i : Integrable h π) (i' : Integrable h π') (eq : ∫ x, h x ∂π = ∫ x, h x ∂π') : klDiv π ρ ≤ klDiv π' ρ := by
  by_cases top : klDiv π' ρ = ⊤
  · rw [top]
    exact le_top
  obtain ⟨ac, il⟩ := klDiv_ne_top_iff.1 top
  have me : Measurable fun x => ENNReal.ofReal (Real.exp (h x)) := mh.exp.ennreal_ofReal
  have l1 : ∫⁻ x, ENNReal.ofReal (Real.exp (h x)) ∂ρ = 1 := by
    have a : π univ = 1 := measure_univ
    rwa [hπ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at a
  have ie : Integrable (fun x => Real.exp (h x)) ρ :=
    (lintegral_ofReal_ne_top_iff_integrable mh.exp.aestronglyMeasurable
      (.of_forall fun _ => (Real.exp_pos _).le)).1 (l1 ▸ ENNReal.one_ne_top)
  have I1 : ∫ x, Real.exp (h x) ∂ρ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le) mh.exp.aestronglyMeasurable,
      l1, ENNReal.toReal_one]
  have tl : π = ρ.tilted h := by
    rw [hπ]
    unfold Measure.tilted
    simp only [I1, div_one]
  have acπ : π ≪ ρ := hπ ▸ withDensity_absolutelyContinuous _ _
  have ac' : π' ≪ π := by
    refine ac.trans (hπ ▸ withDensity_absolutelyContinuous' me.aemeasurable (.of_forall fun x => ?_))
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have e' : llr π' π =ᵐ[π'] fun x => llr π' ρ x - h x := by
    rw [tl]
    filter_upwards [llr_tilted_right ac ie] with x hx
    rw [hx, I1, Real.log_one]
    ring
  have il' : Integrable (llr π' π) π' := (il.sub i').congr e'.symm
  have u : π' univ = π univ := by rw [measure_univ, measure_univ]
  have nn : 0 ≤ ∫ x, llr π' π x ∂π' := by
    have := toReal_klDiv_of_measure_eq ac' u
    exact this ▸ ENNReal.toReal_nonneg
  rw [integral_congr_ae e', integral_sub il i'] at nn
  have ev : llr π ρ =ᵐ[π] h := by
    refine acπ.ae_le ?_
    have a := log_rnDeriv_tilted_left_self (μ := ρ) ie
    rw [← tl, I1, Real.log_one] at a
    filter_upwards [a] with x hx
    exact hx.trans (sub_zero _)
  have iπ : Integrable (llr π ρ) π := i.congr ev.symm
  have vπ : (klDiv π ρ).toReal = ∫ x, h x ∂π := by
    rw [toReal_klDiv_of_measure_eq acπ (by rw [measure_univ, measure_univ]), integral_congr_ae ev]
  have v' : (klDiv π' ρ).toReal = ∫ x, llr π' ρ x ∂π' :=
    toReal_klDiv_of_measure_eq ac (by rw [measure_univ, measure_univ])
  rw [← ENNReal.toReal_le_toReal (klDiv_ne_top acπ iπ) top, vπ, v', eq]
  linarith

/-- the disintegration of a density with respect to a product -/
lemma condKernel_withDensity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [IsProbabilityMeasure ν] {G : X × Y → ℝ≥0∞}
    (mG : Measurable G) {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ] (hρ : ρ = (μ.prod ν).withDensity G)
    (pos : ∀ x, ∫⁻ y, G (x, y) ∂ν ≠ 0) (fin : ∀ x, ∫⁻ y, G (x, y) ∂ν ≠ ⊤) :
    ρ.fst = μ.withDensity (fun x => ∫⁻ y, G (x, y) ∂ν) ∧
      ∀ᵐ x ∂ρ.fst, ρ.condKernel x
        = ν.withDensity (fun y => (∫⁻ y', G (x, y') ∂ν)⁻¹ * G (x, y)) := by
  set N : X → ℝ≥0∞ := fun x => ∫⁻ y, G (x, y) ∂ν with hN
  have mN : Measurable N := mG.lintegral_prod_right'
  have f1 : ρ.fst = μ.withDensity N := by
    refine Measure.ext fun s ms => ?_
    rw [Measure.fst_apply ms, hρ, withDensity_apply _ (measurable_fst ms), withDensity_apply _ ms]
    have pre : (Prod.fst ⁻¹' s : Set (X × Y)) = s ×ˢ univ := by
      ext z
      simp
    rw [pre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ mG.aemeasurable]
  refine ⟨f1, ?_⟩
  set f : X → Y → ℝ≥0∞ := fun x y => (N x)⁻¹ * G (x, y) with hf
  have mf : Measurable (Function.uncurry f) := (mN.comp measurable_fst).inv.mul mG
  set κ : Kernel X Y := (Kernel.const X ν).withDensity f with hκ
  have κa : ∀ x, κ x = ν.withDensity (f x) := fun x => by
    rw [hκ, Kernel.withDensity_apply _ mf, Kernel.const_apply]
  have κm : IsMarkovKernel κ := ⟨fun x => ⟨by
    rw [κa, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have m1 : Measurable fun y => G (x, y) := mG.comp measurable_prodMk_left
    change ∫⁻ y, (N x)⁻¹ * G (x, y) ∂ν = 1
    rw [lintegral_const_mul _ m1]
    exact ENNReal.inv_mul_cancel (pos x) (fin x)⟩⟩
  have comp : ρ = ρ.fst ⊗ₘ κ := by
    refine Measure.ext_of_lintegral _ fun g mg => ?_
    have mi : Measurable fun x => ∫⁻ y, g (x, y) ∂κ x := mg.lintegral_kernel_prod_right'
    rw [Measure.lintegral_compProd mg, f1, lintegral_withDensity_eq_lintegral_mul _ mN mi, hρ,
      lintegral_withDensity_eq_lintegral_mul _ mG mg, lintegral_prod _ (mG.mul mg).aemeasurable]
    refine lintegral_congr fun x => ?_
    have m1 : Measurable fun y => G (x, y) := mG.comp measurable_prodMk_left
    have m2 : Measurable fun y => g (x, y) := mg.comp measurable_prodMk_left
    have m3 : Measurable (f x) := mf.comp measurable_prodMk_left
    rw [Pi.mul_apply, κa, lintegral_withDensity_eq_lintegral_mul _ m3 m2, ← lintegral_const_mul _ (m3.mul m2)]
    refine lintegral_congr fun y => ?_
    change G (x, y) * g (x, y) = N x * ((N x)⁻¹ * G (x, y) * g (x, y))
    rw [mul_assoc, ← mul_assoc (N x), ENNReal.mul_inv_cancel (pos x) (fin x), one_mul]
  filter_upwards [eq_condKernel_of_measure_eq_compProd κ comp] with x hx
  rw [← hx, κa]

/-! ### the Gaussian in the last coordinate -/

lemma sq_lt_one_of_mem {c : ℝ} (h : c ∈ Ioo (-1 : ℝ) 1) : c ^ 2 < 1 := by
  have := abs_lt.2 ⟨h.1, h.2⟩
  have a := pow_lt_one₀ (abs_nonneg c) this two_ne_zero
  rwa [sq_abs] at a

lemma corrF_sq (x : ℝ) : corrF x ^ 2 < 1 := sq_lt_one_of_mem (corrF_mem x)

/-- the law of `V` given `U = u` -/
def kap (c u : ℝ) : Measure ℝ := gaussianReal (c * u) (vsq c)

instance (c u : ℝ) : IsProbabilityMeasure (kap c u) := instIsProbabilityMeasureGaussianReal _ _

lemma kap_eq_map {c : ℝ} (h : c ^ 2 ≤ 1) (u : ℝ) :
    (gaussianReal 0 1).map (fun z => c * u + √(1 - c ^ 2) * z) = kap c u := by
  have e : (fun z : ℝ => c * u + √(1 - c ^ 2) * z) = (fun x => c * u + x) ∘ fun z => √(1 - c ^ 2) * z := rfl
  rw [e, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
  refine congrArg _ ?_
  apply NNReal.coe_injective
  rw [coe_vsq h]
  exact Real.sq_sqrt (by linarith)

lemma kap_absolutelyContinuous {c : ℝ} (h : c ^ 2 < 1) (u : ℝ) : kap c u ≪ gaussianReal 0 1 := by
  unfold kap
  rw [← gauss_withDensity h u]
  exact withDensity_absolutelyContinuous _ _

lemma mehler_eq_kap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ} (h : c ^ 2 < 1) (g : ℝ → F)
    (u : ℝ) : mehler c g u = ∫ x, g x ∂kap c u := mehler_eq_integral h g u

/-- **`M_c M_c = M_{c²}`** -/
lemma integral_mehler_kap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ} (h : c ^ 2 < 1) {v : ℝ → F}
    (mv : StronglyMeasurable v) {δ : ℝ} (bv : ∀ u, ‖v u‖ ≤ δ) (u : ℝ) :
    ∫ s, mehler c v s ∂kap c u = mehler (c ^ 2) v u := by
  have h2 : (c ^ 2) ^ 2 < 1 := pow_lt_one₀ (sq_nonneg c) h two_ne_zero
  have law : ((kap c u).prod (gaussianReal 0 1)).map (fun w => c * w.1 + √(1 - c ^ 2) * w.2) = kap (c ^ 2) u := by
    have e : (fun w : ℝ × ℝ => c * w.1 + √(1 - c ^ 2) * w.2)
        = (fun x => x.1 + x.2) ∘ Prod.map (fun s => c * s) (fun z => √(1 - c ^ 2) * z) := rfl
    rw [e, ← Measure.map_map measurable_add ((measurable_const_mul _).prodMap (measurable_const_mul _)),
      ← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _)]
    change Measure.conv ((gaussianReal (c * u) (vsq c)).map (fun s => c * s))
      ((gaussianReal 0 1).map (fun z => √(1 - c ^ 2) * z)) = _
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
    unfold kap
    congr 1
    · ring
    · apply NNReal.coe_injective
      rw [NNReal.coe_add, coe_vsq h2.le]
      change c ^ 2 * (vsq c : ℝ) + √(1 - c ^ 2) ^ 2 * 1 = _
      rw [coe_vsq h.le, Real.sq_sqrt (by linarith)]
      ring
  have mm : Measurable fun w : ℝ × ℝ => c * w.1 + √(1 - c ^ 2) * w.2 := by fun_prop
  have i : Integrable (fun w : ℝ × ℝ => v (c * w.1 + √(1 - c ^ 2) * w.2)) ((kap c u).prod (gaussianReal 0 1)) :=
    (integrable_const δ).mono' (mv.comp_measurable mm).aestronglyMeasurable (.of_forall fun w => bv _)
  rw [mehler_eq_kap h2, ← law, integral_map mm.aemeasurable mv.aestronglyMeasurable,
    integral_prod _ i]
  rfl

lemma stronglyMeasurable_mehler {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {v : ℝ → F}
    (mv : StronglyMeasurable v) : StronglyMeasurable (mehler c v) := by
  have m : Measurable fun w : ℝ × ℝ => c * w.1 + √(1 - c ^ 2) * w.2 := by fun_prop
  exact (mv.comp_measurable m).integral_prod_right'

lemma norm_mehler_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {v : ℝ → F} {δ : ℝ}
    (bv : ∀ u, ‖v u‖ ≤ δ) (u : ℝ) : ‖mehler c v u‖ ≤ δ := by
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun z => v (c * u + √(1 - c ^ 2) * z)) (C := δ) (.of_forall fun z => bv _)
  unfold mehler
  simpa using this

/-! ### the plan `π₀` -/

lemma basePlan_eq {B c : ℝ} (h : c ^ 2 < 1) (p : Measure (EuclideanSpace ℝ (ι ⊕ Unit))) [IsProbabilityMeasure p] :
    basePlan B c p = ((gaussianReal 0 1).prod p).withDensity
      fun s => ENNReal.ofReal (gk c s.1 (lastPart s.2 / B)) := by
  have mV : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => lastPart s.2 / B :=
    (measurable_lastPart.comp measurable_snd).div_const B
  have mD : Measurable fun s : ℝ × EuclideanSpace ℝ (ι ⊕ Unit) => ENNReal.ofReal (gk c s.1 (lastPart s.2 / B)) :=
    ((measurable_gk c).comp (measurable_fst.prodMk mV)).ennreal_ofReal
  have mM : Measurable fun s : EuclideanSpace ℝ (ι ⊕ Unit) × ℝ =>
      (c * (lastPart s.1 / B) + √(1 - c ^ 2) * s.2, s.1) :=
    ((((measurable_lastPart.comp measurable_fst).div_const B).const_mul c).add
      (measurable_snd.const_mul _)).prodMk measurable_fst
  refine Measure.ext_of_lintegral _ fun g mg => ?_
  unfold basePlan
  have mgM : Measurable fun s : EuclideanSpace ℝ (ι ⊕ Unit) × ℝ =>
      g (c * (lastPart s.1 / B) + √(1 - c ^ 2) * s.2, s.1) := mg.comp mM
  rw [lintegral_map mg mM, lintegral_prod _ mgM.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ mD mg, lintegral_prod_symm _ (mD.mul mg).aemeasurable]
  refine lintegral_congr fun z => ?_
  have m1 : Measurable fun u => g (u, z) := mg.comp measurable_prodMk_right
  have m2 : Measurable fun u => ENNReal.ofReal (gk c (lastPart z / B) u) :=
    (continuous_gk c _).measurable.ennreal_ofReal
  have m3 : Measurable fun ξ : ℝ => c * (lastPart z / B) + √(1 - c ^ 2) * ξ := by fun_prop
  rw [← lintegral_map m1 m3, kap_eq_map h.le]
  unfold kap
  rw [← gauss_withDensity h, lintegral_withDensity_eq_lintegral_mul _ m2 m1]
  refine lintegral_congr fun u => ?_
  change ENNReal.ofReal (gk c (lastPart z / B) u) * g (u, z) = ENNReal.ofReal (gk c u (lastPart z / B)) * g (u, z)
  rw [gk_symm]

/-- the law of `(V, Y)` given `U = u` under `π₀` -/
def tau (σ : ℝ → EuclideanSpace ℝ ι → ℝ) (c u : ℝ) : Measure (ℝ × EuclideanSpace ℝ ι) :=
  ((kap c u).prod (stdGaussian (EuclideanSpace ℝ ι))).withDensity fun w => ENNReal.ofReal (σ w.1 w.2)

/-- the position of the target in the coordinates `(v, y)` -/
def Phi (B : ℝ) (w : ℝ × EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ Unit) := Lm (w.2, B * w.1)

lemma measurable_Phi (B : ℝ) : Measurable (Phi B : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ (ι ⊕ Unit)) :=
  measurable_Lm.comp (measurable_snd.prodMk (measurable_fst.const_mul B))

lemma lastPart_Phi (B : ℝ) (w : ℝ × EuclideanSpace ℝ ι) : lastPart (Phi B w) = B * w.1 := rfl

lemma firstPart_Phi (B : ℝ) (w : ℝ × EuclideanSpace ℝ ι) : firstPart (Phi B w) = w.2 :=
  firstPart_withLast _ _

lemma withDensity_gk_eq {B c : ℝ} (hB : 0 < B) (h : c ^ 2 < 1) {ρ' : EuclideanSpace ℝ ι × ℝ → ℝ}
    (mρ : Measurable ρ') (ρ0 : ∀ w, 0 ≤ ρ' w) (u : ℝ) :
    ((dens B ρ').map Lm).withDensity (fun z => ENNReal.ofReal (gk c u (lastPart z / B)))
      = (tau (fun s y => ρ' (y, B * s)) c u).map (Phi B) := by
  refine Measure.ext_of_lintegral _ fun g mg => ?_
  have mG : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ENNReal.ofReal (gk c u (lastPart z / B)) :=
    ((continuous_gk c u).measurable.comp (measurable_lastPart.div_const B)).ennreal_ofReal
  have mσ : Measurable fun w : ℝ × EuclideanSpace ℝ ι => ENNReal.ofReal (ρ' (w.2, B * w.1)) :=
    (mρ.comp (measurable_snd.prodMk (measurable_fst.const_mul B))).ennreal_ofReal
  have mgP : Measurable fun w : ℝ × EuclideanSpace ℝ ι => g (Phi B w) := mg.comp (measurable_Phi B)
  set F : ℝ × EuclideanSpace ℝ ι → ℝ≥0∞ := fun w => ENNReal.ofReal (ρ' (w.2, B * w.1)) * g (Phi B w) with hF
  have mF : Measurable F := mσ.mul mgP
  set I : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, F (s, y) ∂stdGaussian (EuclideanSpace ℝ ι) with hI
  have mI : Measurable I := mF.lintegral_prod_right'
  have right : ∫⁻ z, g z ∂(tau (fun s y => ρ' (y, B * s)) c u).map (Phi B) = ∫⁻ s, I s ∂kap c u := by
    unfold tau
    rw [lintegral_map mg (measurable_Phi B), lintegral_withDensity_eq_lintegral_mul _ mσ mgP]
    exact lintegral_prod _ mF.aemeasurable
  have left : ∫⁻ z, g z ∂((dens B ρ').map Lm).withDensity (fun z => ENNReal.ofReal (gk c u (lastPart z / B)))
      = ∫⁻ s, ENNReal.ofReal (gk c u s) * I s ∂gaussianReal 0 1 := by
    have mGg : Measurable fun w : EuclideanSpace ℝ ι × ℝ => ENNReal.ofReal (gk c u (w.2 / B)) * g (Lm w) :=
      (((continuous_gk c u).measurable.comp (measurable_snd.div_const B)).ennreal_ofReal).mul
        (mg.comp measurable_Lm)
    have mρe : Measurable fun w : EuclideanSpace ℝ ι × ℝ => ENNReal.ofReal (ρ' w) := mρ.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ mG mg]
    rw [lintegral_map (mG.mul mg) measurable_Lm]
    change ∫⁻ w, ENNReal.ofReal (gk c u (w.2 / B)) * g (Lm w) ∂dens B ρ' = _
    unfold dens ref
    have mp : Measurable fun w : EuclideanSpace ℝ ι × ℝ =>
        ENNReal.ofReal (ρ' w) * (ENNReal.ofReal (gk c u (w.2 / B)) * g (Lm w)) := mρe.mul mGg
    rw [lintegral_withDensity_eq_lintegral_mul _ mρe mGg]
    change ∫⁻ w, ENNReal.ofReal (ρ' w) * (ENNReal.ofReal (gk c u (w.2 / B)) * g (Lm w))
      ∂(stdGaussian (EuclideanSpace ℝ ι)).prod (lineGaussian B) = _
    rw [lintegral_prod_symm _ mp.aemeasurable, lineGaussian_eq_map,
      lintegral_map mp.lintegral_prod_left' (measurable_const_mul B)]
    refine lintegral_congr fun s => ?_
    have m4 : Measurable fun y => F (s, y) := mF.comp measurable_prodMk_left
    rw [hI]
    dsimp only
    rw [← lintegral_const_mul _ m4]
    refine lintegral_congr fun y => ?_
    change ENNReal.ofReal (ρ' (y, B * s)) * (ENNReal.ofReal (gk c u (B * s / B)) * g (Lm (y, B * s)))
      = ENNReal.ofReal (gk c u s) * (ENNReal.ofReal (ρ' (y, B * s)) * g (Lm (y, B * s)))
    rw [mul_div_cancel_left₀ _ hB.ne', mul_left_comm]
  have mk : Measurable fun s => ENNReal.ofReal (gk c u s) := (continuous_gk c u).measurable.ennreal_ofReal
  rw [left, right]
  unfold kap
  rw [← gauss_withDensity h u, lintegral_withDensity_eq_lintegral_mul _ mk mI]
  rfl

end SGF.StartText

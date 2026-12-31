module
public import SinkhornGradientFlow.Independent.BridgeLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The least gap of two bridges (N242, manuscript l. 11235–11240), and paths which touch without crossing

The route differs from the source, which uses the reflection principle: it is
the case of two paths and zero potential of the cancellation on finite meshes (`integral_motion_ordered`), and the
value for all times follows from the value at the dyadic times by monotonicity in the two gaps.

The paths excluded as a null set are those for which an adjacent gap stays nonnegative and reaches zero (touching
without crossing); this is `ae_ordered_of_dyadOrdered`. It is here that the absence of an atom is used: the law of
the least gap is continuous in the initial and terminal gaps -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

/-- the dyadic times are dense -/
theorem tendsto_dyad_floor (t : I) :
    (∀ n, ⌊(t : ℝ) * 2 ^ n⌋₊ ≤ 2 ^ n) ∧ Tendsto (fun n => dyad n ⌊(t : ℝ) * 2 ^ n⌋₊) atTop (𝓝 t) := by
  have le (n : ℕ) : ⌊(t : ℝ) * 2 ^ n⌋₊ ≤ 2 ^ n := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_left (by positivity) t.2.2
  refine ⟨le, tendsto_subtype_rng.2 ?_⟩
  have h : Tendsto (fun x : ℝ => (⌊(t : ℝ) * x⌋₊ : ℝ) / x) atTop (𝓝 t) := tendsto_nat_floor_mul_div_atTop t.2.1
  refine (h.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).congr fun n => ?_
  simp only [Function.comp, coe_dyad (le n)]

/-- a continuous function which is positive at all dyadic times is nonnegative -/
theorem nonneg_of_dyad {f : I → ℝ} (hf : Continuous f) (h : ∀ n, ∀ j ≤ 2 ^ n, 0 < f (dyad n j)) (t : I) : 0 ≤ f t := by
  obtain ⟨le, lim⟩ := tendsto_dyad_floor t
  exact ge_of_tendsto' ((hf.tendsto t).comp lim) fun n => (h n _ (le n)).le

/-- the gap of two bridge paths with initial gap `a` and terminal gap `b` -/
def gapAt (a b : ℝ) (w : C(I, ℝ) × C(I, ℝ)) (t : I) : ℝ := (1 - (t : ℝ)) * a + t * b + (w.2 t - w.1 t)

theorem continuous_gapAt (a b : ℝ) : Continuous fun p : (C(I, ℝ) × C(I, ℝ)) × I => gapAt a b p.1 p.2 := by
  have t : Continuous fun p : (C(I, ℝ) × C(I, ℝ)) × I => ((p.2 : I) : ℝ) := continuous_subtypeVal.comp continuous_snd
  have w1 : Continuous fun p : (C(I, ℝ) × C(I, ℝ)) × I => p.1.1 p.2 :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have w2 : Continuous fun p : (C(I, ℝ) × C(I, ℝ)) × I => p.1.2 p.2 :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact ((((continuous_const (y := (1 : ℝ))).sub t).mul continuous_const).add (t.mul continuous_const)).add (w2.sub w1)

theorem continuous_gapAt_time (a b : ℝ) (w : C(I, ℝ) × C(I, ℝ)) : Continuous (gapAt a b w) :=
  (continuous_gapAt a b).comp (continuous_const.prodMk continuous_id : Continuous fun t : I => (w, t))

theorem isOpen_forall_pos {Y : Type*} [TopologicalSpace Y] {F : Y × I → ℝ} (hF : Continuous F) :
    IsOpen {w : Y | ∀ t : I, 0 < F (w, t)} := by
  have c : IsClosed (Prod.fst '' {p : Y × I | F p ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hF continuous_const)
  convert c.isOpen_compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, Prod.exists, exists_and_right, exists_eq_right, not_exists, not_le]

/-- the pairs of bridges for which the gap is positive at all times -/
def gapPos (a b : ℝ) : Set (C(I, ℝ) × C(I, ℝ)) := {w | ∀ t : I, 0 < gapAt a b w t}

/-- the pairs of bridges for which the gap is positive at all dyadic times -/
def gapDyad (a b : ℝ) : Set (C(I, ℝ) × C(I, ℝ)) := {w | ∀ n, ∀ j ≤ 2 ^ n, 0 < gapAt a b w (dyad n j)}

/-- the pairs of bridges for which the gap is nonnegative at all times -/
def gapNonneg (a b : ℝ) : Set (C(I, ℝ) × C(I, ℝ)) := {w | ∀ t : I, 0 ≤ gapAt a b w t}

theorem measurableSet_gapPos (a b : ℝ) : MeasurableSet (gapPos a b) :=
  (isOpen_forall_pos (continuous_gapAt a b)).measurableSet

theorem measurableSet_gapNonneg (a b : ℝ) : MeasurableSet (gapNonneg a b) := by
  have e : gapNonneg a b = ⋂ t : I, {w | 0 ≤ gapAt a b w t} := by ext w; simp [gapNonneg]
  rw [e]
  refine (isClosed_iInter fun t => isClosed_le continuous_const ?_).measurableSet
  exact (continuous_gapAt a b).comp (continuous_id.prodMk continuous_const : Continuous fun w : C(I, ℝ) × C(I, ℝ) => (w, t))

theorem gapPos_subset_gapDyad (a b : ℝ) : gapPos a b ⊆ gapDyad a b := fun _ h _ _ _ => h _

theorem gapAt_add (a b ε : ℝ) (w) (t : I) : gapAt (a + ε) (b + ε) w t = gapAt a b w t + ε := by
  simp only [gapAt]; ring

theorem gapDyad_subset_gapNonneg (a b : ℝ) : gapDyad a b ⊆ gapNonneg a b := fun w h =>
  nonneg_of_dyad (continuous_gapAt_time a b w) h

theorem gapNonneg_subset_gapPos {a b ε : ℝ} (hε : 0 < ε) : gapNonneg a b ⊆ gapPos (a + ε) (b + ε) := fun w h t => by
  rw [gapAt_add]; exact add_pos_of_nonneg_of_pos (h t) hε

theorem gapDyad_mono {a b b' : ℝ} (h : b ≤ b') : gapDyad a b ⊆ gapDyad a b' := fun w hw n j hj => by
  refine (hw n j hj).trans_le ?_
  simp only [gapAt]
  gcongr
  exact (dyad n j).2.1

/-- the two bridges -/
abbrev bridge2 : Measure (C(I, ℝ) × C(I, ℝ)) := standardBrownianBridgeMeasure.prod standardBrownianBridgeMeasure

/-- the value of the no-crossing probability -/
def gapValue (a b : ℝ) : ℝ := 1 - Real.exp (-(a * b))

theorem continuous_gapValue : Continuous fun p : ℝ × ℝ => gapValue p.1 p.2 :=
  continuous_const.sub (Real.continuous_exp.comp (continuous_fst.mul continuous_snd).neg)

theorem pathAt_two (x y : Fin 2 → ℝ) (w : Fin 2 → C(I, ℝ)) (t : I) :
    StrictMono (pathAt x y w t) ↔ 0 < gapAt (y 1 - y 0) (x 1 - x 0) (w 0, w 1) t := by
  have e : gapAt (y 1 - y 0) (x 1 - x 0) (w 0, w 1) t = pathAt x y w t 1 - pathAt x y w t 0 := by
    simp only [gapAt, pathAt]; ring
  rw [e, sub_pos, Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
  rfl

theorem freeLaw_dyadOrdered_two (x y : Fin 2 → ℝ) :
    freeLaw 2 (dyadOrdered x y) = bridge2 (gapDyad (y 1 - y 0) (x 1 - x 0)) := by
  have mp := measurePreserving_finTwoArrow (standardBrownianBridgeMeasure)
  have e : dyadOrdered x y = MeasurableEquiv.finTwoArrow ⁻¹' gapDyad (y 1 - y 0) (x 1 - x 0) := by
    ext w
    simp only [dyadOrdered, mem_ofPred_eq, pathAt_two, mem_preimage, gapDyad]
    rfl
  rw [e, freeLaw, mp.measure_preimage_equiv]

theorem measurableSet_dyadOrdered_prod (y : Fin l → ℝ) :
    MeasurableSet {p : (Fin l → ℝ) × (Fin l → C(I, ℝ)) | p.2 ∈ dyadOrdered p.1 y} := by
  have e : {p : (Fin l → ℝ) × (Fin l → C(I, ℝ)) | p.2 ∈ dyadOrdered p.1 y} =
      ⋂ n, ⋂ j, ⋂ (_ : j ≤ 2 ^ n), ⋂ a : Fin l, ⋂ b : Fin l, ⋂ (_ : a < b),
        {p | pathAt p.1 y p.2 (dyad n j) a < pathAt p.1 y p.2 (dyad n j) b} := by
    ext p
    simp only [dyadOrdered, mem_ofPred_eq, StrictMono, mem_iInter]
  rw [e]
  refine .iInter fun n => .iInter fun j => .iInter fun _ => .iInter fun a => .iInter fun b => .iInter fun _ => ?_
  have c (i : Fin l) : Continuous fun p : (Fin l → ℝ) × (Fin l → C(I, ℝ)) => pathAt p.1 y p.2 (dyad n j) i :=
    (continuous_pathAt_joint y i).comp
      (continuous_id.prodMk continuous_const : Continuous fun p : (Fin l → ℝ) × (Fin l → C(I, ℝ)) => (p, dyad n j))
  exact measurableSet_lt (c a).measurable (c b).measurable

theorem measurableSet_dyadOrdered (x y : Fin l → ℝ) : MeasurableSet (dyadOrdered x y) :=
  (measurable_const.prodMk measurable_id : Measurable fun w : Fin l → C(I, ℝ) => (x, w))
    (measurableSet_dyadOrdered_prod y)

/-- the ordered paths end in increasing order -/
theorem freeLaw_dyadOrdered_eq_zero {x y : Fin l → ℝ} (hx : ¬StrictMono x) : freeLaw l (dyadOrdered x y) = 0 := by
  have e : ∀ᵐ w ∂freeLaw l, ∀ i, w i 1 = 0 := by
    refine ae_all_iff.2 fun i => ?_
    exact (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i).quasiMeasurePreserving.ae
      ae_eval_one_standardBrownianBridgeMeasure
  refine measure_eq_zero_iff_ae_notMem.2 (e.mono fun w hw hd => hx ?_)
  have h := hd 0 1 (by norm_num)
  have l1 : dyad 0 1 = 1 := by simpa using dyad_last 0
  rw [l1] at h
  have : pathAt x y w 1 = x := by
    funext i; simp [pathAt, hw]
  rwa [this] at h

/-- the value at the dyadic times, for almost all terminal points -/
theorem ae_gap_dyad {y : Fin 2 → ℝ} (hy : StrictMono y) :
    ∀ᵐ x : Fin 2 → ℝ, x ∈ {x : Fin 2 → ℝ | x 0 < x 1} →
      (bridge2 (gapDyad (y 1 - y 0) (x 1 - x 0))).toReal = gapValue (y 1 - y 0) (x 1 - x 0) := by
  set U : Set (Fin 2 → ℝ) := {x | x 0 < x 1} with hU
  have oU : IsOpen U := isOpen_lt (continuous_apply 0) (continuous_apply 1)
  set ρ : (Fin 2 → ℝ) → ℝ := fun u => ∏ i, heatKernel 1 (u i) with hρ
  set q : (Fin 2 → ℝ) → ℝ := fun x => (freeLaw 2 (dyadOrdered x y)).toReal with hq
  set s : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => x ∘ Equiv.swap 0 1 with hs
  have cρ : Continuous ρ := by
    refine continuous_finsetProd _ fun i _ => ?_
    simp only [heatKernel]
    exact continuous_const.mul (Real.continuous_exp.comp (((continuous_apply i).pow 2).neg.div_const _))
  have ρ0 (u) : 0 < ρ u := Finset.prod_pos fun i _ => by
    have : (0 : ℝ) < 2 * Real.pi * 1 := by positivity
    unfold heatKernel
    positivity
  have cs : Continuous s := continuous_pi fun i => continuous_apply _
  have mq : Measurable q := (measurable_measure_prodMk_left (ν := freeLaw 2)
    (measurableSet_dyadOrdered_prod y)).ennreal_toReal
  have q1 (x) : |q x| ≤ 1 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  set F : (Fin 2 → ℝ) → ℝ := fun x => ρ (x - y) * q x - ρ (x - y) + ρ (s x - y) with hF
  have cρ1 : Continuous fun x => ρ (x - y) := cρ.comp (continuous_id.sub continuous_const)
  have cρ2 : Continuous fun x => ρ (s x - y) := cρ.comp (cs.sub continuous_const)
  have lF : LocallyIntegrable F := by
    refine (LocallyIntegrable.sub ?_ cρ1.locallyIntegrable).add cρ2.locallyIntegrable
    refine cρ1.locallyIntegrable.mono (cρ1.aestronglyMeasurable.mul mq.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (q1 x)
  have key := oU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (lF.locallyIntegrableOn U) ?_
  · refine key.mono fun x h hx => ?_
    have z := h hx
    have e : ρ (s x - y) = ρ (x - y) * Real.exp (-((y 1 - y 0) * (x 1 - x 0))) := by
      simp only [hρ, hs, heatKernel, Fin.prod_univ_two, Pi.sub_apply, Function.comp, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      have m (c p q : ℝ) : c * Real.exp p * (c * Real.exp q) = c * c * Real.exp (p + q) := by
        rw [Real.exp_add]; ring
      rw [m, m, mul_assoc _ (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    simp only [hF, e] at z
    have : ρ (x - y) * (q x - gapValue (y 1 - y 0) (x 1 - x 0)) = 0 := by
      rw [← z, gapValue]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (ρ0 _).ne'
    · rw [hq, sub_eq_zero] at h0
      simpa only [freeLaw_dyadOrdered_two] using h0
  · intro g sg cg supp
    have cgc : Continuous g := sg.continuous
    obtain ⟨M, hM⟩ := cg.exists_bound_of_continuous cgc
    have gz (x : Fin 2 → ℝ) (hx : ¬x 0 < x 1) : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (supp h)
    set Φ : (Fin 2 → ℝ) → ℝ := fun x => g x - g (s x) with hΦ
    have ss (x) : s (s x) = x := by
      funext i; simp [hs, Function.comp]
    have odd (p r : Fin 2) (hpr : p ≠ r) (x : Fin 2 → ℝ) : Φ (x ∘ Equiv.swap p r) = -Φ x := by
      have e : x ∘ Equiv.swap p r = s x := by
        have : Equiv.swap p r = Equiv.swap (0 : Fin 2) 1 := by
          have h : p = 0 ∧ r = 1 ∨ p = 1 ∧ r = 0 := by omega
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Equiv.swap_comm _ _
        rw [this]
      simp only [e, hΦ, ss]; ring
    have cΦ : Continuous Φ := cgc.sub (cgc.comp cs)
    have bΦ (x) : |Φ x| ≤ M + M := by
      rw [← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add (hM _) (hM _))
    have main := integral_motion_ordered (D := fun _ _ => 0) (C := 0) continuousOn_const (fun _ _ _ => le_rfl) hy
      (θ := 0) le_rfl cΦ bΦ odd
    simp only [zero_mul, Real.exp_zero, mul_one] at main
    -- the law of the Gaussian endpoints
    have dens : (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) =
        volume.withDensity fun u => ENNReal.ofReal (ρ u) := by
      rw [pi_withDensity_volume (fun _ : Fin 2 => gaussianReal 0 1)
        (ρ := fun _ v => ENNReal.ofReal (heatKernel 1 v)) (fun _ => by unfold heatKernel; fun_prop) fun _ => ?_]
      · congr 1
        funext u
        rw [ENNReal.ofReal_prod_of_nonneg]
        exact fun i _ => by unfold heatKernel; positivity
      · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
        congr 1
        funext v
        rw [gaussianPDF]
        congr 1
        simp [gaussianPDFReal, heatKernel]
    have gauss (f : (Fin 2 → ℝ) → ℝ) : ∫ u, f (y + u) ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) =
        ∫ x, ρ (x - y) * f x := by
      have mρ : Measurable fun u => ENNReal.ofReal (ρ u) := ENNReal.measurable_ofReal.comp cρ.measurable
      rw [dens, integral_withDensity_eq_integral_toReal_smul mρ (.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_add_left_eq_self (fun x => ρ (x - y) * f x) y]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp only [ENNReal.toReal_ofReal (ρ0 u).le, smul_eq_mul, add_sub_cancel_left]
    -- both sides
    have lhs : ∫ ω, Φ (y + ω.2) ∂motionLaw 2 = ∫ x, ρ (x - y) * Φ x := by
      rw [motionLaw, integral_fun_snd (fun u => Φ (y + u))]
      simpa using gauss Φ
    have rhs : ∫ ω, (dyadOrdered (y + ω.2) y).indicator (fun _ => Φ (y + ω.2)) ω.1 ∂motionLaw 2 =
        ∫ x, ρ (x - y) * (q x * g x) := by
      set S : Set ((Fin 2 → C(I, ℝ)) × (Fin 2 → ℝ)) := {ω | ω.1 ∈ dyadOrdered (y + ω.2) y} with hS
      have mS : MeasurableSet S := by
        have m : Measurable fun ω : (Fin 2 → C(I, ℝ)) × (Fin 2 → ℝ) => (y + ω.2, ω.1) :=
          (measurable_const.add measurable_snd).prodMk measurable_fst
        exact m (measurableSet_dyadOrdered_prod y)
      have e : (fun ω : (Fin 2 → C(I, ℝ)) × (Fin 2 → ℝ) =>
          (dyadOrdered (y + ω.2) y).indicator (fun _ => Φ (y + ω.2)) ω.1) = S.indicator fun ω => Φ (y + ω.2) := rfl
      have i : Integrable (S.indicator fun ω => Φ (y + ω.2)) (motionLaw 2) := by
        refine Integrable.indicator ?_ mS
        exact (integrable_const (M + M)).mono' (cΦ.measurable.comp (measurable_const.add
          measurable_snd)).aestronglyMeasurable (.of_forall fun ω => bΦ _)
      rw [e, motionLaw, integral_prod_symm _ i, ← gauss fun x => q x * g x]
      refine integral_congr_ae (.of_forall fun u => ?_)
      have a : (fun w => S.indicator (fun ω => Φ (y + ω.2)) (w, u)) =
          (dyadOrdered (y + u) y).indicator fun _ => Φ (y + u) := rfl
      change ∫ w, S.indicator (fun ω => Φ (y + ω.2)) (w, u) ∂freeLaw 2 = q (y + u) * g (y + u)
      rw [a, integral_indicator_const _ (measurableSet_dyadOrdered _ _), smul_eq_mul, Measure.real]
      change q (y + u) * Φ (y + u) = q (y + u) * g (y + u)
      by_cases h : StrictMono (y + u)
      · have h01 : (y + u) 0 < (y + u) 1 := h (by decide)
        have : g (s (y + u)) = 0 := gz _ (by
          simp only [hs, Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact not_lt.2 h01.le)
        simp only [hΦ, this, sub_zero]
      · have : q (y + u) = 0 := by simp only [hq, freeLaw_dyadOrdered_eq_zero h, ENNReal.toReal_zero]
        rw [this, zero_mul, zero_mul]
    rw [lhs, rhs] at main
    -- change of variables in the exchanged term
    have sw : ∫ x, ρ (x - y) * g (s x) = ∫ x, ρ (s x - y) * g x := by
      have mp := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1)
      have es : ∀ x : Fin 2 → ℝ,
          MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1) x = s x := fun x => by
        funext i
        have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1) x
          (Equiv.swap (0 : Fin 2) 1 i)
        rwa [Equiv.swap_apply_self] at this
      have := mp.integral_comp' (fun x => ρ (x - y) * g (s x))
      simp only [es, ss] at this
      exact this.symm
    have supp2 : HasCompactSupport fun x => g (s x) := by
      set hs' : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) := Homeomorph.piCongrLeft (Y := fun _ => ℝ) (Equiv.swap (0 : Fin 2) 1)
      have es : (fun x => g (s x)) = g ∘ hs' := by
        funext x
        simp only [Function.comp]
        congr 1
        funext i
        have := Homeomorph.piCongrLeft_apply_apply (Y := fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1) x
          (Equiv.swap (0 : Fin 2) 1 i)
        rw [Equiv.swap_apply_self] at this
        exact this.symm
      rw [es]
      exact cg.comp_homeomorph hs'
    have i1 : Integrable fun x => ρ (x - y) * g x := (cρ1.mul cgc).integrable_of_hasCompactSupport cg.mul_left
    have i2 : Integrable fun x => ρ (x - y) * g (s x) :=
      (cρ1.mul (cgc.comp cs)).integrable_of_hasCompactSupport supp2.mul_left
    have i3 : Integrable fun x => ρ (s x - y) * g x := (cρ2.mul cgc).integrable_of_hasCompactSupport cg.mul_left
    have i4 : Integrable fun x => ρ (x - y) * (q x * g x) := by
      have b : Integrable fun x => q x * (ρ (x - y) * g x) :=
        i1.bdd_mul mq.aestronglyMeasurable (.of_forall fun x => (Real.norm_eq_abs _).le.trans (q1 x))
      exact b.congr (.of_forall fun x => by ring)
    have l1 : ∫ x, ρ (x - y) * Φ x = (∫ x, ρ (x - y) * g x) - ∫ x, ρ (s x - y) * g x := by
      rw [← sw, ← integral_sub i1 i2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hΦ]; ring
    have l2 : ∫ x, g x • F x = (∫ x, ρ (x - y) * (q x * g x)) - (∫ x, ρ (x - y) * g x) + ∫ x, ρ (s x - y) * g x := by
      have i5 : Integrable fun x => ρ (x - y) * (q x * g x) - ρ (x - y) * g x := i4.sub i1
      rw [← integral_sub i4 i1, ← integral_add i5 i3]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [hF, smul_eq_mul]; ring
    rw [l2, ← main, l1]
    ring

/-- the value at the dyadic times -/
theorem gap_dyad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (bridge2 (gapDyad a b)).toReal = gapValue a b := by
  set y : Fin 2 → ℝ := ![0, a] with hy
  have my : StrictMono y := by
    rw [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one]
    simpa [hy] using ha
  have ya : y 1 - y 0 = a := by simp [hy]
  have h2 := ae_gap_dyad my
  rw [ya] at h2
  -- in the coordinates `(x₀, b)`
  set P : ℝ → Prop := fun c => 0 < c → (bridge2 (gapDyad a c)).toReal = gapValue a c with hP
  have h3 : ∀ᵐ c : ℝ, P c := by
    have mp := volume_preserving_finTwoArrow ℝ
    have h4 : ∀ᵐ p : ℝ × ℝ, P (p.2 - p.1) := by
      have := (mp.symm _).quasiMeasurePreserving.ae h2
      refine this.mono fun p hp h => ?_
      have e0 : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p 0 = p.1 := rfl
      have e1 : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p 1 = p.2 := rfl
      have := hp (by rw [mem_ofPred_eq, e0, e1]; exact sub_pos.1 h)
      rwa [e0, e1] at this
    have sh := measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
    have h5 : ∀ᵐ p : ℝ × ℝ, P p.2 := by
      have := sh.quasiMeasurePreserving.ae h4
      exact this.mono fun p hp => by simpa using hp
    obtain ⟨c, hc⟩ := (Measure.ae_ae_of_ae_prod h5).exists
    exact hc
  have dense : Dense {c : ℝ | P c} := Measure.dense_of_ae h3
  have mono : Monotone fun c => (bridge2 (gapDyad a c)).toReal := fun c d h =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (gapDyad_mono h))
  have cont : Continuous (gapValue a) := continuous_gapValue.comp (continuous_const.prodMk continuous_id)
  refine le_antisymm ?_ ?_
  · -- from the right
    have : ∀ d, b < d → (bridge2 (gapDyad a b)).toReal ≤ gapValue a d := fun d hd => by
      obtain ⟨c, hc, h1, h2⟩ := dense.exists_between hd
      refine (mono h1.le).trans ((hc (hb.trans h1)).le.trans ?_)
      simp only [gapValue]
      exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h2.le ha.le))) 1
    exact ge_of_tendsto (cont.continuousWithinAt (s := Ioi b)) (eventually_nhdsWithin_of_forall this)
  · have : ∀ d ∈ Ioo 0 b, gapValue a d ≤ (bridge2 (gapDyad a b)).toReal := fun d hd => by
      obtain ⟨c, hc, h1, h2⟩ := dense.exists_between hd.2
      refine le_trans ?_ ((hc (hd.1.trans h1)).ge.trans (mono h2.le))
      simp only [gapValue]
      exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h1.le ha.le))) 1
    refine le_of_tendsto (cont.continuousWithinAt (s := Iio b)) ?_
    filter_upwards [Ioo_mem_nhdsLT hb] with d hd using this d hd

/-- the value for all times -/
theorem gap_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (bridge2 (gapPos a b)).toReal = gapValue a b := by
  refine le_antisymm ?_ ?_
  · rw [← gap_dyad ha hb]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (gapPos_subset_gapDyad _ _))
  · have h : ∀ ε ∈ Ioo 0 (min a b), gapValue (a - ε) (b - ε) ≤ (bridge2 (gapPos a b)).toReal := fun ε hε => by
      have h1 := hε.2.trans_le (min_le_left a b)
      have h2 := hε.2.trans_le (min_le_right a b)
      rw [← gap_dyad (sub_pos.2 h1) (sub_pos.2 h2)]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
      have := (gapDyad_subset_gapNonneg (a - ε) (b - ε)).trans (gapNonneg_subset_gapPos hε.1)
      simpa only [sub_add_cancel] using this
    have c : Continuous fun ε => gapValue (a - ε) (b - ε) :=
      continuous_gapValue.comp ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))
    have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [sub_zero] at t
    refine le_of_tendsto t ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min ha hb)] with ε hε using h ε hε

/-- **l. 11235-11240**: the least gap of two bridges with initial and terminal gaps `a`, `b` -/
theorem gap_probability {a b r : ℝ} (ha : r < a) (hb : r < b) :
    (standardBrownianBridgeMeasure.prod standardBrownianBridgeMeasure)
      {w | ∀ t : I, r < (1 - (t : ℝ)) * a + t * b + (w.2 t - w.1 t)} =
      ENNReal.ofReal (1 - Real.exp (-((a - r) * (b - r)))) := by
  have e : {w : C(I, ℝ) × C(I, ℝ) | ∀ t : I, r < (1 - (t : ℝ)) * a + t * b + (w.2 t - w.1 t)} =
      gapPos (a - r) (b - r) := by
    ext w
    refine forall_congr' fun t => ?_
    have : gapAt (a - r) (b - r) w t = (1 - (t : ℝ)) * a + t * b + (w.2 t - w.1 t) - r := by
      simp only [gapAt]; ring
    rw [this, sub_pos]
  rw [e]
  change bridge2 _ = ENNReal.ofReal (gapValue (a - r) (b - r))
  rw [← gap_pos (sub_pos.2 ha) (sub_pos.2 hb), ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- touching without crossing has probability zero -/
theorem ae_gap_pos_of_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ w ∂bridge2, w ∈ gapNonneg a b → w ∈ gapPos a b := by
  have sub : gapPos a b ⊆ gapNonneg a b := fun w h t => (h t).le
  have le : (bridge2 (gapNonneg a b)).toReal ≤ gapValue a b := by
    have h : ∀ ε ∈ Ioi (0 : ℝ), (bridge2 (gapNonneg a b)).toReal ≤ gapValue (a + ε) (b + ε) := fun ε hε => by
      rw [← gap_pos (add_pos ha hε) (add_pos hb hε)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (gapNonneg_subset_gapPos hε))
    have c : Continuous fun ε => gapValue (a + ε) (b + ε) :=
      continuous_gapValue.comp ((continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id))
    have t := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [add_zero] at t
    exact ge_of_tendsto t (eventually_nhdsWithin_of_forall h)
  rw [← gap_pos ha hb] at le
  have eq : gapPos a b =ᵐ[bridge2] gapNonneg a b :=
    ae_eq_of_subset_of_measure_ge sub ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 le)
      (measurableSet_gapPos a b).nullMeasurableSet (measure_ne_top _ _)
  exact eq.mem_iff.mono fun w h hw => h.2 hw

/-- the paths ordered at all dyadic times are almost surely ordered at all times -/
theorem ae_ordered_of_dyadOrdered {X Y : Fin l → ℝ} (hX : StrictMono X) (hY : StrictMono Y) :
    ∀ᵐ w ∂freeLaw l, w ∈ dyadOrdered X Y → w ∈ ordered X Y := by
  have pair : ∀ i j : Fin l, i < j → ∀ᵐ w ∂freeLaw l,
      (w i, w j) ∈ gapNonneg (Y j - Y i) (X j - X i) → (w i, w j) ∈ gapPos (Y j - Y i) (X j - X i) := by
    intro i j hij
    have mp : MeasurePreserving (fun w : Fin l → C(I, ℝ) => (w i, w j)) (freeLaw l) bridge2 := by
      refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
      have ind : iIndepFun (fun (k : Fin l) (w : Fin l → C(I, ℝ)) => w k) (freeLaw l) :=
        iIndepFun_pi fun _ => aemeasurable_id
      have := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).1 (ind.indepFun hij.ne)
      rw [this, freeLaw]
      congr 1
      · exact (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) i).map_eq
      · exact (measurePreserving_eval (fun _ : Fin l => standardBrownianBridgeMeasure) j).map_eq
    exact mp.quasiMeasurePreserving.ae (ae_gap_pos_of_nonneg (sub_pos.2 (hY hij)) (sub_pos.2 (hX hij)))
  have all : ∀ᵐ w ∂freeLaw l, ∀ i j : Fin l, i < j →
      (w i, w j) ∈ gapNonneg (Y j - Y i) (X j - X i) → (w i, w j) ∈ gapPos (Y j - Y i) (X j - X i) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases h : i < j
    · exact (pair i j h).mono fun w hw _ => hw
    · exact .of_forall fun w h' => absurd h' h
  refine all.mono fun w hw hd t i j hij => ?_
  have e (s : I) : gapAt (Y j - Y i) (X j - X i) (w i, w j) s = pathAt X Y w s j - pathAt X Y w s i := by
    simp only [gapAt, pathAt]; ring
  have d : (w i, w j) ∈ gapDyad (Y j - Y i) (X j - X i) := fun n k hk => by
    rw [e, sub_pos]
    exact hd n k hk hij
  have := hw i j hij (gapDyad_subset_gapNonneg _ _ d) t
  rwa [e, sub_pos] at this

end SGF.BridgeText

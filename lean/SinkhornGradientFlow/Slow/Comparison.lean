module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
public import SinkhornGradientFlow.Slow.TimeMeas

/-! # A comparison in `L²` and in the supremum norm by Gronwall's inequality (used for l. 18184–18202 and 18312–18326) -/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

namespace SGF.SlowText

/-- Gronwall's inequality for an integrable function -/
theorem gronwall_integral {φ : ℝ → ℝ} {A a b c : ℝ} (hbc : b ≤ c) (A0 : 0 ≤ A) (a0 : 0 ≤ a) (iφ : IntervalIntegrable φ volume b c) (φ0 : ∀ u, 0 ≤ φ u)
    (h : ∀ u ∈ Icc b c, φ u ≤ A + a * ∫ r in b..u, φ r) : ∀ u ∈ Icc b c, φ u ≤ A * Real.exp (a * (u - b)) := by
  set ψ : ℝ → ℝ := fun u => A + a * ∫ r in b..u, φ r with hψ
  have cψ : ContinuousOn ψ (Icc b c) := by
    have := intervalIntegral.continuousOn_primitive_interval' iφ left_mem_uIcc
    rw [uIcc_of_le hbc] at this
    exact continuousOn_const.add (this.const_mul a)
  have ψ0 : ∀ u ∈ Icc b c, 0 ≤ ψ u := fun u hu => add_nonneg A0 (mul_nonneg a0 (intervalIntegral.integral_nonneg hu.1 fun r _ => φ0 r))
  -- the integral of the continuous majorant
  set g : ℝ → ℝ := fun u => ψ (projIcc b c hbc u) with hg
  have cg : Continuous g := cψ.domRestrict.comp continuous_projIcc
  have eg : ∀ u ∈ Icc b c, g u = ψ u := fun u hu => by rw [hg]; dsimp only; rw [projIcc_of_mem hbc hu]
  set Ψ : ℝ → ℝ := fun u => A + a * ∫ r in b..u, g r with hΨ
  have dΨ : ∀ u, HasDerivAt Ψ (a * g u) u := fun u => ((cg.integral_hasStrictDerivAt b u).hasDerivAt.const_mul a).const_add A
  have le1 : ∀ u ∈ Icc b c, ψ u ≤ Ψ u := fun u hu => by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ a0)
    refine intervalIntegral.integral_mono_on hu.1 (iφ.mono_set (by rw [uIcc_of_le hbc, uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)) (cg.intervalIntegrable _ _) fun r hr => ?_
    have hr' : r ∈ Icc b c := ⟨hr.1, hr.2.trans hu.2⟩
    rw [eg r hr']; exact h r hr'
  have Ψ0 : ∀ u ∈ Icc b c, 0 ≤ Ψ u := fun u hu => (ψ0 u hu).trans (le1 u hu)
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := Ψ) (f' := fun u => a * g u) (δ := A) (K := a) (ε := 0) (a := b) (b := c)
    (fun u _ => (dΨ u).continuousAt.continuousWithinAt) (fun u _ => (dΨ u).hasDerivWithinAt) (by simp [hΨ, abs_of_nonneg A0]) fun u hu => by
      have hu' : u ∈ Icc b c := ⟨hu.1, hu.2.le⟩
      rw [eg u hu', norm_mul, Real.norm_of_nonneg a0, add_zero, Real.norm_of_nonneg (ψ0 u hu'), Real.norm_of_nonneg (Ψ0 u hu')]
      exact mul_le_mul_of_nonneg_left (le1 u hu') a0
  intro u hu
  have h1 := key u hu
  rw [gronwallBound_ε0, Real.norm_of_nonneg (Ψ0 u hu)] at h1
  exact (h u hu).trans ((le1 u hu).trans h1)

section l2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ofReal_sqrt_integral {f : Ω → ℝ} (hf : MemLp f 2 P) : ENNReal.ofReal √(∫ w, f w ^ 2 ∂P) = eLpNorm f 2 P := by
  have h := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [h]
  congr 1
  rw [Real.sqrt_eq_rpow]
  simp

theorem sqrt_integral_le {f : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : eLpNorm f 2 P ≤ ENNReal.ofReal K) : √(∫ w, f w ^ 2 ∂P) ≤ K := by
  have hf2 : MemLp f 2 P := memLp_iff_eLpNorm_of_ne_zero (by norm_num) |>.2 (h.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_sqrt_integral hf2] at h
  exact (ENNReal.ofReal_le_ofReal_iff hK).1 h

theorem sqrt_integral_add_le {f g h : Ω → ℝ} (hg : MemLp g 2 P) (hh : MemLp h 2 P) (e : ∀ᵐ w ∂P, |f w| ≤ |g w| + |h w|) (hf : AEStronglyMeasurable f P) :
    √(∫ w, f w ^ 2 ∂P) ≤ √(∫ w, g w ^ 2 ∂P) + √(∫ w, h w ^ 2 ∂P) := by
  refine sqrt_integral_le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ofReal_sqrt_integral hg, ofReal_sqrt_integral hh]
  have h1 : eLpNorm f 2 P ≤ eLpNorm ((fun w => ‖g w‖) + fun w => ‖h w‖) 2 P := eLpNorm_mono_ae hf (e.mono fun w hw => by
    rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hw.trans (le_abs_self _))
  refine h1.trans ((eLpNorm_add_le (by norm_num)).trans (le_of_eq ?_))
  rw [eLpNorm_norm _ hg.aestronglyMeasurable, eLpNorm_norm _ hh.aestronglyMeasurable]

variable [IsProbabilityMeasure P]

/-- Minkowski's integral inequality in the form used here -/
theorem sqrt_integral_le_of_path {X : Ω → ℝ} {G : ℝ → Ω → ℝ} (mX : AEStronglyMeasurable X P) (mG : Measurable (Function.uncurry G)) {δ b c : ℝ} (hbc : b ≤ c) (δ0 : 0 ≤ δ)
    (h : ∀ᵐ w ∂P, |X w| ≤ δ + |∫ r in b..c, G r w|) {β : ℝ → ℝ} (iβ : IntervalIntegrable β volume b c) (hG : ∀ r ∈ Icc b c, MemLp (G r) 2 P ∧ √(∫ w, G r w ^ 2 ∂P) ≤ β r) :
    √(∫ w, X w ^ 2 ∂P) ≤ δ + ∫ r in b..c, β r := by
  have β0 : ∀ r ∈ Icc b c, 0 ≤ β r := fun r hr => (Real.sqrt_nonneg _).trans (hG r hr).2
  have I0 : 0 ≤ ∫ r in b..c, β r := intervalIntegral.integral_nonneg hbc β0
  refine sqrt_integral_le (add_nonneg δ0 I0) ?_
  have m1 : AEStronglyMeasurable (Function.uncurry fun w r => G r w) (P.prod (volume.restrict (Ioc b c))) := (mG.comp measurable_swap).aestronglyMeasurable
  have h1 : eLpNorm (fun w => ∫ r in Ioc b c, G r w) 2 P ≤ ∫⁻ r in Ioc b c, eLpNorm (fun w => G r w) 2 P :=
    TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top m1 (by norm_num) (by norm_num)
  have h2 : ∫⁻ r in Ioc b c, eLpNorm (fun w => G r w) 2 P ≤ ENNReal.ofReal (∫ r in b..c, β r) := by
    rw [intervalIntegral.integral_of_le hbc, ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).1 iβ) ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => β0 r ⟨hr.1.le, hr.2⟩))]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have := hG r ⟨hr.1.le, hr.2⟩
    rw [← ofReal_sqrt_integral this.1]
    exact ENNReal.ofReal_le_ofReal this.2
  have m2 : AEStronglyMeasurable (fun w => ∫ r in Ioc b c, G r w) P := m1.integral_prod_right'
  have h3 : eLpNorm X 2 P ≤ eLpNorm ((fun _ => δ) + fun w => ‖∫ r in Ioc b c, G r w‖) 2 P := eLpNorm_mono_ae mX (h.mono fun w hw => by
    rw [intervalIntegral.integral_of_le hbc] at hw
    rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hw.trans (le_abs_self _))
  refine h3.trans ((eLpNorm_add_le (by norm_num)).trans ?_)
  rw [ENNReal.ofReal_add δ0 I0, eLpNorm_norm _ m2]
  refine add_le_add ?_ (h1.trans h2)
  exact (eLpNorm_le_of_ae_bound (C := δ) aestronglyMeasurable_const (.of_forall fun _ => by rw [Real.norm_of_nonneg δ0])).trans (by simp)

/-- **l. 18184–18202**: the two applications of Gronwall's inequality -/
theorem track {E G : ℝ → Ω → ℝ} (mE : Measurable (Function.uncurry E)) (mG : Measurable (Function.uncurry G)) {U δ γ C M a K : ℝ} (U0 : 0 ≤ U) (δ0 : 0 ≤ δ) (γ0 : 0 ≤ γ) (C0 : 0 ≤ C) (M0 : 0 ≤ M) (a0 : 0 ≤ a)
    (h1 : ∀ᵐ w ∂P, ∀ u ∈ Icc 0 U, |E u w| ≤ δ + |∫ r in (0 : ℝ)..u, G r w|)
    (h2 : ∀ r ∈ Icc 0 U, √(∫ w, G r w ^ 2 ∂P) ≤ C * (√(∫ w, E r w ^ 2 ∂P) + γ) + a * √(∫ w, E r w ^ 2 ∂P))
    (h3 : ∀ r ∈ Icc 0 U, ∀ᵐ w ∂P, |G r w| ≤ M * (√(∫ w, E r w ^ 2 ∂P) + γ) + a * |E r w|) (hK : ∀ r ∈ Icc 0 U, ∀ᵐ w ∂P, |E r w| ≤ K) :
    (∀ u ∈ Icc 0 U, √(∫ w, E u w ^ 2 ∂P) ≤ (δ + C * γ * U) * Real.exp ((C + a) * U)) ∧
      ∀ᵐ w ∂P, ∀ u ∈ Icc 0 U, |E u w| ≤ (δ + M * ((δ + C * γ * U) * Real.exp ((C + a) * U) + γ) * U) * Real.exp (a * U) := by
  obtain ⟨w₀, hw₀⟩ := (hK 0 ⟨le_rfl, U0⟩).exists
  have K0 : 0 ≤ K := (abs_nonneg _).trans hw₀
  set d : ℝ → ℝ := fun u => √(∫ w, E u w ^ 2 ∂P) with hd
  have d0 : ∀ u, 0 ≤ d u := fun u => Real.sqrt_nonneg _
  have mEu : ∀ u, Measurable (E u) := fun u => mE.comp measurable_prodMk_left
  have mGu : ∀ u, Measurable (G u) := fun u => mG.comp measurable_prodMk_left
  have md : Measurable d := (((mE.pow_const 2).stronglyMeasurable.integral_prod_right' (f := fun p : ℝ × Ω => E p.1 p.2 ^ 2)).measurable).sqrt
  have dK : ∀ u ∈ Icc 0 U, d u ≤ K := fun u hu => sqrt_integral_le K0 ((eLpNorm_le_of_ae_bound (C := K) (mEu u).aestronglyMeasurable (hK u hu)).trans (by simp))
  have id : IntervalIntegrable d volume 0 U := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le U0]
    exact Integrable.of_bound (μ := volume.restrict (Ioc 0 U)) md.aestronglyMeasurable K ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => by rw [Real.norm_of_nonneg (d0 u)]; exact dK u ⟨hu.1.le, hu.2⟩))
  have sub : ∀ {φ : ℝ → ℝ}, IntervalIntegrable φ volume 0 U → ∀ u ∈ Icc 0 U, IntervalIntegrable φ volume 0 u := fun hφ u hu => hφ.mono_set (by rw [uIcc_of_le U0, uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)
  have MG : ∀ r ∈ Icc 0 U, MemLp (G r) 2 P := fun r hr => MemLp.of_bound (mGu r).aestronglyMeasurable (M * (K + γ) + a * K) (by
    filter_upwards [h3 r hr, hK r hr] with w e1 e2
    exact e1.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (dK r hr) le_rfl) M0) (mul_le_mul_of_nonneg_left e2 a0)))
  have A0 : 0 ≤ δ + C * γ * U := by positivity
  have first : ∀ u ∈ Icc 0 U, d u ≤ (δ + C * γ * U) * Real.exp ((C + a) * U) := by
    have g := gronwall_integral (φ := d) (A := δ + C * γ * U) (a := C + a) U0 A0 (add_nonneg C0 a0) id d0 fun u hu => by
      have iu := sub id u hu
      have ic : IntervalIntegrable (fun _ : ℝ => C * γ) volume 0 u := intervalIntegrable_const
      have := sqrt_integral_le_of_path (mEu u).aestronglyMeasurable mG hu.1 δ0 (h1.mono fun w hw => hw u hu) (β := fun r => C * γ + (C + a) * d r) (ic.add (iu.const_mul _)) fun r hr =>
        ⟨MG r ⟨hr.1, hr.2.trans hu.2⟩, (h2 r ⟨hr.1, hr.2.trans hu.2⟩).trans (le_of_eq (by rw [hd]; ring))⟩
      refine this.trans ?_
      rw [intervalIntegral.integral_add ic (iu.const_mul _), intervalIntegral.integral_const_mul (C + a), intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have : u * (C * γ) ≤ C * γ * U := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu.2 (mul_nonneg C0 γ0)
      linarith
    refine fun u hu => (g u hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) A0)
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left hu.2 (add_nonneg C0 a0)
  refine ⟨first, ?_⟩
  set D := (δ + C * γ * U) * Real.exp ((C + a) * U) with hD
  have D0 : 0 ≤ D := (d0 0).trans (first 0 ⟨le_rfl, U0⟩)
  have hS1 : MeasurableSet {p : ℝ × Ω | |G p.1 p.2| ≤ M * (D + γ) + a * |E p.1 p.2|} := measurableSet_le mG.abs ((mE.abs.const_mul a).const_add _)
  have hS2 : MeasurableSet {p : ℝ × Ω | |E p.1 p.2| ≤ K} := measurableSet_le mE.abs measurable_const
  have s1 := ae_swap_of (P := P) hS1 (b := 0) (c := U) fun r hr => (h3 r hr).mono fun w hw => hw.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (first r hr) le_rfl) M0) le_rfl)
  filter_upwards [h1, s1, ae_swap_of (P := P) hS2 (b := 0) (c := U) hK] with w hw k1 k2
  have iE : IntervalIntegrable (fun r => |E r w|) volume 0 U := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le U0]
    exact Integrable.of_bound (μ := volume.restrict (Ioc 0 U)) (mE.comp measurable_prodMk_right).abs.aestronglyMeasurable K ((ae_restrict_iff' measurableSet_Ioc).2 (k2.mono fun u hu hi => by
      rw [norm_abs_eq_norm]; exact hu ⟨hi.1.le, hi.2⟩))
  have B0 : 0 ≤ M * (D + γ) := by positivity
  have g := gronwall_integral (φ := fun r => |E r w|) (A := δ + M * (D + γ) * U) (a := a) U0 (by positivity) a0 iE (fun _ => abs_nonneg _) fun u hu => by
    have iu := sub iE u hu
    have ic : IntervalIntegrable (fun _ : ℝ => M * (D + γ)) volume 0 u := intervalIntegrable_const
    refine (hw u hu).trans ?_
    have e1 : |∫ r in (0 : ℝ)..u, G r w| ≤ ∫ r in (0 : ℝ)..u, (M * (D + γ) + a * |E r w|) :=
      intervalIntegral.norm_integral_le_of_norm_le (f := fun r => G r w) hu.1 (k1.mono fun r hr hi => hr ⟨hi.1.le, hi.2.trans hu.2⟩) (ic.add (iu.const_mul a))
    rw [intervalIntegral.integral_add ic (iu.const_mul _), intervalIntegral.integral_const_mul a, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at e1
    have : u * (M * (D + γ)) ≤ M * (D + γ) * U := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu.2 B0
    linarith
  refine fun u hu => (g u hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  rw [sub_zero]; exact mul_le_mul_of_nonneg_left hu.2 a0

end l2

end SGF.SlowText

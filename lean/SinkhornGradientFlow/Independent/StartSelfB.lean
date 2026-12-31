module

public import SinkhornGradientFlow.Independent.StartSelfA
public import SinkhornGradientFlow.Independent.StartRowMeans
public import SinkhornGradientFlow.Independent.StartPlanA
public import SinkhornGradientFlow.Independent.StartRows
public import SinkhornGradientFlow.Plans.LimitPair
public import SinkhornGradientFlow.Plans.DensityCoupling

/-! # Proof of Lemma C.10: entropy and rows of two couplings (lines 17131 to 17149) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

/-- the symmetrised entropy of two couplings whose log-ratio is a bounded function plus functions of one variable,
ll. 17131–17140 -/
lemma sym_entropy_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : α × β → ℝ} (a0 : ∀ z, 0 < a z) (b0 : ∀ z, 0 < b z)
    (ma : Measurable a) (mb : Measurable b)
    (c1 : IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (a z)) μ ν)
    (c0 : IsCoupling ((μ.prod ν).withDensity fun z => ENNReal.ofReal (b z)) μ ν) {I : α × β → ℝ} (mI : Measurable I)
    {K : ℝ} (K0 : 0 ≤ K) (Ib : ∀ z, |I z| ≤ K) {F : α → ℝ} {G : β → ℝ} (iF : Integrable F μ) (iG : Integrable G ν)
    (split : ∀ z, Real.log (a z) - Real.log (b z) = I z + F z.1 + G z.2) :
    Integrable (fun z => (a z - b z) * (Real.log (a z) - Real.log (b z))) (μ.prod ν) ∧
      ∫ z, (a z - b z) * (Real.log (a z) - Real.log (b z)) ∂(μ.prod ν) ≤ K ^ 2 ∧
      ((μ.prod ν).withDensity fun z => ENNReal.ofReal (a z))
          ≪ (μ.prod ν).withDensity (fun z => ENNReal.ofReal (b z)) ∧
      klDiv ((μ.prod ν).withDensity fun z => ENNReal.ofReal (a z))
          ((μ.prod ν).withDensity fun z => ENNReal.ofReal (b z))
        ≤ ENNReal.ofReal (∫ z, (a z - b z) * (Real.log (a z) - Real.log (b z)) ∂(μ.prod ν)) := by
  set M : Measure (α × β) := μ.prod ν with hM
  set π1 : Measure (α × β) := M.withDensity fun z => ENNReal.ofReal (a z) with hπ1
  set π0 : Measure (α × β) := M.withDensity fun z => ENNReal.ofReal (b z) with hπ0
  have prob : ∀ π : Measure (α × β), IsCoupling π μ ν → IsProbabilityMeasure π := by
    intro π c
    refine ⟨?_⟩
    have k := congrArg (fun m : Measure α => m univ) c.fst_eq
    simpa only [Measure.fst_univ, measure_univ] using k
  have P1 := prob π1 c1
  have P0 := prob π0 c0
  have ia : Integrable a M := by
    have k := (integrable_withDensity_ofReal_iff (f := fun _ => (1 : ℝ)) ma (fun z => (a0 z).le)).1
      (integrable_const (μ := π1) _)
    simpa only [mul_one] using k
  have ib : Integrable b M := by
    have k := (integrable_withDensity_ofReal_iff (f := fun _ => (1 : ℝ)) mb (fun z => (b0 z).le)).1
      (integrable_const (μ := π0) _)
    simpa only [mul_one] using k
  have i1 : ∀ F : α × β → ℝ, ∫ z, F z ∂π1 = ∫ z, a z * F z ∂M := fun F => by
    rw [hπ1, integral_withDensity_eq_integral_toReal_smul ma.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun z => by
      dsimp only
      rw [ENNReal.toReal_ofReal (a0 z).le, smul_eq_mul])
  have i0 : ∀ F : α × β → ℝ, ∫ z, F z ∂π0 = ∫ z, b z * F z ∂M := fun F => by
    rw [hπ0, integral_withDensity_eq_integral_toReal_smul mb.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun z => by
      dsimp only
      rw [ENNReal.toReal_ofReal (b0 z).le, smul_eq_mul])
  have mass_a : ∫ z, a z ∂M = 1 := by
    have k := i1 fun _ => 1
    simp only [mul_one, integral_const, probReal_univ, one_smul] at k
    exact k.symm
  have mass_b : ∫ z, b z ∂M = 1 := by
    have k := i0 fun _ => 1
    simp only [mul_one, integral_const, probReal_univ, one_smul] at k
    exact k.symm
  set L : α × β → ℝ := fun z => Real.log (a z) - Real.log (b z) with hL
  have mL : Measurable L := ma.log.sub mb.log
  have intL : ∀ π : Measure (α × β), IsCoupling π μ ν → IsProbabilityMeasure π →
      Integrable L π ∧ ∫ z, L z ∂π = ∫ z, I z ∂π + ∫ u, F u ∂μ + ∫ u, G u ∂ν := by
    intro π c P
    have j1 : Integrable I π := (integrable_const K).mono' mI.aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact Ib z)
    have j2 : Integrable (fun z => F z.1) π := c.integrable_comp_fst iF
    have j3 : Integrable (fun z => G z.2) π := c.integrable_comp_snd iG
    have j4 : Integrable (fun z => I z + F z.1) π := j1.add j2
    have e : L = fun z => I z + F z.1 + G z.2 := funext split
    refine ⟨e ▸ j4.add j3, ?_⟩
    rw [e, integral_add j4 j3, integral_add j1 j2, c.integral_comp_fst iF.aestronglyMeasurable,
      c.integral_comp_snd iG.aestronglyMeasurable]
  have L1 := intL π1 c1 P1
  have L0 := intL π0 c0 P0
  have aL : Integrable (fun z => a z * L z) M :=
    (integrable_withDensity_ofReal_iff (f := L) ma (fun z => (a0 z).le)).1 L1.1
  have bL : Integrable (fun z => b z * L z) M :=
    (integrable_withDensity_ofReal_iff (f := L) mb (fun z => (b0 z).le)).1 L0.1
  have De : (fun z => (a z - b z) * (Real.log (a z) - Real.log (b z))) = fun z => a z * L z - b z * L z :=
    funext fun z => by rw [sub_mul]
  have iD : Integrable (fun z => (a z - b z) * (Real.log (a z) - Real.log (b z))) M := De ▸ aL.sub bL
  set D : ℝ := ∫ z, (a z - b z) * (Real.log (a z) - Real.log (b z)) ∂M with hD
  have Deq : D = ∫ z, L z ∂π1 - ∫ z, L z ∂π0 := by
    rw [hD, De, integral_sub aL bL, i1, i0]
  set T : ℝ := ∫ z, |a z - b z| ∂M with hT
  have T0 : 0 ≤ T := integral_nonneg fun _ => abs_nonneg _
  have TD : T ^ 2 ≤ D := sq_integral_abs_sub_le a0 b0 ia ib mass_a mass_b iD
  have DT : D ≤ K * T := by
    have aI : Integrable (fun z => a z * I z) M := ia.mul_bdd (c := K) mI.aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact Ib z)
    have bI : Integrable (fun z => b z * I z) M := ib.mul_bdd (c := K) mI.aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact Ib z)
    have e : D = ∫ z, (a z * I z - b z * I z) ∂M := by
      rw [integral_sub aI bI, ← i1, ← i0, Deq, L1.2, L0.2]
      ring
    have j1 : Integrable (fun z => a z * I z - b z * I z) M := aI.sub bI
    have j2 : Integrable (fun z => K * |a z - b z|) M := (ia.sub ib).abs.const_mul _
    rw [e, hT, ← integral_const_mul]
    refine integral_mono j1 j2 fun z => ?_
    rw [← sub_mul, mul_comm K]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Ib z) (abs_nonneg _)
  have D0 : 0 ≤ D := (sq_nonneg T).trans TD
  have Db : D ≤ K ^ 2 := by
    have q1 : D * D ≤ K ^ 2 * D := by
      have k := pow_le_pow_left₀ D0 DT 2
      rw [mul_pow] at k
      rw [← sq]
      exact k.trans (mul_le_mul_of_nonneg_left TD (sq_nonneg _))
    rcases D0.eq_or_lt with z | z
    · rw [← z]
      positivity
    · exact le_of_mul_le_mul_right q1 z
  have π10 : π1 = π0.withDensity fun z => ENNReal.ofReal (Real.exp (L z)) := by
    rw [hπ0, hπ1, ← withDensity_mul _ mb.ennreal_ofReal mL.exp.ennreal_ofReal]
    refine congrArg _ (funext fun z => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (b0 z).le, hL]
    dsimp only
    rw [Real.exp_sub, Real.exp_log (a0 z), Real.exp_log (b0 z), mul_div_cancel₀ _ (b0 z).ne']
  have ac : π1 ≪ π0 := by
    rw [π10]
    exact withDensity_absolutelyContinuous _ _
  have llr1 : llr π1 π0 =ᵐ[π1] L := by
    refine ac.ae_le ?_
    have r := Measure.rnDeriv_withDensity π0 mL.exp.ennreal_ofReal
    rw [← π10] at r
    filter_upwards [r] with z hz
    unfold llr
    rw [hz, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have neg : ∫ z, L z ∂π0 ≤ 0 := by
    have j : Integrable (fun z => a z - b z) M := ia.sub ib
    have le : ∫ z, (b z * L z) ∂M ≤ ∫ z, (a z - b z) ∂M := by
      refine integral_mono bL j fun z => ?_
      have l := Real.log_le_sub_one_of_pos (div_pos (a0 z) (b0 z))
      rw [Real.log_div (a0 z).ne' (b0 z).ne'] at l
      refine (mul_le_mul_of_nonneg_left l (b0 z).le).trans_eq ?_
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (b0 z).ne']
    rw [integral_sub ia ib, mass_a, mass_b, sub_self] at le
    rw [i0]
    exact le
  refine ⟨iD, Db, ac, ?_⟩
  rw [klDiv_of_ac_of_integrable ac (L1.1.congr llr1.symm), integral_congr_ae llr1]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  linarith

/-- the rows of a coupling of two standard Gaussians against the Gaussian rows, l. 17141 -/
lemma gauss_rows {a : ℝ × ℝ → ℝ} (a0 : ∀ z, 0 < a z) (ma : Measurable a) {d : ℝ} (d1 : d ^ 2 < 1)
    (c1 : IsCoupling (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z => ENNReal.ofReal (a z))
      (gaussianReal 0 1) (gaussianReal 0 1))
    (c0 : IsCoupling (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z =>
      ENNReal.ofReal (gk d z.1 z.2)) (gaussianReal 0 1) (gaussianReal 0 1))
    (ac : ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity (fun z => ENNReal.ofReal (a z))
      ≪ ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z => ENNReal.ofReal (gk d z.1 z.2))
    {D : ℝ} (D0 : 0 ≤ D)
    (kl : klDiv (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z => ENNReal.ofReal (a z))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity fun z => ENNReal.ofReal (gk d z.1 z.2))
        ≤ ENNReal.ofReal D) :
    ∫ u, (∫ v, a (u, v) * v ∂gaussianReal 0 1 - d * u) ^ 2 ∂gaussianReal 0 1 ≤ 2 * D := by
  set M : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1) with hM
  set π1 : Measure (ℝ × ℝ) := M.withDensity fun z => ENNReal.ofReal (a z) with hπ1
  set π0 : Measure (ℝ × ℝ) := M.withDensity fun z => ENNReal.ofReal (gk d z.1 z.2) with hπ0
  have prob : ∀ π : Measure (ℝ × ℝ), IsCoupling π (gaussianReal 0 1) (gaussianReal 0 1) → IsProbabilityMeasure π := by
    intro π c
    refine ⟨?_⟩
    have k := congrArg (fun m : Measure ℝ => m univ) c.fst_eq
    simpa only [Measure.fst_univ, measure_univ] using k
  have P1 := prob π1 c1
  have P0 := prob π0 c0
  have mb : Measurable fun z : ℝ × ℝ => gk d z.1 z.2 := measurable_gk d
  have rowa : ∀ᵐ u ∂gaussianReal 0 1, ∫⁻ v, ENNReal.ofReal (a (u, v)) ∂gaussianReal 0 1 = 1 :=
    ae_lintegral_row_eq_one ma.ennreal_ofReal c1
  set G1 : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (a z) with hG1
  have mG1 : Measurable G1 := ma.ennreal_ofReal
  set N : ℝ → ℝ≥0∞ := fun u => ∫⁻ v, G1 (u, v) ∂gaussianReal 0 1 with hN
  have mN : Measurable N := mG1.lintegral_prod_right'
  set G2 : ℝ × ℝ → ℝ≥0∞ := fun z => if N z.1 = 1 then G1 z else 1 with hG2
  have mG2 : Measurable G2 := Measurable.ite ((mN.comp measurable_fst) (measurableSet_singleton 1)) mG1
    measurable_const
  have N2 : ∀ u, ∫⁻ v, G2 (u, v) ∂gaussianReal 0 1 = 1 := fun u => by
    by_cases hu : N u = 1
    · simp only [hG2, hu, ite_true]
      exact hu
    · simp only [hG2, hu, ite_false, lintegral_const, measure_univ, mul_one]
  have eq2 : π1 = M.withDensity G2 := by
    refine withDensity_congr_ae ?_
    have k : ∀ᵐ u ∂gaussianReal 0 1, N u = 1 := rowa
    have k' : ∀ᵐ z ∂M, N z.1 = 1 := Measure.quasiMeasurePreserving_fst.ae k
    filter_upwards [k'] with z hz
    exact (if_pos hz).symm
  obtain ⟨-, ck1⟩ := condKernel_withDensity_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) mG2 (ρ := π1) eq2
    (fun u => by rw [N2]; exact one_ne_zero) (fun u => by rw [N2]; exact ENNReal.one_ne_top)
  have l0 : ∀ u, ∫⁻ y, ENNReal.ofReal (gk d u y) ∂gaussianReal 0 1 = 1 := fun u => lintegral_gk d1 u
  obtain ⟨-, ck0⟩ := condKernel_withDensity_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    mb.ennreal_ofReal (ρ := π0) rfl (fun u => by rw [l0]; exact one_ne_zero)
    (fun u => by rw [l0]; exact ENNReal.one_ne_top)
  rw [c1.fst_eq] at ck1
  rw [c0.fst_eq] at ck0
  have row0 : ∀ᵐ u ∂gaussianReal 0 1, π0.condKernel u = gaussianReal (d * u) (vsq d) := by
    filter_upwards [ck0] with u hu
    rw [hu, ← gauss_withDensity d1 u]
    refine congrArg _ (funext fun y => ?_)
    rw [l0, inv_one, one_mul]
  set m1 : ℝ → ℝ := fun u => ∫ v, a (u, v) * v ∂gaussianReal 0 1 with hm1
  have row1 : ∀ᵐ u ∂gaussianReal 0 1, ∫ y, y ∂π1.condKernel u = m1 u := by
    filter_upwards [ck1, rowa] with u hu hr
    have e : (fun y => (∫⁻ y', G2 (u, y') ∂gaussianReal 0 1)⁻¹ * G2 (u, y)) = fun y => ENNReal.ofReal (a (u, y)) := by
      funext y
      rw [N2, inv_one, one_mul]
      exact if_pos (show N u = 1 from hr)
    rw [hu, e, integral_withDensity_eq_integral_toReal_smul
      (show Measurable fun y => ENNReal.ofReal (a (u, y)) from mG1.comp measurable_prodMk_left)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [ENNReal.toReal_ofReal (a0 _).le, smul_eq_mul])
  have hrow : ∀ᵐ u ∂π0.fst, ∀ e : ℝ, ‖e‖ = 1 → ∀ c : ℝ,
      Integrable (fun z => Real.exp (c * ⟪e, z - ∫ z', z' ∂π0.condKernel u⟫)) (π0.condKernel u) ∧
      ∫ z, Real.exp (c * ⟪e, z - ∫ z', z' ∂π0.condKernel u⟫) ∂π0.condKernel u ≤ Real.exp (1 / 2 * c ^ 2) := by
    rw [c0.fst_eq]
    filter_upwards [row0] with u hu e he c
    have e2 : e ^ 2 = 1 := by
      rw [← sq_abs, ← Real.norm_eq_abs, he, one_pow]
    rw [hu, integral_id_gaussianReal]
    have f : (fun z => Real.exp (c * ⟪e, z - d * u⟫))
        = fun z => Real.exp (-(c * e * (d * u))) * Real.exp (c * e * z) := funext fun z => by
      rw [← Real.exp_add, RCLike.inner_apply, conj_trivial]
      congr 1
      ring
    rw [f]
    refine ⟨(integrable_exp_mul_gaussianReal _).const_mul _, ?_⟩
    have mg := congrFun (mgf_id_gaussianReal (μ := d * u) (v := vsq d)) (c * e)
    unfold mgf at mg
    simp only [id_eq] at mg
    rw [integral_const_mul, mg, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [coe_vsq d1.le, mul_pow, e2]
    have := mul_nonneg (sq_nonneg d) (sq_nonneg c)
    linear_combination (1 / 2 : ℝ) * this
  have rm := row_means (V := ℝ) (π := π1) (ρ := π0) (C := 1 / 2) (by norm_num) ac
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top kl) hrow
  rw [c1.fst_eq, c0.fst_eq, klDiv_self, mul_zero, add_zero, show (4 * (1 / 2) : ℝ) = 2 by norm_num] at rm
  have mm1 : StronglyMeasurable m1 := by
    have k : Measurable fun z : ℝ × ℝ => a z * z.2 := ma.mul measurable_snd
    exact k.stronglyMeasurable.integral_prod_right'
  have le : ∫⁻ u, ENNReal.ofReal ((m1 u - d * u) ^ 2) ∂gaussianReal 0 1 ≤ ENNReal.ofReal (2 * D) := by
    have e : ∫⁻ u, ENNReal.ofReal (‖∫ z, z ∂π1.condKernel u - ∫ z, z ∂π0.condKernel u‖ ^ 2) ∂gaussianReal 0 1
        = ∫⁻ u, ENNReal.ofReal ((m1 u - d * u) ^ 2) ∂gaussianReal 0 1 := by
      refine lintegral_congr_ae ?_
      filter_upwards [row0, row1] with u h0 h1
      rw [h1, h0, integral_id_gaussianReal, Real.norm_eq_abs, sq_abs]
    rw [← e, ENNReal.ofReal_mul zero_le_two]
    exact rm.trans (mul_le_mul_right kl _)
  have mm : AEStronglyMeasurable (fun u => (m1 u - d * u) ^ 2) (gaussianReal 0 1) :=
    ((mm1.measurable.sub (measurable_id.const_mul d)).pow_const 2).aestronglyMeasurable
  change ∫ u, (m1 u - d * u) ^ 2 ∂gaussianReal 0 1 ≤ 2 * D
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) mm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) le

end SGF.StartText

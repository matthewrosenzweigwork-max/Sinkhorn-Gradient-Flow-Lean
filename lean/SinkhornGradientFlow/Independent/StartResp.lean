module

public import SinkhornGradientFlow.Independent.StartPerturb
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.WithDensity

/-! # Proof of Lemma C.10: the setting of the linear response (lines 17025 to 17043) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

/-! ### fibres from conditional expectations -/

/-- `condExp F = g(h)` read on the fibres -/
lemma ae_fibre_eq_of_condExp {B C : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ) (ρ0 : ∀ w, 0 ≤ ρ w)
    (ρC : ∀ w, ρ w ≤ C) [IsFiniteMeasure ((dens B ρ).map Lm)] {f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ}
    (mf : Measurable f) (iF : Integrable (fun w => f (Lm w)) (ref ι B)) {g : ℝ → ℝ} (mg : Measurable g)
    (ig : Integrable g (lineGaussian B))
    (mass : ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) ∂stdGaussian (EuclideanSpace ℝ ι) = 1)
    (eq : ((dens B ρ).map Lm)[f | MeasurableSpace.comap lastPart inferInstance] =ᵐ[(dens B ρ).map Lm]
      fun z => g (lastPart z)) :
    ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) * f (Lm (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι) = g h := by
  have mle := (measurable_lastPart (ι := ι)).comap_le
  have i1 : Integrable f ((dens B ρ).map Lm) := by
    rw [integrable_map_measure mf.aestronglyMeasurable measurable_Lm.aemeasurable]
    exact (integrable_dens mρ ρ0 ρC iF).2
  have a := (integrable_dens mρ ρ0 ρC iF).1
  have iI : Integrable (fun h => ∫ y, ρ (y, h) * f (Lm (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι))
      (lineGaussian B) := a.integral_prod_right
  have ig' : Integrable (fun w : EuclideanSpace ℝ ι × ℝ => g w.2) (ref ι B) := ig.comp_snd _
  have mgz : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => g (lastPart z) := mg.comp measurable_lastPart
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ g iI ig fun S mS _ => ?_
  have s1 := setIntegral_condExp mle i1 (s := lastPart ⁻¹' S) ⟨S, mS, rfl⟩
  have s2 : ∫ z in lastPart ⁻¹' S, ((dens B ρ).map Lm)[f | MeasurableSpace.comap lastPart inferInstance] z
      ∂(dens B ρ).map Lm = ∫ z in lastPart ⁻¹' S, g (lastPart z) ∂(dens B ρ).map Lm :=
    integral_congr_ae (ae_restrict_of_ae eq)
  have s3 := s2.symm.trans s1
  rw [setIntegral_image mgz.aestronglyMeasurable mS, setIntegral_image mf.aestronglyMeasurable mS] at s3
  change ∫ w in Prod.snd ⁻¹' S, g w.2 ∂dens B ρ = _ at s3
  rw [setIntegral_dens mρ ρ0 ρC iF mS, setIntegral_dens mρ ρ0 ρC ig' mS] at s3
  rw [← s3]
  refine setIntegral_congr_ae mS ?_
  filter_upwards [mass] with h h1 _
  change ∫ y, ρ (y, h) * g h ∂stdGaussian (EuclideanSpace ℝ ι) = g h
  rw [integral_mul_const, h1, one_mul]

/-- `condExp F ≤ C` read on the fibres -/
lemma ae_fibre_le_of_condExp {B C : ℝ} {ρ : EuclideanSpace ℝ ι × ℝ → ℝ} (mρ : Measurable ρ) (ρ0 : ∀ w, 0 ≤ ρ w)
    (ρC : ∀ w, ρ w ≤ C) [IsFiniteMeasure ((dens B ρ).map Lm)] {f : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ}
    (mf : Measurable f) (iF : Integrable (fun w => f (Lm w)) (ref ι B)) {c : ℝ}
    (mass : ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) ∂stdGaussian (EuclideanSpace ℝ ι) = 1)
    (le : ∀ᵐ z ∂(dens B ρ).map Lm,
      ((dens B ρ).map Lm)[f | MeasurableSpace.comap lastPart inferInstance] z ≤ c) :
    ∀ᵐ h ∂lineGaussian B, ∫ y, ρ (y, h) * f (Lm (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ c := by
  have mle := (measurable_lastPart (ι := ι)).comap_le
  have i1 : Integrable f ((dens B ρ).map Lm) := by
    rw [integrable_map_measure mf.aestronglyMeasurable measurable_Lm.aemeasurable]
    exact (integrable_dens mρ ρ0 ρC iF).2
  have a := (integrable_dens mρ ρ0 ρC iF).1
  have iI : Integrable (fun h => ∫ y, ρ (y, h) * f (Lm (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι))
      (lineGaussian B) := a.integral_prod_right
  refine ae_le_of_forall_setIntegral_le iI (integrable_const c) fun S mS _ => ?_
  have s1 := setIntegral_condExp mle i1 (s := lastPart ⁻¹' S) ⟨S, mS, rfl⟩
  have s2 : ∫ z in lastPart ⁻¹' S, ((dens B ρ).map Lm)[f | MeasurableSpace.comap lastPart inferInstance] z
      ∂(dens B ρ).map Lm ≤ ∫ _ in lastPart ⁻¹' S, c ∂(dens B ρ).map Lm :=
    integral_mono_ae integrable_condExp.integrableOn (integrable_const c) (ae_restrict_of_ae le)
  rw [s1, setIntegral_image aestronglyMeasurable_const mS, setIntegral_image mf.aestronglyMeasurable mS] at s2
  rw [setIntegral_dens mρ ρ0 ρC iF mS, setIntegral_dens mρ ρ0 ρC (integrable_const c) mS] at s2
  refine s2.trans_eq (setIntegral_congr_ae mS ?_)
  filter_upwards [mass] with h h1 _
  rw [integral_mul_const, h1, one_mul]

/-! ### the fibres of the target -/

/-- what the response uses of the conditional laws of `Y` given `V = s` -/
structure Fib (σ : ℝ → EuclideanSpace ℝ ι → ℝ) (m : ℝ → EuclideanSpace ℝ ι) (b Cf Cσ : ℝ) : Prop where
  meas : Measurable (Function.uncurry σ)
  nonneg : ∀ s y, 0 ≤ σ s y
  le : ∀ s y, σ s y ≤ Cσ
  mass : ∀ᵐ s ∂gaussianReal 0 1, ∫ y, σ s y ∂stdGaussian (EuclideanSpace ℝ ι) = 1
  mean : ∀ᵐ s ∂gaussianReal 0 1, ∀ e : EuclideanSpace ℝ ι,
    ∫ y, σ s y * ⟪y, e⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪m s, e⟫
  second : ∀ᵐ s ∂gaussianReal 0 1, ∀ e f : EuclideanSpace ℝ ι,
    ∫ y, σ s y * (⟪y, e⟫ * ⟪y, f⟫) ∂stdGaussian (EuclideanSpace ℝ ι) = b * ⟪e, f⟫
  moment : ∀ᵐ s ∂gaussianReal 0 1, ∫ y, σ s y * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Cf

lemma integrable_exp_quarter :
    Integrable (fun y : EuclideanSpace ℝ ι => Real.exp (‖y‖ ^ 2 / 4)) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [stdGaussian_eq_gaussDensity, integrable_withDensity_iff
    (contDiff_gaussDensity (ι := ι)).continuous.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ ι) (b := (1 / 4 : ℂ))
    (by norm_num) 0 0).norm
  refine (h.const_mul ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι)).congr (.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussDensity_pos y).le, zero_mul, add_zero, Complex.norm_exp]
  have e : (-(1 / 4 : ℂ) * (‖y‖ : ℂ) ^ 2).re = -(1 / 4) * ‖y‖ ^ 2 := by
    rw [show -(1 / 4 : ℂ) * (‖y‖ : ℂ) ^ 2 = ((-(1 / 4) * ‖y‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [e]
  unfold gaussDensity
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

lemma lineGaussian_eq_map {B : ℝ} : lineGaussian B = (gaussianReal 0 1).map (fun s => B * s) := by
  unfold lineGaussian
  refine ((gaussianReal_map_const_mul B).trans ?_).symm
  rw [mul_zero, mul_one]
  rfl

lemma ae_scale {B : ℝ} {P : ℝ → Prop} (h : ∀ᵐ x ∂lineGaussian B, P x) : ∀ᵐ s ∂gaussianReal 0 1, P (B * s) := by
  rw [lineGaussian_eq_map] at h
  exact ae_of_ae_map (measurable_const_mul B).aemeasurable h

/-- **the fibres of the perturbed target**, uniformly in `t` and in the profile -/
lemma resp_fib (ι : Type) [Fintype ι] {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) :
    ∃ Cf Cσ κ₀ : ℝ, 0 < Cf ∧ 0 < Cσ ∧ 0 < κ₀ ∧ ∀ (t : ℝ) (p p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)))
      (r : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ), IsStartTarget B θ₀ c₀ K₀ t p r → ∀ m, IsProfile m κ₀ →
      HasDensity p'.meas (fun z => pertRatio B r m z * splitDensity B z) →
        let ρ' : EuclideanSpace ℝ ι × ℝ → ℝ := fun w => pertRatio B r m (Lm w)
        p'.meas = (dens B ρ').map Lm ∧ Measurable ρ' ∧ (∀ w, 0 ≤ ρ' w) ∧
          (∀ᵐ h ∂lineGaussian B, ∫ y, ρ' (y, h) ∂stdGaussian (EuclideanSpace ℝ ι) = 1) ∧
          p'.meas.map lastPart = lineGaussian B ∧
          Fib (fun s y => ρ' (y, B * s)) m (1 - θ₀ * t ^ 30) Cf Cσ := by
  obtain ⟨_, C, κ₀, κ00, H⟩ := perturbed_target (ι := ι) (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  set Cσ : ℝ := max 1 K₀ + cA ι * κ₀ with hCσ
  have Cσ0 : 0 < Cσ := add_pos_of_pos_of_nonneg (lt_of_lt_of_le one_pos (le_max_left _ _))
    (mul_nonneg cA_pos.le κ00.le)
  refine ⟨max 1 C, Cσ, κ₀, lt_of_lt_of_le one_pos (le_max_left _ _), Cσ0, κ00,
    fun t p p' r hp m hm hd => ?_⟩
  intro ρ'
  obtain ⟨pos, p'', dp'', _, last, cmean, ccov, _, _, mom, cmom⟩ := H t p r hp κ₀ le_rfl m hm
  have e : p''.meas = p'.meas := dp''.trans hd.symm
  have mr : Measurable r := (show Continuous r from
    continuous_iff_continuousAt.2 fun x => (hp.analytic x (mem_univ _)).continuousAt).measurable
  have cm : Continuous m := continuous_iff_continuousAt.2 fun x => (hm.analytic x (mem_univ _)).continuousAt
  have mpert : Measurable (pertRatio B r m) := by
    unfold pertRatio
    exact mr.add ((continuous_pertA.measurable.comp measurable_firstPart).inner
      (cm.measurable.comp (measurable_lastPart.div_const B)))
  have mρ : Measurable ρ' := mpert.comp measurable_Lm
  have ρ0 : ∀ w, 0 ≤ ρ' w := fun w => (pos _).le
  have mm : ∀ x, ‖m x‖ ≤ κ₀ := fun x => by
    have := hm.bound 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero] at this
  have ρC : ∀ w, ρ' w ≤ Cσ := fun w => by
    have r0 : 0 ≤ r (Lm w) := hc₀.le.trans (hp.lower _)
    have a := hp.upper 0 (Nat.zero_le _) (Lm w)
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg r0] at a
    refine add_le_add (a.trans (le_max_right _ _)) ?_
    refine (real_inner_le_norm _ _).trans (mul_le_mul (norm_pertA_le _) (mm _) (norm_nonneg _) cA_pos.le)
  have pm : p'.meas = (dens B ρ').map Lm :=
    hd.trans (withDensity_split hB mpert fun z => (pos z).le)
  have pfin : IsFiniteMeasure ((dens B ρ').map Lm) := by
    have : IsProbabilityMeasure p'.meas := (p' : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
    rw [← pm]
    infer_instance
  have line : p'.meas.map lastPart = lineGaussian B := by
    rw [← e, last, hp.last_marginal]
  have mass : ∀ᵐ h ∂lineGaussian B, ∫ y, ρ' (y, h) ∂stdGaussian (EuclideanSpace ℝ ι) = 1 := by
    have a := line
    rw [pm, map_lastPart_image mρ] at a
    have m1 : Measurable fun h => ∫⁻ y, ENNReal.ofReal (ρ' (y, h)) ∂stdGaussian (EuclideanSpace ℝ ι) :=
      mρ.ennreal_ofReal.lintegral_prod_left'
    have b := (withDensity_eq_iff_of_sigmaFinite (μ := lineGaussian B) m1.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))).1 (a.trans withDensity_one.symm)
    filter_upwards [b] with h hh
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => ρ0 _)
      (show Measurable fun y => ρ' (y, h) from mρ.comp measurable_prodMk_right).aestronglyMeasurable, hh,
      ENNReal.toReal_one]
  have i1 : ∀ u : EuclideanSpace ℝ ι, MemLp (fun y => ⟪y, u⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) := fun u =>
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).inner_const u
  have mfp : ∀ u : EuclideanSpace ℝ ι, Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ⟪firstPart z, u⟫ :=
    fun u => measurable_firstPart.inner measurable_const
  have mean : ∀ u : EuclideanSpace ℝ ι, ∀ᵐ h ∂lineGaussian B,
      ∫ y, ρ' (y, h) * ⟪y, u⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪m (h / B), u⟫ := by
    intro u
    have mg : Measurable fun h => ⟪m (h / B), u⟫ :=
      (cm.measurable.comp (measurable_id.div_const B)).inner measurable_const
    have ig : Integrable (fun h => ⟪m (h / B), u⟫) (lineGaussian B) :=
      (integrable_const (κ₀ * ‖u‖)).mono' mg.aestronglyMeasurable (.of_forall fun h =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (mm _) (norm_nonneg _)))
    have c := cmean u
    rw [e, pm] at c
    exact ae_fibre_eq_of_condExp mρ ρ0 ρC (mfp u) (((i1 u).integrable one_le_two).comp_fst _) mg ig mass c
  have second : ∀ u w : EuclideanSpace ℝ ι, ∀ᵐ h ∂lineGaussian B,
      ∫ y, ρ' (y, h) * (⟪y, u⟫ * ⟪y, w⟫) ∂stdGaussian (EuclideanSpace ℝ ι) = (1 - θ₀ * t ^ 30) * ⟪u, w⟫ := by
    intro u w
    have c := ccov u w
    rw [e, pm] at c
    exact ae_fibre_eq_of_condExp mρ ρ0 ρC ((mfp u).mul (mfp w)) (((i1 u).integrable_mul (i1 w)).comp_fst _)
      measurable_const (integrable_const _) mass c
  have moment : ∀ᵐ h ∂lineGaussian B,
      ∫ y, ρ' (y, h) * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ C := by
    have c := cmom
    rw [e, pm] at c
    have mf : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => Real.exp (‖firstPart z‖ ^ 2 / 4) :=
      ((measurable_firstPart.norm.pow_const 2).div_const 4).exp
    exact ae_fibre_le_of_condExp mρ ρ0 ρC mf (integrable_exp_quarter.comp_fst _) mass c
  refine ⟨pm, mρ, ρ0, mass, line, ⟨?_, fun s y => ρ0 _, fun s y => ρC _, ae_scale mass, ?_, ?_, ?_⟩⟩
  · exact mρ.comp (measurable_snd.prodMk (measurable_fst.const_mul B))
  · set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)
    have all : ∀ᵐ s ∂gaussianReal 0 1, ∀ i,
        ∫ y, ρ' (y, B * s) * ⟪y, b i⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪m s, b i⟫ := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [ae_scale (mean (b i))] with s hs
      rwa [mul_div_cancel_left₀ _ hB.ne'] at hs
    filter_upwards [all] with s hs u
    have int : ∀ v : EuclideanSpace ℝ ι, Integrable (fun y => ρ' (y, B * s) * ⟪y, v⟫)
        (stdGaussian (EuclideanSpace ℝ ι)) := fun v =>
      ((i1 v).integrable one_le_two).bdd_mul (c := Cσ) (show Measurable fun y => ρ' (y, B * s) from
        mρ.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun y => by
          rw [Real.norm_of_nonneg (ρ0 _)]
          exact ρC _)
    have lin : ∀ v : EuclideanSpace ℝ ι, ∫ y, ρ' (y, B * s) * ⟪y, v⟫ ∂stdGaussian (EuclideanSpace ℝ ι)
        = ∑ i, ⟪b i, v⟫ * ∫ y, ρ' (y, B * s) * ⟪y, b i⟫ ∂stdGaussian (EuclideanSpace ℝ ι) := fun v => by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ => (int (b i)).const_mul _]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [← b.sum_inner_mul_inner y v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [lin, ← b.sum_inner_mul_inner (m s) u]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i, mul_comm]
  · set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)
    have all : ∀ᵐ s ∂gaussianReal 0 1, ∀ i j,
        ∫ y, ρ' (y, B * s) * (⟪y, b i⟫ * ⟪y, b j⟫) ∂stdGaussian (EuclideanSpace ℝ ι)
          = (1 - θ₀ * t ^ 30) * ⟪b i, b j⟫ :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_scale (second (b i) (b j))
    filter_upwards [all] with s hs u w
    have int : ∀ v v' : EuclideanSpace ℝ ι, Integrable (fun y => ρ' (y, B * s) * (⟪y, v⟫ * ⟪y, v'⟫))
        (stdGaussian (EuclideanSpace ℝ ι)) := fun v v' =>
      (((i1 v).integrable_mul (i1 v'))).bdd_mul (c := Cσ) (show Measurable fun y => ρ' (y, B * s) from
        mρ.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall fun y => by
          rw [Real.norm_of_nonneg (ρ0 _)]
          exact ρC _)
    have lin : ∫ y, ρ' (y, B * s) * (⟪y, u⟫ * ⟪y, w⟫) ∂stdGaussian (EuclideanSpace ℝ ι)
        = ∑ i, ∑ j, (⟪b i, u⟫ * ⟪b j, w⟫)
            * ∫ y, ρ' (y, B * s) * (⟪y, b i⟫ * ⟪y, b j⟫) ∂stdGaussian (EuclideanSpace ℝ ι) := by
      simp only [← integral_const_mul]
      rw [eq_comm, Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => (int (b i) (b j)).const_mul _).symm,
        ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (int (b i) (b j)).const_mul _]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [← b.sum_inner_mul_inner y u, ← b.sum_inner_mul_inner y w, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [lin, ← b.sum_inner_mul_inner u w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hs i j, b.inner_eq_zero hj.symm, mul_zero, mul_zero])
      (fun h => (h (Finset.mem_univ i)).elim), hs i i, b.inner_eq_one i, mul_one, real_inner_comm u]
    ring
  · filter_upwards [ae_scale moment] with s hs
    exact hs.trans (le_max_right _ _)

end SGF.StartText

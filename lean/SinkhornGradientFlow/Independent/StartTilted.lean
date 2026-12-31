module

public import SinkhornGradientFlow.Independent.StartTiltedB
public import SinkhornGradientFlow.Independent.StartPlanD

/-! # Proof of Lemma C.10: the rows of the tilt of `π₀` (lines 17084 to 17129) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.CodeArr InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι] {σ : ℝ → EuclideanSpace ℝ ι → ℝ} {m : ℝ → EuclideanSpace ℝ ι} {b Cf Cσ : ℝ}

/-- **l. 17084–17096 and 17110–17129**: the rows of the tilt of `π₀`: the exponential moments and the means -/
theorem tilted_rows {B θ₀ c₀ K₀ : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) : ∃ C a δ₀ κ₀ : ℝ, 0 < a ∧ 0 < δ₀ ∧ 0 < κ₀ ∧
    ∀ (t w δ M : ℝ), 0 < t → t ≤ 1 → δ ≤ δ₀ → ∀ ε (p p' q : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) r m v,
      IsResponse B θ₀ c₀ K₀ t w δ κ₀ M ε p p' q r m v →
      let c := corrF (t * w * B)
      let ρ := (basePlan B c p'.meas).tilted (tiltExp B t c v)
      ∀ᵐ u ∂gaussianReal 0 1,
        ∫⁻ z, ENNReal.ofReal (Real.exp (a * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2))) ∂ρ.condKernel u ≤
          ENNReal.ofReal C ∧
        ‖∫ z, firstPart z ∂ρ.condKernel u - (mehler c m u + (t * (1 - θ₀ * t ^ 30)) • (v u - mehler (c ^ 2) v u))‖ ≤
          C * ((t * δ) ^ 2 + t * δ * M) ∧
        |∫ z, lastPart z / B ∂ρ.condKernel u - c * u| ≤ C * ((t * δ) ^ 2 + t * δ * M) := by
  obtain ⟨Cf, Cσ, κ₁, Cf0, _, κ10, H⟩ := resp_fib ι (θ₀ := θ₀) (K₀ := K₀) hB hc₀
  set Bb : ℝ := 1 + |θ₀| with hBb
  have Bb0 : 0 ≤ Bb := by positivity
  set C : ℝ := 2 * (48 * Cf + (1 + Bb) * (1 + 48 * Cf)) * 4 + 4 * Cf * gEighth with hC
  set δ₀ : ℝ := min (1 / 16) (1 / (200 * Cf + 8)) with hδ₀
  have δ00 : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  set κ₀ : ℝ := min κ₁ 1 with hκ₀
  have κ00 : 0 < κ₀ := lt_min κ10 one_pos
  refine ⟨C, 1 / 8, δ₀, κ₀, by norm_num, δ00, κ00, fun t w δ M ht t1 hδ ε p p' q r m v h => ?_⟩
  have prof : IsProfile m κ₁ := ⟨h.profile.analytic, h.profile.even, h.profile.centered, fun k hk x =>
    (h.profile.bound k hk x).trans (min_le_left _ _)⟩
  obtain ⟨pm, mρ, ρ0, _, line, fib⟩ := H t p p' r h.start m prof h.density
  intro c ρ
  have hc : c ^ 2 < 1 := corrF_sq _
  have pp : IsProbabilityMeasure p'.meas := (p' : ProbabilityMeasure (EuclideanSpace ℝ (ι ⊕ Unit))).2
  set ρ' : EuclideanSpace ℝ ι × ℝ → ℝ := fun w => pertRatio B r m (Lm w) with hρ'
  set σ : ℝ → EuclideanSpace ℝ ι → ℝ := fun s y => ρ' (y, B * s) with hσ
  set b : ℝ := 1 - θ₀ * t ^ 30 with hb
  have bB : |b| ≤ Bb := by
    have t30 : t ^ 30 ≤ 1 := pow_le_one₀ ht.le t1
    have a : |θ₀ * t ^ 30| ≤ |θ₀| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le 30)]
      exact mul_le_of_le_one_right (abs_nonneg _) t30
    rw [hb, hBb]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (h.small 0)
  set a : ℝ := 2 * (t * δ) with ha
  have a0 : 0 ≤ a := by positivity
  have aδ : a ≤ 2 * δ₀ := by
    have b1 : t * δ ≤ δ := mul_le_of_le_one_left δ0 t1
    rw [ha]
    linarith
  have a8 : a ≤ 1 / 8 := by
    have := min_le_left (1 / 16 : ℝ) (1 / (200 * Cf + 8))
    rw [← hδ₀] at this
    linarith
  have a14 : a ≤ 1 / 4 := by linarith
  set M' : ℝ := min M κ₀ with hM'
  have mm : ∀ s, ‖m s‖ ≤ M' := fun s => le_min (h.bound s) (by
    have := h.profile.bound 0 (Nat.zero_le _) s
    rwa [norm_iteratedFDeriv_zero] at this)
  have M'0 : 0 ≤ M' := (norm_nonneg _).trans (mm 0)
  have M'1 : M' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set err : ℝ := a * M' + 48 * a ^ 2 * Cf with herr
  have err0 : 0 ≤ err := by positivity
  have err2 : err ≤ 1 / 2 := by
    have e1 : a * M' ≤ 1 / 8 := (mul_le_of_le_one_right a0 M'1).trans a8
    have e2 : a * Cf ≤ 1 / 100 := by
      have d : δ₀ ≤ 1 / (200 * Cf + 8) := min_le_right _ _
      have q : a ≤ 2 / (200 * Cf + 8) := by
        refine aδ.trans ((mul_le_mul_of_nonneg_left d zero_le_two).trans_eq ?_)
        ring
      refine (mul_le_mul_of_nonneg_right q Cf0.le).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have e3 : 48 * a ^ 2 * Cf ≤ 3 / 8 := by
      have := mul_le_mul a8 e2 (mul_nonneg a0 Cf0.le) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith only [this, show 48 * a ^ 2 * Cf = 48 * (a * (a * Cf)) by ring]
    rw [herr]
    linarith
  have cpl : IsCoupling (basePlan B c p'.meas) (gaussianReal 0 1) p'.meas := isCoupling_basePlan hB hc _ line
  have pb : IsProbabilityMeasure (basePlan B c p'.meas) := by
    refine ⟨?_⟩
    have a := congrArg (fun μ : Measure ℝ => μ univ) cpl.fst_eq
    simpa only [Measure.fst_univ, measure_univ] using a
  obtain ⟨mx, bx⟩ := tiltExp_facts (B := B) (c := c) ht h.meas h.small
  set x := tiltExp B t c v with hx
  have mom := integrable_exp_firstPart mρ ρ0 (le_of_fib hB fib) pm
  have ix : Integrable (fun s => Real.exp (x s)) (basePlan B c p'.meas) := integrable_exp_tilt cpl mom mx bx
  have pρ : IsProbabilityMeasure ρ := isProbabilityMeasure_tilted ix
  set Δ : ℝ → ℝ → EuclideanSpace ℝ ι := fun u s => v u - mehler c v s with hΔ
  have Δb : ∀ u s, ‖Δ u s‖ ≤ 2 * δ := fun u s => norm_sub_mehler_le h.small u s
  have xPhi : ∀ u (z : ℝ × EuclideanSpace ℝ ι), x (u, Phi B z) = t * ⟪Δ u z.1, z.2⟫ := fun u z => by
    rw [hx]
    unfold tiltExp
    dsimp only
    rw [lastPart_Phi, mul_div_cancel_left₀ _ hB.ne', firstPart_Phi]
  have mM : Measurable (mehler c v) := (stronglyMeasurable_mehler c h.meas.stronglyMeasurable).measurable
  have mxu : ∀ u, Measurable fun z : ℝ × EuclideanSpace ℝ ι => x (u, Phi B z) := fun u =>
    mx.comp (measurable_prodMk_left.comp (measurable_Phi B))
  have ex : ∀ u (s : ℝ) (y : EuclideanSpace ℝ ι), Real.exp (x (u, Phi B (s, y)))
      ≤ 48 * Real.exp (‖y‖ ^ 2 / 4) := fun u s y => by
    rw [xPhi]
    have p := exp_x_mul_pow_le ht (Δb u s) a14 (k := 0) (by norm_num) y
    rw [pow_zero, one_mul] at p
    exact (Real.exp_le_exp.2 (le_abs_self _)).trans p
  have iu : ∀ u, Integrable (fun z => Real.exp (x (u, Phi B z))) (tau σ c u) := fun u =>
    (fib.integral_tau c u (mxu u).exp (G := fun _ => 48) (integrable_const _) fun s y => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact ex u s y).1
  have ck := condKernel_tilted hB hc mρ ρ0 p'.meas pm line mx ix iu
  filter_upwards [ck] with u hu
  have prob : IsProbabilityMeasure (tau σ c u) := isProbability_tau hB hc mρ ρ0 pm line u
  set f0 : ℝ := ∫ z, Real.exp (x (u, Phi B z)) ∂tau σ c u with hf0
  have good : ∀ᵐ s ∂kap c u, (∫ y, σ s y ∂stdGaussian (EuclideanSpace ℝ ι) = 1)
      ∧ (∀ e : EuclideanSpace ℝ ι, ∫ y, σ s y * ⟪y, e⟫ ∂stdGaussian (EuclideanSpace ℝ ι) = ⟪m s, e⟫)
      ∧ (∀ e f : EuclideanSpace ℝ ι,
        ∫ y, σ s y * (⟪y, e⟫ * ⟪y, f⟫) ∂stdGaussian (EuclideanSpace ℝ ι) = b * ⟪e, f⟫)
      ∧ ∫ y, σ s y * Real.exp (‖y‖ ^ 2 / 4) ∂stdGaussian (EuclideanSpace ℝ ι) ≤ Cf := by
    refine (kap_absolutelyContinuous hc u).ae_le ?_
    filter_upwards [fib.mass, fib.mean, fib.second, fib.moment] with s h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  -- the three fibre functions
  set g0 : ℝ → ℝ := fun s => ∫ y, σ s y * Real.exp (t * ⟪Δ u s, y⟫) ∂stdGaussian (EuclideanSpace ℝ ι) with hg0
  have g0b : ∀ᵐ s ∂kap c u, |g0 s - 1 - t * ⟪m s, Δ u s⟫| ≤ 48 * a ^ 2 * Cf ∧ |g0 s - 1| ≤ err := by
    filter_upwards [good] with s hs
    have q := fibre_zero fib hs.1 hs.2.1 hs.2.2.2 ht (Δb u s) a14
    refine ⟨q, ?_⟩
    have l : |t * ⟪m s, Δ u s⟫| ≤ a * M' := by
      rw [abs_mul, abs_of_pos ht]
      refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (mm s) (Δb u s) (norm_nonneg _) M'0)) ht.le).trans_eq ?_
      rw [ha]
      ring
    have z := abs_add_le (g0 s - 1 - t * ⟪m s, Δ u s⟫) (t * ⟪m s, Δ u s⟫)
    rw [sub_add_cancel] at z
    rw [herr]
    refine z.trans ?_
    linarith [q, l]
  -- the integrals against `τ_u`
  have tauF : ∀ F : ℝ × EuclideanSpace ℝ ι → ℝ, Measurable F → ∀ G : ℝ → ℝ, Integrable G (kap c u) →
      (∀ s y, |Real.exp (x (u, Phi B (s, y))) * F (s, y)| ≤ G s * Real.exp (‖y‖ ^ 2 / 4)) →
      Integrable (fun z => Real.exp (x (u, Phi B z)) * F z) (tau σ c u) ∧
        ∫ z, Real.exp (x (u, Phi B z)) * F z ∂tau σ c u
          = ∫ s, ∫ y, σ s y * (Real.exp (t * ⟪Δ u s, y⟫) * F (s, y)) ∂stdGaussian (EuclideanSpace ℝ ι) ∂kap c u := by
    intro F mF G iG hF
    obtain ⟨i, e⟩ := fib.integral_tau c u (F := fun z => Real.exp (x (u, Phi B z)) * F z) ((mxu u).exp.mul mF) iG hF
    refine ⟨i, e.trans (integral_congr_ae (.of_forall fun s => integral_congr_ae (.of_forall fun y => ?_)))⟩
    dsimp only
    rw [xPhi]
  have f0e : f0 = ∫ s, g0 s ∂kap c u := by
    have q := (tauF (fun _ => 1) measurable_const (fun _ => 48) (integrable_const _) fun s y => by
      rw [mul_one, abs_of_pos (Real.exp_pos _)]
      exact ex u s y).2
    simp only [mul_one] at q
    exact q
  have mg0 : StronglyMeasurable g0 := by
    have q : Measurable fun z : ℝ × EuclideanSpace ℝ ι => σ z.1 z.2 * Real.exp (t * ⟪Δ u z.1, z.2⟫) := by
      have d : Measurable fun z : ℝ × EuclideanSpace ℝ ι => Δ u z.1 := measurable_const.sub (mM.comp measurable_fst)
      exact fib.meas.mul (((d.inner measurable_snd).const_mul t).exp)
    exact q.stronglyMeasurable.integral_prod_right'
  have ig0 : Integrable g0 (kap c u) := by
    refine (integrable_const (1 + err)).mono' mg0.aestronglyMeasurable ?_
    filter_upwards [g0b] with s hs
    rw [Real.norm_eq_abs]
    have z := abs_add_le (g0 s - 1) 1
    rw [sub_add_cancel, abs_one] at z
    linarith [hs.2]
  have f0l : 1 / 2 ≤ f0 := by
    have q : ∫ _, (1 / 2 : ℝ) ∂kap c u ≤ ∫ s, g0 s ∂kap c u := by
      refine integral_mono_ae (integrable_const _) ig0 ?_
      filter_upwards [g0b] with s hs
      have := (abs_le.1 hs.2).1
      linarith
    rw [integral_const, probReal_univ, one_smul, ← f0e] at q
    exact q
  have f00 : 0 < f0 := lt_of_lt_of_le (by norm_num) f0l
  have f01 : |1 - f0| ≤ err := by
    have q : f0 - 1 = ∫ s, (g0 s - 1) ∂kap c u := by
      rw [integral_sub ig0 (integrable_const 1), integral_const, probReal_univ, one_smul, f0e]
    have r : |f0 - 1| ≤ err := by
      rw [q]
      have n := norm_integral_le_of_norm_le_const (μ := kap c u) (f := fun s => g0 s - 1) (C := err) (by
        filter_upwards [g0b] with s hs
        rw [Real.norm_eq_abs]
        exact hs.2)
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using n
    rwa [abs_sub_comm]
  -- integrals against the conditional law
  have cond : ∀ F : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ, Measurable F →
      ∫ z, F z ∂ρ.condKernel u = f0⁻¹ * ∫ z, Real.exp (x (u, Phi B z)) * F (Phi B z) ∂tau σ c u := by
    intro F mF
    have me : Measurable fun z => ENNReal.ofReal (Real.exp (x (u, Phi B z))) := (mxu u).exp.ennreal_ofReal
    rw [hu, integral_smul_measure, integral_map (measurable_Phi B).aemeasurable mF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul me (.of_forall fun _ => ENNReal.ofReal_lt_top), smul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal f00.le]
    refine congrArg _ (integral_congr_ae (.of_forall fun z => ?_))
    change (ENNReal.ofReal (Real.exp (x (u, Phi B z)))).toReal • F (Phi B z) = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  -- the exponential moment
  have emom : ∫⁻ z, ENNReal.ofReal (Real.exp (1 / 8 * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2)))
      ∂ρ.condKernel u ≤ ENNReal.ofReal C := by
    set F : ℝ × EuclideanSpace ℝ ι → ℝ := fun z => Real.exp (‖z.2‖ ^ 2 / 8) * Real.exp ((z.1 - c * u) ^ 2 / 8)
      with hF
    have mF : Measurable F := ((measurable_snd.norm.pow_const 2).div_const 8).exp.mul
      (((measurable_fst.sub_const (c * u)).pow_const 2).div_const 8).exp
    have ik := integral_exp_kap_le hc u
    have bnd : ∀ s y, |Real.exp (x (u, Phi B (s, y))) * F (s, y)|
        ≤ (96 * Real.exp ((s - c * u) ^ 2 / 8)) * Real.exp (‖y‖ ^ 2 / 4) := by
      intro s y
      rw [abs_of_pos (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (Real.exp_pos _))), xPhi]
      have q : Real.exp (t * ⟪Δ u s, y⟫) * Real.exp (‖y‖ ^ 2 / 8) ≤ 96 * Real.exp (‖y‖ ^ 2 / 4) := by
        have x1 := (le_abs_self _).trans (abs_x_le (Δ := Δ u s) ht (Δb u s) y)
        have two : Real.exp (2 * a ^ 2) ≤ 96 := by
          have s1 : 2 * a ^ 2 ≤ 1 := by
            have := pow_le_pow_left₀ a0 a14 2
            linarith
          have e1 := Real.exp_one_lt_d9
          exact (Real.exp_le_exp.2 s1).trans (by linarith)
        refine le_trans ?_ (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le)
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [← ha] at x1
        nlinarith only [x1, sq_nonneg (‖y‖ - 4 * a)]
      have := mul_le_mul_of_nonneg_right q (Real.exp_pos ((s - c * u) ^ 2 / 8)).le
      refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
      · ring
      · ring
    obtain ⟨iF, eF⟩ := tauF F mF _ (ik.1.const_mul 96) bnd
    have inner : ∀ᵐ s ∂kap c u, ∫ y, σ s y * (Real.exp (t * ⟪Δ u s, y⟫) * F (s, y)) ∂stdGaussian (EuclideanSpace ℝ ι)
        ≤ 2 * Cf * Real.exp ((s - c * u) ^ 2 / 8) := by
      filter_upwards [good] with s hs
      have q := fibre_exp fib hs.2.2.2 ht (Δb u s) a14
      have e : (fun y => σ s y * (Real.exp (t * ⟪Δ u s, y⟫) * F (s, y)))
          = fun y => σ s y * (Real.exp (t * ⟪Δ u s, y⟫) * Real.exp (‖y‖ ^ 2 / 8)) * Real.exp ((s - c * u) ^ 2 / 8) :=
        funext fun y => by ring
      rw [e, integral_mul_const]
      exact mul_le_mul_of_nonneg_right q (Real.exp_pos _).le
    have le : ∫ z, Real.exp (x (u, Phi B z)) * F z ∂tau σ c u ≤ 2 * Cf * gEighth := by
      rw [eF]
      refine (integral_mono_of_nonneg (.of_forall fun s => integral_nonneg fun y =>
        mul_nonneg (fib.nonneg _ _) (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
          (Real.exp_pos _).le))) (ik.1.const_mul (2 * Cf)) inner).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ik.2 (by positivity)
    have me : Measurable fun z => ENNReal.ofReal (Real.exp (x (u, Phi B z))) := (mxu u).exp.ennreal_ofReal
    have mG : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) =>
        ENNReal.ofReal (Real.exp (1 / 8 * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2))) :=
      (((measurable_firstPart.norm.pow_const 2).add (((measurable_lastPart.div_const B).sub_const (c * u)).pow_const
        2)).const_mul _).exp.ennreal_ofReal
    have mG' : Measurable fun z => ENNReal.ofReal (Real.exp (1 / 8 * (‖firstPart (Phi B z)‖ ^ 2
        + (lastPart (Phi B z) / B - c * u) ^ 2))) := mG.comp (measurable_Phi B)
    rw [hu, lintegral_smul_measure, lintegral_map mG (measurable_Phi B),
      lintegral_withDensity_eq_lintegral_mul _ me mG', smul_eq_mul]
    have e : ((fun z : ℝ × EuclideanSpace ℝ ι => ENNReal.ofReal (Real.exp (x (u, Phi B z)))) *
          fun z => ENNReal.ofReal (Real.exp (1 / 8 * (‖firstPart (Phi B z)‖ ^ 2
            + (lastPart (Phi B z) / B - c * u) ^ 2))))
        = fun z => ENNReal.ofReal (Real.exp (x (u, Phi B z)) * F z) := funext fun z => by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, firstPart_Phi, lastPart_Phi,
        mul_div_cancel_left₀ _ hB.ne', hF]
      dsimp only
      rw [← Real.exp_add (‖z.2‖ ^ 2 / 8)]
      congr 3
      ring
    rw [e, ← ofReal_integral_eq_lintegral_ofReal iF (.of_forall fun z =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)),
      ← ENNReal.ofReal_inv_of_pos f00, ← ENNReal.ofReal_mul (inv_nonneg.2 f00.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have i2 : f0⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ f00 two_pos, ← one_div]
      exact f0l
    refine (mul_le_mul i2 le (integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) zero_le_two).trans ?_
    have g := gEighth_nonneg
    have q : 0 ≤ 2 * (48 * Cf + (1 + Bb) * (1 + 48 * Cf)) * 4 := by positivity
    rw [hC]
    linarith
  have size : 2 * (48 * Cf + (1 + Bb) * (1 + 48 * Cf)) * (a ^ 2 + a * M') ≤ C * ((t * δ) ^ 2 + t * δ * M) := by
    have M0 : M' ≤ M := min_le_left _ _
    have td : 0 ≤ t * δ := by positivity
    have l : a ^ 2 + a * M' ≤ 4 * ((t * δ) ^ 2 + t * δ * M) := by
      have := mul_le_mul_of_nonneg_left M0 td
      have p : 0 ≤ t * δ * M := mul_nonneg td (M'0.trans M0)
      rw [ha]
      nlinarith only [this, p]
    have pos : 0 ≤ (t * δ) ^ 2 + t * δ * M := add_nonneg (sq_nonneg _) (mul_nonneg td (M'0.trans M0))
    refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
    rw [← mul_assoc, hC]
    refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) pos
    have g := gEighth_nonneg
    positivity
  refine ⟨emom, ?_, ?_⟩
  · -- the mean of `Y`
    set T : EuclideanSpace ℝ ι := mehler c m u + (t * b) • (v u - mehler (c ^ 2) v u) with hT
    change ‖∫ z, firstPart z ∂ρ.condKernel u - T‖ ≤ C * ((t * δ) ^ 2 + t * δ * M)
    have pc : IsProbabilityMeasure (ρ.condKernel u) := inferInstance
    have iY : Integrable (fun z => firstPart z) (ρ.condKernel u) := by
      have i : Integrable (fun z => Real.exp (1 / 8 * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2)))
          (ρ.condKernel u) := by
        have mG : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) =>
            Real.exp (1 / 8 * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2)) :=
          (((measurable_firstPart.norm.pow_const 2).add (((measurable_lastPart.div_const B).sub_const
            (c * u)).pow_const 2)).const_mul _).exp
        exact (lintegral_ofReal_ne_top_iff_integrable mG.aestronglyMeasurable
          (.of_forall fun _ => (Real.exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top emom)
      refine ((i.const_mul 8).add (integrable_const (1 : ℝ))).mono' measurable_firstPart.aestronglyMeasurable
        (.of_forall fun z => ?_)
      change ‖firstPart z‖ ≤ 8 * Real.exp (1 / 8 * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2)) + 1
      have q := Real.add_one_le_exp (1 / 8 * (‖firstPart z‖ ^ 2 + (lastPart z / B - c * u) ^ 2))
      nlinarith only [q, sq_nonneg (‖firstPart z‖ - 1), sq_nonneg (lastPart z / B - c * u), norm_nonneg (firstPart z)]
    have mb : StronglyMeasurable m := (show Continuous m from
      continuous_iff_continuousAt.2 fun s => (h.profile.analytic s (mem_univ _)).continuousAt).stronglyMeasurable
    have unit : ∀ e : EuclideanSpace ℝ ι, ‖e‖ = 1 → |⟪∫ z, firstPart z ∂ρ.condKernel u - T, e⟫|
        ≤ C * ((t * δ) ^ 2 + t * δ * M) := by
      intro e he
      have me : Measurable fun z : ℝ × EuclideanSpace ℝ ι => ⟪z.2, e⟫ := measurable_snd.inner measurable_const
      set g1 : ℝ → ℝ := fun s => ∫ y, σ s y * (Real.exp (t * ⟪Δ u s, y⟫) * ⟪y, e⟫) ∂stdGaussian (EuclideanSpace ℝ ι)
        with hg1
      have bnd : ∀ s y, |Real.exp (x (u, Phi B (s, y))) * ⟪y, e⟫| ≤ 48 * Real.exp (‖y‖ ^ 2 / 4) := by
        intro s y
        rw [abs_mul, abs_of_pos (Real.exp_pos _), xPhi, mul_comm]
        have c1 : |⟪y, e⟫| ≤ ‖y‖ ^ 1 := by
          rw [pow_one]
          refine (abs_real_inner_le_norm _ _).trans_eq ?_
          rw [he, mul_one]
        exact (mul_le_mul c1 (Real.exp_le_exp.2 (le_abs_self _)) (Real.exp_pos _).le
          (pow_nonneg (norm_nonneg _) _)).trans (exp_x_mul_pow_le ht (Δb u s) a14 (by norm_num) y)
      obtain ⟨_, e1⟩ := tauF (fun z => ⟪z.2, e⟫) me (fun _ => 48) (integrable_const _) bnd
      set L : ℝ → ℝ := fun s => ⟪m s, e⟫ + t * b * ⟪Δ u s, e⟫ with hL
      have im : Integrable m (kap c u) := (integrable_const M').mono' mb.aestronglyMeasurable (.of_forall mm)
      have iΔ : Integrable (fun s => Δ u s) (kap c u) := by
        refine (integrable_const (2 * δ)).mono' ?_ (.of_forall fun s => Δb u s)
        exact (stronglyMeasurable_const.sub
          (stronglyMeasurable_mehler c h.meas.stronglyMeasurable)).aestronglyMeasurable
      have i1 : Integrable (fun s => ⟪m s, e⟫) (kap c u) := im.inner_const e
      have i2 : Integrable (fun s => t * b * ⟪Δ u s, e⟫) (kap c u) := (iΔ.inner_const e).const_mul _
      have iL : Integrable L (kap c u) := i1.add i2
      have intL : ∫ s, L s ∂kap c u = ⟪T, e⟫ := by
        have a1 : ∫ s, ⟪m s, e⟫ ∂kap c u = ⟪mehler c m u, e⟫ := by
          rw [mehler_eq_kap hc, real_inner_comm, ← integral_inner im]
          exact integral_congr_ae (.of_forall fun s => real_inner_comm _ _)
        have a2 : ∫ s, ⟪Δ u s, e⟫ ∂kap c u = ⟪v u - mehler (c ^ 2) v u, e⟫ := by
          have q : ∫ s, Δ u s ∂kap c u = v u - mehler (c ^ 2) v u := by
            have iM : Integrable (mehler c v) (kap c u) := (integrable_const δ).mono'
              (stronglyMeasurable_mehler c h.meas.stronglyMeasurable).aestronglyMeasurable
              (.of_forall fun s => norm_mehler_le c h.small s)
            rw [hΔ]
            dsimp only
            rw [integral_sub (integrable_const _) iM, integral_const, probReal_univ, one_smul,
              integral_mehler_kap hc h.meas.stronglyMeasurable h.small]
          rw [← q, real_inner_comm, ← integral_inner iΔ]
          exact integral_congr_ae (.of_forall fun s => real_inner_comm _ _)
        rw [hL, integral_add i1 i2, integral_const_mul, a1, a2, hT, inner_add_left, real_inner_smul_left]
      have near : ∀ᵐ s ∂kap c u, |g1 s - L s| ≤ 48 * a ^ 2 * Cf := by
        filter_upwards [good] with s hs
        exact fibre_one fib he hs.2.1 hs.2.2.1 hs.2.2.2 ht (Δb u s) a14
      have mg1 : StronglyMeasurable g1 := by
        have q : Measurable fun z : ℝ × EuclideanSpace ℝ ι => σ z.1 z.2 * (Real.exp (t * ⟪Δ u z.1, z.2⟫) * ⟪z.2, e⟫) := by
          have d : Measurable fun z : ℝ × EuclideanSpace ℝ ι => Δ u z.1 :=
            measurable_const.sub (mM.comp measurable_fst)
          exact fib.meas.mul ((((d.inner measurable_snd).const_mul t).exp).mul me)
        exact q.stronglyMeasurable.integral_prod_right'
      have ig1 : Integrable g1 (kap c u) := by
        have d : Integrable (fun s => g1 s - L s) (kap c u) :=
          (integrable_const (48 * a ^ 2 * Cf)).mono' (mg1.aestronglyMeasurable.sub iL.aestronglyMeasurable)
            (by
              filter_upwards [near] with s hs
              rwa [Real.norm_eq_abs])
        exact (d.add iL).congr (.of_forall fun s => sub_add_cancel _ _)
      have close : |(∫ s, g1 s ∂kap c u) - ⟪T, e⟫| ≤ 48 * a ^ 2 * Cf := by
        rw [← intL, ← integral_sub ig1 iL]
        have n := norm_integral_le_of_norm_le_const (μ := kap c u) (f := fun s => g1 s - L s)
          (C := 48 * a ^ 2 * Cf) (by
          filter_upwards [near] with s hs
          rwa [Real.norm_eq_abs])
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using n
      have val : ⟪∫ z, firstPart z ∂ρ.condKernel u, e⟫ = f0⁻¹ * ∫ s, g1 s ∂kap c u := by
        rw [real_inner_comm, ← integral_inner iY]
        have mf : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => ⟪e, firstPart z⟫ :=
          measurable_const.inner measurable_firstPart
        rw [cond _ mf]
        refine congrArg _ (Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) e1)
        dsimp only
        rw [firstPart_Phi, real_inner_comm]
      have Tb : |⟪T, e⟫| ≤ M' + Bb * a := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [he, mul_one, hT]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have n := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
            (f := fun z => m (c * u + √(1 - c ^ 2) * z)) (C := M') (.of_forall fun z => mm _)
          unfold mehler
          simpa only [probReal_univ, mul_one] using n
        · have d : ‖v u - mehler (c ^ 2) v u‖ ≤ 2 * δ := by
            refine (norm_sub_le _ _).trans ?_
            have a1 := h.small u
            have a2 := norm_mehler_le (c ^ 2) h.small u
            linarith
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
          refine (mul_le_mul (mul_le_mul_of_nonneg_left bB ht.le) d (norm_nonneg _)
            (mul_nonneg ht.le Bb0)).trans_eq ?_
          rw [ha]
          ring
      have fi : f0⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ f00 two_pos, ← one_div]
        exact f0l
      have alg : f0⁻¹ * (∫ s, g1 s ∂kap c u) - ⟪T, e⟫
          = f0⁻¹ * (((∫ s, g1 s ∂kap c u) - ⟪T, e⟫) + ⟪T, e⟫ * (1 - f0)) := by
        field_simp
        ring
      rw [inner_sub_left, val, alg, abs_mul, abs_of_pos (inv_pos.2 f00)]
      have inside : |((∫ s, g1 s ∂kap c u) - ⟪T, e⟫) + ⟪T, e⟫ * (1 - f0)|
          ≤ 48 * a ^ 2 * Cf + (M' + Bb * a) * err := by
        refine (abs_add_le _ _).trans (add_le_add close ?_)
        rw [abs_mul]
        exact mul_le_mul Tb f01 (abs_nonneg _) (add_nonneg M'0 (mul_nonneg Bb0 a0))
      refine (mul_le_mul fi inside (abs_nonneg _) zero_le_two).trans (le_trans ?_ size)
      have expand : (M' + Bb * a) * err ≤ (1 + Bb) * (1 + 48 * Cf) * (a ^ 2 + a * M') := by
        have p1 : (M' + Bb * a) * (a * M') ≤ (1 + Bb) * (a * M') := by
          refine mul_le_mul_of_nonneg_right (add_le_add M'1 (mul_le_of_le_one_right Bb0 (by linarith)))
            (mul_nonneg a0 M'0)
        have p2 : (M' + Bb * a) * (48 * a ^ 2 * Cf) ≤ (1 + Bb) * (48 * a ^ 2 * Cf) := by
          refine mul_le_mul_of_nonneg_right (add_le_add M'1 (mul_le_of_le_one_right Bb0 (by linarith)))
            (by positivity)
        rw [herr, mul_add]
        refine (add_le_add p1 p2).trans ?_
        have z1 : 0 ≤ (1 + Bb) * (48 * Cf) * (a * M') := by
          have := mul_nonneg a0 M'0
          positivity
        have z2 : 0 ≤ (1 + Bb) * a ^ 2 := by positivity
        linarith only [z1, z2]
      have z3 : 0 ≤ 48 * Cf * (a * M') := by
        have := mul_nonneg a0 M'0
        positivity
      linarith only [expand, z3]
    by_cases h0 : ∫ z, firstPart z ∂ρ.condKernel u - T = 0
    · rw [h0, norm_zero]
      refine le_trans ?_ size
      have := mul_nonneg a0 M'0
      positivity
    have n0 := norm_ne_zero_iff.2 h0
    have q := unit (‖∫ z, firstPart z ∂ρ.condKernel u - T‖⁻¹ • (∫ z, firstPart z ∂ρ.condKernel u - T))
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0])
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ n0,
      abs_of_nonneg (norm_nonneg _)] at q
  · -- the mean of `V`
    have mf : Measurable fun z : EuclideanSpace ℝ (ι ⊕ Unit) => lastPart z / B := measurable_lastPart.div_const B
    have bnd : ∀ s y, |Real.exp (x (u, Phi B (s, y))) * s| ≤ (48 * |s|) * Real.exp (‖y‖ ^ 2 / 4) := by
      intro s y
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_right (ex u s y) (abs_nonneg _)).trans_eq ?_
      ring
    obtain ⟨_, e1⟩ := tauF (fun z => z.1) measurable_fst (fun s => 48 * |s|)
      ((integrable_id_kap c u).norm.const_mul 48) bnd
    have val : ∫ z, lastPart z / B ∂ρ.condKernel u = f0⁻¹ * ∫ s, g0 s * s ∂kap c u := by
      rw [cond _ mf]
      refine congrArg _ (Eq.trans (integral_congr_ae (.of_forall fun z => ?_))
        (e1.trans (integral_congr_ae (.of_forall fun s => ?_))))
      · dsimp only
        rw [lastPart_Phi, mul_div_cancel_left₀ _ hB.ne']
      · dsimp only
        rw [hg0]
        dsimp only
        rw [← integral_mul_const]
        exact integral_congr_ae (.of_forall fun y => (mul_assoc _ _ _).symm)
    have igs : Integrable (fun s => g0 s * s) (kap c u) :=
      (integrable_id_kap c u).bdd_mul (c := 1 + err) mg0.aestronglyMeasurable (by
        filter_upwards [g0b] with s hs
        rw [Real.norm_eq_abs]
        have z := abs_add_le (g0 s - 1) 1
        rw [sub_add_cancel, abs_one] at z
        linarith [hs.2])
    have diff : (∫ s, g0 s * s ∂kap c u) - c * u * f0 = ∫ s, (g0 s - 1) * (s - c * u) ∂kap c u := by
      have j1 : Integrable (fun s => g0 s * (c * u)) (kap c u) := ig0.mul_const _
      have j2 : Integrable (fun s => s - c * u) (kap c u) := (integrable_id_kap c u).sub (integrable_const _)
      have j3 : Integrable (fun s => g0 s * s - g0 s * (c * u)) (kap c u) := igs.sub j1
      have e : (fun s => (g0 s - 1) * (s - c * u)) = fun s => (g0 s * s - g0 s * (c * u)) - (s - c * u) :=
        funext fun s => by ring
      rw [e, integral_sub j3 j2, integral_sub igs j1, integral_mul_const, integral_sub_kap, sub_zero, f0e, mul_comm
        (c * u)]
    have nb : |∫ s, (g0 s - 1) * (s - c * u) ∂kap c u| ≤ err := by
      have ab := integrable_abs_sub_kap hc u
      have n := norm_integral_le_of_norm_le (μ := kap c u) (f := fun s => (g0 s - 1) * (s - c * u))
        (g := fun s => err * |s - c * u|) (ab.1.const_mul err) (by
          filter_upwards [g0b] with s hs
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _))
      rw [Real.norm_eq_abs, integral_const_mul] at n
      exact n.trans (mul_le_of_le_one_right err0 ab.2)
    have fi : f0⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ f00 two_pos, ← one_div]
      exact f0l
    have alg : f0⁻¹ * (∫ s, g0 s * s ∂kap c u) - c * u = f0⁻¹ * ((∫ s, g0 s * s ∂kap c u) - c * u * f0) := by
      field_simp
    rw [val, alg, diff, abs_mul, abs_of_pos (inv_pos.2 f00)]
    refine (mul_le_mul fi nb (abs_nonneg _) zero_le_two).trans (le_trans ?_ size)
    rw [herr]
    have z1 : 0 ≤ Bb * (1 + 48 * Cf) * (a * M' + a ^ 2) := by
      have := mul_nonneg a0 M'0
      positivity
    have z2 : 0 ≤ 48 * Cf * (a * M') := by
      have := mul_nonneg a0 M'0
      positivity
    have z3 : 0 ≤ a ^ 2 := sq_nonneg _
    have z4 : 0 ≤ a * M' := mul_nonneg a0 M'0
    linarith only [z1, z2, z3, z4, mul_nonneg Bb0 (add_nonneg z3 z4),
      mul_nonneg (mul_nonneg Bb0 Cf0.le) (add_nonneg z3 z4), mul_nonneg Cf0.le z3]

end SGF.StartText

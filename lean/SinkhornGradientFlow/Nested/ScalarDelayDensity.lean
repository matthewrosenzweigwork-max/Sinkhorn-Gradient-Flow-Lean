module
public import SinkhornGradientFlow.Nested.DelayDensityBounds
public import SinkhornGradientFlow.Flow.FactorTravel
public import SinkhornGradientFlow.Flow.DelayFactors

/-! # N110 (scalar-delay), l. 4815, and N112 (onedtravel), l. 4855, for the density `p^(ν)` of the text -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {ε : Coeff}

/-- the energy of a perturbation of the standard law on the line in terms of its conditional averages -/
theorem exists_sinkhornDiv_line_le {γ : PTwo ℝ} (hγ : γ.meas = gaussianReal 0 1) {r : ℝ} (hr : IsCorrelation ε 1 r) :
    ∃ C > 0, ∀ (g : ℝ → ℝ) (δ : ℝ) (q : PTwo ℝ), Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 2) → 0 < δ →
      (∀ x, |lineAverage r g x - 1| ≤ δ) →
      q.meas = γ.meas.withDensity (fun x => ENNReal.ofReal (g x)) → sinkhornDiv ε q γ ≤ C * δ := by
  have hε := ε.2
  set T : ℝ ≃ᵃⁱ[ℝ] E 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.toAffineIsometryEquiv with hT
  have hT0 (x : ℝ) : T x 0 = x := OrthonormalBasis.singleton_repr _ _
  set γ' := PTwo.mapIso T γ with hγdef
  have hγ1 : γ'.meas = multivariateGaussian 0 1 := by rw [hγdef, PTwo.mapIso_meas, hγ, gaussianReal_map_line T hT0]
  set ρ : Fin 1 → ℝ := fun _ => r
  have hρ (i : Fin 1) : IsCorrelation ε ((fun _ => 1 : Fin 1 → ℝ) i) (ρ i) := hr
  have hγ' : γ'.meas = multivariateGaussian 0 (Matrix.diagonal fun _ => 1) := by rw [hγ1, Matrix.diagonal_one]
  have hf := isDualPair_gaussPot hγ' hρ
  have hrk : ε.1 * r = 1 - r ^ 2 := by have := hr.eq; linarith
  have hr0 := hr.pos
  have hm (x : E 1) : Measurable fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y)) :=
    ((measurable_planLog hf.measurable_left).comp measurable_prodMk_left).exp
  have hker (x : E 1) : gaussRow ε ρ x = γ'.meas.withDensity fun y =>
      ENNReal.ofReal (Real.exp (planLog ε (gaussPot ε ρ) (x, y))) := by rw [hγ']; exact gausskernel hρ x
  have hrow (x : E 1) : Integrable (fun y => Real.exp (planLog ε (gaussPot ε ρ) (x, y))) γ'.meas ∧
      ∫ y, Real.exp (planLog ε (gaussPot ε ρ) (x, y)) ∂γ'.meas = 1 := by
    have h1 : Integrable (fun _ : E 1 => (1 : ℝ)) (gaussRow ε ρ x) := integrable_const _
    have h2 : ∫ _, (1 : ℝ) ∂(gaussRow ε ρ x) = 1 := by simp
    rw [hker, integrable_withDensity_ofReal_iff (hm x) fun y => (Real.exp_pos _).le] at h1
    rw [hker, integral_withDensity_ofReal (hm x) fun y => (Real.exp_pos _).le] at h2
    simpa using And.intro h1 h2
  set K := ∫ z, |planLog ε (gaussPot ε ρ) z| ∂(γ'.meas.prod γ'.meas)
  have hK : 0 ≤ K := integral_nonneg fun z => abs_nonneg _
  refine ⟨ε.1 * (5 / 2 + 4 * K), by positivity, fun g δ q hg hg0 hg2 hδ hP hq => ?_⟩
  have hc0 : Measurable fun y : E 1 => y 0 := by fun_prop
  have hu : Measurable fun x : E 1 => g (x 0) := hg.comp hc0
  have hq' : (PTwo.mapIso T q).meas = γ'.meas.withDensity fun x => ENNReal.ofReal (g (x 0)) := by
    rw [PTwo.mapIso_meas, hq, hγdef, PTwo.mapIso_meas, ← map_withDensity_iso T _ hu.ennreal_ofReal]
    simp only [hT0]
  have hcoord (x : E 1) : (gaussRow ε ρ x).map (fun y : E 1 => y 0) = gaussianReal (r * x 0) (1 - r ^ 2).toNNReal := by
    rw [gaussRow, (measurePreserving_eval_multivariateGaussian (Matrix.PosSemidef.diagonal fun _ => by positivity)).map_eq]
    simp [scalePoint, ρ, hrk]
  have hP' (x : E 1) : |∫ y, Real.exp (planLog ε (gaussPot ε ρ) (x, y)) * g (y 0) ∂γ'.meas - 1| ≤ δ := by
    rw [← integral_withDensity_ofReal (hm x) fun y => (Real.exp_pos _).le, ← hker,
      ← integral_map (φ := fun y : E 1 => y 0) hc0.aemeasurable hg.aestronglyMeasurable, hcoord]
    exact hP (x 0)
  rw [← sinkhornDiv_mapIso T]
  exact (sinkhornDiv_perturb_le hf hrow hu (fun x => hg0 _) (fun x => hg2 _) hq' hδ hP').trans_eq (by ring)

/-- **(scalar-delay), l. 4815, for the density `p^(ν) = F_{b_ν} γ` of l. 4757-4791**, with its normalisation, curvature and
the displacement (onedtravel), l. 4855 -/
theorem scalar_delay_density (ε : Coeff) {m L ρ : ℝ} (hm : m < 1) (hL : 1 < L) (hρ : IsCorrelation ε 1 ρ) :
    ∃ a₁ > 0, a₁ ≤ 1 / 20 ∧ ∃ C > 0, ∃ ν₀ ≥ 1, ∀ a₀ ν : ℝ, 0 < a₀ → a₀ ≤ a₁ → ν₀ ≤ ν →
      ∃ b : ℝ, |b| ≤ C * (a₀ / ν ^ 2) * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) ∧ delayVariance ρ (a₀ / ν ^ 2) ν b = 0 ∧
        (AnalyticOnNhd ℝ (delayPotential ρ (a₀ / ν ^ 2) b ν) univ ∧
          (∀ x, delayPotential ρ (a₀ / ν ^ 2) b ν (-x) = delayPotential ρ (a₀ / ν ^ 2) b ν x) ∧
          (∀ x, |iteratedDeriv 2 (delayPotential ρ (a₀ / ν ^ 2) b ν) x - 1| ≤ C * a₀ ∧
            m ≤ iteratedDeriv 2 (delayPotential ρ (a₀ / ν ^ 2) b ν) x ∧
            iteratedDeriv 2 (delayPotential ρ (a₀ / ν ^ 2) b ν) x ≤ L) ∧
          ∫ x, Real.exp (-delayPotential ρ (a₀ / ν ^ 2) b ν x) = 1 ∧
          ∫ x, x ^ 2 * Real.exp (-delayPotential ρ (a₀ / ν ^ 2) b ν x) = 1) ∧
        ∃ p : PTwo ℝ, HasPotential p (delayPotential ρ (a₀ / ν ^ 2) b ν) ∧
          p.meas = (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (delayProduct ρ (a₀ / ν ^ 2) b ν x)) ∧
          ∀ γ : PTwo ℝ, γ.meas = gaussianReal 0 1 →
            |(∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas) -
              a₀ / ν ^ 2 * (1 + Real.exp (-2 * ν ^ 2)) / 2| ≤ C * (a₀ / ν ^ 2) * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) ∧
            a₀ / (3 * ν ^ 2) ≤ ∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas ∧
            sinkhornDiv ε p γ ≤ C * a₀ * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) ∧
            ∀ q₀ s, (q₀, s) = (p, γ) ∨ (q₀, s) = (γ, p) → ∀ q, IsFlow (fun _ => ε) s q → q 0 = q₀ → ∀ t, 0 ≤ t →
              dist (q t) (q 0) ^ 2 ≤ C * a₀ * t * (ν ^ 2)⁻¹ * Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) := by
  have h0 := hρ.pos
  have h1 := hρ.lt_one
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have hκ : 0 < (1 - ρ ^ 2) / 2 := by nlinarith
  obtain ⟨γ₀, hγ₀⟩ := exists_standard_line
  obtain ⟨CE, hCE, hS⟩ := exists_sinkhornDiv_line_le hγ₀ hρ
  obtain ⟨Cz, hCz, hz⟩ := exists_delayVariance_eq_zero h0 h1
  set a₁ := min (1 / 20) (min ((1 - m) / 6) ((L - 1) / 6)) with ha₁
  have ha1 : a₁ ≤ 1 / 20 := min_le_left _ _
  have ha2 : a₁ ≤ (1 - m) / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a₁ ≤ (L - 1) / 6 := (min_le_right _ _).trans (min_le_right _ _)
  have ha10 : 0 < a₁ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hev : ∀ᶠ n : ℝ in atTop, 36 * (1 + Cz) * Real.exp (-((1 - ρ ^ 2) / 2 * n ^ 2)) < 1 := by
    have t1 : Tendsto (fun n : ℝ => (1 - ρ ^ 2) / 2 * n ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop hκ
    have t2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp t1).const_mul (36 * (1 + Cz))
    rw [mul_zero] at t2
    exact t2.eventually (gt_mem_nhds one_pos)
  obtain ⟨ν₁, hν₁⟩ := eventually_atTop.1 hev
  set C := 6 * (1 + Cz) * (1 + CE) + 6 with hC
  have hC1 : Cz ≤ C := by nlinarith [mul_pos hCz hCE]
  have hC2 : 6 * (1 + Cz) ≤ C := by nlinarith [mul_pos hCz hCE]
  have hC3 : CE * (6 * (1 + Cz)) ≤ C := by nlinarith [mul_pos hCz hCE]
  have hC4 : 6 ≤ C := by nlinarith [mul_pos hCz hCE]
  refine ⟨a₁, ha10, ha1, C, by linarith, max ν₁ 1, le_max_right _ _, fun a₀ ν ha0 ha0' hν => ?_⟩
  have hν1 : 1 ≤ ν := (le_max_right _ _).trans hν
  have hν0 : 0 < ν := by linarith
  have hν2 : 1 ≤ ν ^ 2 := one_le_pow₀ hν1
  have hsm := (hν₁ ν ((le_max_left _ _).trans hν)).le
  set a := a₀ / ν ^ 2 with ha
  set e := Real.exp (-((1 - ρ ^ 2) / 2 * ν ^ 2)) with he
  have he0 : 0 < e := Real.exp_pos _
  have haa : 0 < a := by positivity
  have han : a * ν ^ 2 = a₀ := by rw [ha]; field_simp
  have haA : a ≤ a₀ := div_le_self ha0.le hν2
  have ha20 : a ≤ 1 / 20 := haA.trans (ha0'.trans ha1)
  have hCe : Cz * e ≤ 1 := by nlinarith
  obtain ⟨-, b, hb, hb0⟩ := hz a ν haa ha20 hCe
  have hba : |b| ≤ a := hb.trans (by nlinarith)
  have hbA : |b| ≤ a₀ := hba.trans haA
  have hb20 : |b| ≤ 1 / 20 := hba.trans ha20
  obtain ⟨u2, w2, S1, cF, hB⟩ := delayProduct_bounds hρ2 haa ha20 hb20 ν
  set S := ∫ y, delayFactor a b ν y * lineAverage ρ (delayFactor a b ν) y ∂gaussianReal 0 1 with hSdef
  have hS0 : 0 < S := by linarith
  set F := delayProduct ρ a b ν with hF
  have hη : a * e + |b| ≤ (1 + Cz) * a * e := by linarith
  have hFx : ∀ x, F x = delayFactor a b ν x * lineAverage ρ (delayFactor a b ν) x / S := fun x => rfl
  have cu : Continuous (delayFactor a b ν) := by rw [delayFactor_eq_trig]; exact continuous_trig
  have cw : Continuous (lineAverage ρ (delayFactor a b ν)) := by rw [lineAverage_eq_trig hρ2]; exact continuous_trig
  have iuw : Integrable (fun x => delayFactor a b ν x * lineAverage ρ (delayFactor a b ν) x) (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero hS0.ne'
  have F0 : ∀ x, 0 < F x := fun x => by linarith [(hB x).1]
  have FI : ∫ x, F x ∂gaussianReal 0 1 = 1 := by
    simp only [hFx]; rw [integral_div, ← hSdef, div_self hS0.ne']
  have iF : Integrable F (gaussianReal 0 1) := Integrable.of_integral_ne_zero (by rw [FI]; exact one_ne_zero)
  have trans : ∀ g : ℝ → ℝ, ∫ x, g x * Real.exp (-delayPotential ρ a b ν x) = ∫ x, g x * F x ∂gaussianReal 0 1 := fun g => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [exp_neg_delayPotential (F0 x), smul_eq_mul]; ring
  have N1 : ∫ x, Real.exp (-delayPotential ρ a b ν x) = 1 := by
    have := trans fun _ => 1
    simp only [one_mul] at this
    rw [this, FI]
  have N2 : ∫ x, x ^ 2 * Real.exp (-delayPotential ρ a b ν x) = 1 := by
    rw [trans fun x => x ^ 2]
    have i1 : Integrable (fun x : ℝ => x ^ 2 * F x) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.mul_const 2).mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (F0 x)]
        exact mul_le_mul_of_nonneg_left (hB x).2.1 (sq_nonneg x))
    have e1 : ∫ x, (x ^ 2 - 1) * F x ∂gaussianReal 0 1 = 0 := by
      have : ∀ x, (x ^ 2 - 1) * F x = (x ^ 2 - 1) * (delayFactor a b ν x * lineAverage ρ (delayFactor a b ν) x) / S := fun x => by
        rw [hFx]; ring
      simp only [this]
      rw [integral_div]
      change delayVariance ρ a ν b / S = 0
      rw [hb0, zero_div]
    have e2 : ∫ x, (x ^ 2 - 1) * F x ∂gaussianReal 0 1 = ∫ x, x ^ 2 * F x ∂gaussianReal 0 1 - ∫ x, F x ∂gaussianReal 0 1 := by
      rw [← integral_sub i1 iF]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
    linarith
  have hcurv := fun x => abs_delayPotential_curvature h0 h1 haa hb20 hν1 (ha0'.trans ha1) han.le hbA x
  obtain ⟨p, hp⟩ := exists_law_of_pot N1 N2
  have hpm : p.meas = (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (F x) := by
    have hp' : p.meas = volume.tilted fun x => -delayPotential ρ a b ν x := hp
    rw [hp', Measure.tilted, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul _ (measurable_gaussianPDF 0 1) cF.measurable.ennreal_ofReal]
    congr 1; funext x
    rw [N1, div_one, exp_neg_delayPotential (F0 x), ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    rfl
  refine ⟨b, hb.trans (by gcongr), hb0, ⟨(analyticOnNhd_delayPotential hρ2 haa ha20 hb20 ν).2, fun x => ?_, fun x => ⟨?_, ?_, ?_⟩, N1, N2⟩,
    p, hp, hpm, fun γ hγ => ?_⟩
  · unfold delayPotential; rw [delayProduct_neg hρ2, neg_sq]
  · exact (hcurv x).trans (by gcongr)
  · linarith [(abs_le.1 (hcurv x)).1]
  · linarith [(abs_le.1 (hcurv x)).2]
  obtain rfl : γ = γ₀ := PTwo.ext_meas (hγ.trans hγ₀.symm)
  have hη6 : 6 * (a * e + |b|) ≤ 6 * (1 + Cz) * a * e := by linarith
  -- the energy
  have hSE : sinkhornDiv ε p γ ≤ C * a₀ * (ν ^ 2)⁻¹ * e := by
    have := hS F (6 * (1 + Cz) * a * e) p cF.measurable (fun x => (F0 x).le) (fun x => (hB x).2.1) (by positivity)
      (fun x => (hB x).2.2.2.trans hη6) (by rw [hγ]; exact hpm)
    refine this.trans ?_
    calc _ = CE * (6 * (1 + Cz)) * (a * e) := by ring
      _ ≤ C * (a * e) := by gcongr
      _ = _ := by rw [ha]; ring
  -- the test integral
  have hc := integrable_cos_mul (gaussianReal 0 1) ν
  have T1 : ∫ x, Real.cos (ν * x) ∂p.meas - ∫ x, Real.cos (ν * x) ∂γ.meas =
      a * (1 + Real.exp (-2 * ν ^ 2)) / 2 + (b * ∫ x, Real.cos (ν * x) * Real.cos x ∂gaussianReal 0 1 +
        ∫ x, Real.cos (ν * x) * (F x - delayFactor a b ν x) ∂gaussianReal 0 1) := by
    have h2 : ∫ x, Real.cos (ν * x) ∂p.meas = ∫ x, Real.cos (ν * x) * F x ∂gaussianReal 0 1 := by
      rw [hpm, integral_withDensity_ofReal cF.measurable fun x => (F0 x).le]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have k1 : Integrable (fun x => Real.cos (ν * x) * Real.cos (ν * x)) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    have k2 : Integrable (fun x => Real.cos (ν * x) * Real.cos x) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    have k3 : Integrable (fun x => Real.cos (ν * x) * (F x - delayFactor a b ν x)) (gaussianReal 0 1) :=
      (integrable_const (5 * (a * e + |b|))).mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hB x).2.2.1)
    have k4 : ∫ x, Real.cos (ν * x) * Real.cos (ν * x) ∂gaussianReal 0 1 = (1 + Real.exp (-2 * ν ^ 2)) / 2 := by
      have e (y : ℝ) : Real.cos (ν * y) * Real.cos (ν * y) = 1 / 2 + 1 / 2 * Real.cos ((2 * ν) * y) := by
        have := Real.cos_sq (ν * y)
        rw [mul_assoc]; linarith
      simp only [e]
      rw [integral_add (integrable_const _) ((integrable_cos_mul _ _).const_mul _), integral_const_mul, integral_cos_standardReal,
        show -((2 * ν) ^ 2 / 2) = -2 * ν ^ 2 by ring]
      simp; ring
    have k5 : ∀ x, Real.cos (ν * x) * F x = Real.cos (ν * x) + a * (Real.cos (ν * x) * Real.cos (ν * x)) +
        b * (Real.cos (ν * x) * Real.cos x) + Real.cos (ν * x) * (F x - delayFactor a b ν x) := fun x => by
      unfold delayFactor; ring
    have g1 : Integrable (fun x => Real.cos (ν * x) + a * (Real.cos (ν * x) * Real.cos (ν * x))) (gaussianReal 0 1) := hc.add (k1.const_mul a)
    have g2 : Integrable (fun x => Real.cos (ν * x) + a * (Real.cos (ν * x) * Real.cos (ν * x)) + b * (Real.cos (ν * x) * Real.cos x))
        (gaussianReal 0 1) := g1.add (k2.const_mul b)
    rw [h2, hγ]
    simp only [k5]
    rw [integral_add g2 k3, integral_add g1 (k2.const_mul b), integral_add hc (k1.const_mul a), integral_const_mul, integral_const_mul, k4]
    ring
  have T2 : |b * ∫ x, Real.cos (ν * x) * Real.cos x ∂gaussianReal 0 1 +
        ∫ x, Real.cos (ν * x) * (F x - delayFactor a b ν x) ∂gaussianReal 0 1| ≤ 6 * (1 + Cz) * a * e := by
    have r1 : |∫ x, Real.cos (ν * x) * Real.cos x ∂gaussianReal 0 1| ≤ 1 :=
      abs_integral_le_of_forall fun x => by
        rw [abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
    have r2 : |∫ x, Real.cos (ν * x) * (F x - delayFactor a b ν x) ∂gaussianReal 0 1| ≤ 5 * (a * e + |b|) :=
      abs_integral_le_of_forall fun x => by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hB x).2.2.1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have r3 := mul_le_of_le_one_right (abs_nonneg b) r1
    have r4 : 0 ≤ a * e := by positivity
    linarith
  refine ⟨?_, ?_, hSE, fun q₀ s hqs q hq hq0 t ht => ?_⟩
  · rw [T1, add_sub_cancel_left]
    exact T2.trans (by gcongr)
  · rw [T1]
    have r5 := (abs_le.1 T2).1
    have r6 : 6 * (1 + Cz) * a * e ≤ a / 6 := by
      calc _ = a / 6 * (36 * (1 + Cz) * e) := by ring
        _ ≤ a / 6 * 1 := by gcongr
        _ = _ := mul_one _
    have r7 : a₀ / (3 * ν ^ 2) = a / 3 := by rw [ha]; field_simp
    have r8 : a / 2 ≤ a * (1 + Real.exp (-2 * ν ^ 2)) / 2 := by nlinarith [Real.exp_pos (-2 * ν ^ 2)]
    rw [r7]; linarith
  · refine (IsFlow.dist_sq_le_of_pair hqs hq hq0 ht).trans ?_
    calc _ ≤ t * (C * a₀ * (ν ^ 2)⁻¹ * e) := by gcongr
      _ = _ := by ring

end SGF

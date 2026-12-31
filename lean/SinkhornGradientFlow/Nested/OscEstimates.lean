module
public import SinkhornGradientFlow.Nested.OscDensity
public import SinkhornGradientFlow.Flow.LowerRate
public import SinkhornGradientFlow.Inverse.FourierInverse

/-! # N108 (osc-est), l. 4686, and N109 (osc-test), l. 4706, for the density of the text -/
/-! Also `Pu` and `⟨u,Pu⟩`, l. 4679–4682, the claims of l. 4690–4709, the lower bound up to time `T`, l. 4711–4725, and the initial
distance, l. 4728–4734. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF InformationTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF
variable {d : ℕ} {ε : Coeff} {β ρ : Fin d → ℝ} {γ : PTwo (E d)} [NeZero d] {r : ℝ}

/-- `u(x) = 1 + a cos(ν x_1)` -/
def cosPerturbation (d : ℕ) [NeZero d] (a ν : ℝ) (x : E d) : ℝ := 1 + a * Real.cos (ν * x 0)

theorem measurable_cosPerturbation (a ν : ℝ) : Measurable (cosPerturbation d a ν) := by unfold cosPerturbation; fun_prop
theorem cosPerturbation_sub {a : ℝ} (ha : 0 < a) (ν : ℝ) (x : E d) : |cosPerturbation d a ν x - 1| ≤ a := by
  rw [cosPerturbation, add_sub_cancel_left, abs_mul, abs_of_pos ha]
  exact mul_le_of_le_one_right ha.le (Real.abs_cos_le_one _)
theorem cosPerturbation_mem {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) (ν : ℝ) (x : E d) :
    9 / 10 ≤ cosPerturbation d a ν x ∧ cosPerturbation d a ν x ≤ 11 / 10 := by
  have := abs_le.1 (cosPerturbation_sub ha ν x); constructor <;> linarith

/-- l. 4677 -/
theorem gaussAverage_cos (hr : IsCorrelation ε 1 r) (a ν : ℝ) (x : E d) :
    gaussAverage ε (fun _ => r) (cosPerturbation d a ν) x =
      1 + a * Real.exp (-(1 - r ^ 2) * ν ^ 2 / 2) * Real.cos (r * ν * x 0) := by
  have hε := ε.2
  have hr0 := hr.pos
  have h2 := hr.eq
  unfold gaussAverage cosPerturbation
  rw [integral_add (integrable_const _) ((integrable_cos _ _ _).const_mul a), integral_const_mul, gaussRow,
    integral_cos_coord_gaussian _ (Matrix.PosSemidef.diagonal fun _ => by positivity)]
  simp only [integral_const, probReal_univ, one_smul, Matrix.diagonal_apply_eq, scalePoint]
  rw [show -(ν ^ 2 * (ε.1 * r) / 2) = -(1 - r ^ 2) * ν ^ 2 / 2 by rw [← h2]; ring, show ν * (r * x 0) = r * ν * x 0 by ring]
  ring

variable (hγ : γ.meas = multivariateGaussian 0 1) (hr : IsCorrelation ε 1 r)
include hγ hr

/-- l. 4678–4680 -/
theorem cos_pairing {a ν : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) :
    |∫ x, cosPerturbation d a ν x * gaussAverage ε (fun _ => r) (cosPerturbation d a ν) x ∂γ.meas - 1| ≤
      2 * a * Real.exp (-(1 - r ^ 2) * ν ^ 2 / 2) + a * Real.exp (-ν ^ 2 / 2) := by
  set u := cosPerturbation d a ν with hu
  have hum : Measurable u := measurable_cosPerturbation a ν
  set e := Real.exp (-(1 - r ^ 2) * ν ^ 2 / 2)
  have h1 (x : E d) : |gaussAverage ε (fun _ => r) u x - 1| ≤ a * e := by
    rw [hu, gaussAverage_cos hr, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hub (x : E d) : |u x| ≤ 2 := by have := cosPerturbation_mem ha ha' ν x; rw [abs_le]; constructor <;> linarith
  have i1 : Integrable u γ.meas := Integrable.of_bound hum.aestronglyMeasurable 2 (ae_of_all _ hub)
  have i2 : Integrable (fun x => u x * (gaussAverage ε (fun _ => r) u x - 1)) γ.meas :=
    Integrable.of_bound (hum.mul ((measurable_gaussAverage hum).sub_const 1)).aestronglyMeasurable (2 * (a * e)) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul (hub x) (h1 x) (norm_nonneg _) zero_le_two)
  have h2 : ∫ x, u x ∂γ.meas = 1 + a * Real.exp (-ν ^ 2 / 2) := by
    simp only [hu, cosPerturbation]
    rw [integral_add (integrable_const _) ((integrable_cos _ _ _).const_mul a), integral_const_mul, integral_cos_standard hγ]
    simp [neg_div]
  have h3 : ∫ x, u x * gaussAverage ε (fun _ => r) u x ∂γ.meas = ∫ x, u x * (gaussAverage ε (fun _ => r) u x - 1) ∂γ.meas + ∫ x, u x ∂γ.meas := by
    rw [← integral_add i2 i1]; exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h4 : |∫ x, u x * (gaussAverage ε (fun _ => r) u x - 1) ∂γ.meas| ≤ 2 * (a * e) := by
    have := norm_integral_le_of_norm_le_const (μ := γ.meas) (C := 2 * (a * e)) (f := fun x => u x * (gaussAverage ε (fun _ => r) u x - 1))
      (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul (hub x) (h1 x) (norm_nonneg _) zero_le_two)
    simpa using this
  rw [h3, h2]
  have h5 := abs_le.1 h4
  have h6 : 0 ≤ a * Real.exp (-ν ^ 2 / 2) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- (osc-est), l. 4686 -/
theorem osc_estimates : ∃ C : ℝ, ∀ a ν : ℝ, 0 < a → a ≤ 1 / 10 → 1 ≤ ν →
    ∀ x y z : E d, |gaussAverage ε (fun _ => r) (oscFactor ε (fun _ => r) γ (cosPerturbation d a ν)) x - 1| +
      |oscProduct ε (fun _ => r) γ (cosPerturbation d a ν) y - cosPerturbation d a ν y| +
      |gaussAverage ε (fun _ => r) (oscProduct ε (fun _ => r) γ (cosPerturbation d a ν)) z - 1| ≤
        C * a * Real.exp (-((1 - r ^ 2) / 2) * ν ^ 2) := by
  refine ⟨20, fun a ν ha ha' hν x y z => ?_⟩
  set u := cosPerturbation d a ν with hu
  have hum : Measurable u := measurable_cosPerturbation a ν
  have hub : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10 := cosPerturbation_mem ha ha' ν
  set e := Real.exp (-((1 - r ^ 2) / 2) * ν ^ 2) with he
  have he' : Real.exp (-(1 - r ^ 2) * ν ^ 2 / 2) = e := by rw [he]; congr 1; ring
  have he2 : Real.exp (-ν ^ 2 / 2) ≤ e := Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg ν)])
  have he0 : 0 < a * e := by positivity
  have h1 (x : E d) : |gaussAverage ε (fun _ => r) u x - 1| ≤ a * e := by
    rw [hu, gaussAverage_cos hr, he', add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hZ := osc_mass_mem (ε := ε) (ρ := fun _ => r) (γ := γ) hum hub
  have hZ1 := cos_pairing hγ hr (ν := ν) ha ha'
  rw [he'] at hZ1
  have hv := gaussAverage_oscFactor (ε := ε) (ρ := fun _ => r) (γ := γ) (u := u)
  have hF := oscProduct_eq (ε := ε) (ρ := fun _ => r) (γ := γ) hum hub
  set Z := ∫ x, u x * gaussAverage ε (fun _ => r) u x ∂γ.meas
  have hZ2 : |Z - 1| ≤ 3 * (a * e) := hZ1.trans (by nlinarith)
  -- the first term
  have hs := Real.sq_sqrt (show 0 ≤ Z by linarith)
  set s := √Z with hsd
  have hs0 : 9 / 10 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hs1 : |s - 1| ≤ 3 * (a * e) := by
    have : |Z - 1| = |s - 1| * (s + 1) := by rw [← hs, show s ^ 2 - 1 = (s - 1) * (s + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < s + 1)]
    nlinarith [abs_nonneg (s - 1)]
  have t1 : |gaussAverage ε (fun _ => r) (oscFactor ε (fun _ => r) γ u) x - 1| ≤ 5 * (a * e) := by
    rw [hv, div_sub_one (by linarith : s ≠ 0), abs_div, abs_of_pos (by linarith : 0 < s), div_le_iff₀ (by linarith)]
    have : |gaussAverage ε (fun _ => r) u x - s| ≤ a * e + 3 * (a * e) := by
      have := abs_sub_le (gaussAverage ε (fun _ => r) u x) 1 s
      rw [abs_sub_comm 1 s] at this
      linarith [h1 x]
    nlinarith
  -- the second term
  have t2 (y : E d) : |oscProduct ε (fun _ => r) γ u y - u y| ≤ 6 * (a * e) := by
    have : oscProduct ε (fun _ => r) γ u y - u y = u y * (gaussAverage ε (fun _ => r) u y - Z) / Z := by
      rw [hF]; field_simp [(by linarith : Z ≠ 0)]
    rw [this, abs_div, abs_mul, abs_of_pos (by linarith : 0 < Z), abs_of_pos (by linarith [(hub y).1] : 0 < u y), div_le_iff₀ (by linarith)]
    have h2 : |gaussAverage ε (fun _ => r) u y - Z| ≤ a * e + 3 * (a * e) := by
      have := abs_sub_le (gaussAverage ε (fun _ => r) u y) 1 Z
      rw [abs_sub_comm 1 Z] at this
      linarith [h1 y]
    have h3 : u y * |gaussAverage ε (fun _ => r) u y - Z| ≤ 11 / 10 * (a * e + 3 * (a * e)) :=
      mul_le_mul (hub y).2 h2 (abs_nonneg _) (by norm_num)
    nlinarith
  -- the third term
  have t3 : |gaussAverage ε (fun _ => r) (oscProduct ε (fun _ => r) γ u) z - 1| ≤ 7 * (a * e) := by
    have hFm := measurable_oscProduct (ε := ε) (ρ := fun _ => r) (γ := γ) hum
    have hM := oscProduct_mem (ε := ε) (ρ := fun _ => r) (γ := γ) hum hub
    have i1 : Integrable (oscProduct ε (fun _ => r) γ u) (gaussRow ε (fun _ => r) z) := Integrable.of_mem_Icc _ _ hFm.aemeasurable (ae_of_all _ hM)
    have i2 : Integrable u (gaussRow ε (fun _ => r) z) := Integrable.of_mem_Icc _ _ hum.aemeasurable (ae_of_all _ hub)
    have h2 : |gaussAverage ε (fun _ => r) (oscProduct ε (fun _ => r) γ u) z - gaussAverage ε (fun _ => r) u z| ≤ 6 * (a * e) := by
      rw [gaussAverage, gaussAverage, ← integral_sub i1 i2]
      simpa using norm_integral_le_of_norm_le_const (μ := gaussRow ε (fun _ => r) z) (C := 6 * (a * e))
        (f := fun y => oscProduct ε (fun _ => r) γ u y - u y) (ae_of_all _ t2)
    have := abs_sub_le (gaussAverage ε (fun _ => r) (oscProduct ε (fun _ => r) γ u) z) (gaussAverage ε (fun _ => r) u z) 1
    linarith [h1 z]
  linarith [t1, t2 y, t3]

/-- l. 4690–4709, (osc-test) l. 4706, and l. 4728–4734 -/
theorem osc_initial : ∃ C ν₀ : ℝ, ∀ a ν : ℝ, 0 < a → a ≤ 1 / 10 → 1 ≤ ν →
    ∀ q : PTwo (E d), (q.meas = γ.meas.withDensity fun x =>
        ENNReal.ofReal (oscProduct ε (fun _ => r) γ (cosPerturbation d a ν) x)) →
      AnalyticOnNhd ℝ (oscProduct ε (fun _ => r) γ (cosPerturbation d a ν)) univ ∧
      klDiv q.meas γ.meas ≤ ENNReal.ofReal (C * a ^ 2) ∧
      sinkhornDiv ε q γ ≤ C * a * Real.exp (-((1 - r ^ 2) / 2) * ν ^ 2) ∧
      (ν₀ ≤ ν → a / (3 * ν) ≤ dist q γ ∧ dist q γ ^ 2 ≤ C / ν ^ 2) := by
  have hε := ε.2
  have hr0 := hr.pos
  have hr1 := hr.sq_lt_one
  have hγ' : γ.meas = multivariateGaussian 0 (Matrix.diagonal fun _ => 1) := by rw [hγ, Matrix.diagonal_one]
  obtain ⟨C₁, h₁⟩ := osc_estimates hγ hr
  obtain ⟨C₂, h₂⟩ := osc_energy (d := d) (β := fun _ => 1) (ρ := fun _ => r) hγ' (fun _ => hr)
  -- the Gaussian moment and the Fourier estimate
  obtain ⟨m, hm, hmγ⟩ := exists_isStronglyLogConcave_gaussian Matrix.PosDef.one hγ
  obtain ⟨b, hb, hi⟩ := hmγ.hasGaussianMoment hm
  set G := ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂γ.meas with hG
  have hGt : G ≠ ⊤ := by
    have := hi.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)] at this
    exact this.ne
  obtain ⟨C₃, h₃⟩ := fourier_inverse d ε b (3 * G.toReal) hb
  set k := (1 - r ^ 2) / 2 with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  set D₁ := max C₁ 1 with hD1
  have hD10 : 1 ≤ D₁ := le_max_right _ _
  set D₂ := max C₂ 1 with hD2
  have hD20 : 1 ≤ D₂ := le_max_right _ _
  set D₃ := max C₃ 1 with hD3
  have hD30 : 1 ≤ D₃ := le_max_right _ _
  set c := √(k / (4 * D₃)) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = k / (4 * D₃) := Real.sq_sqrt (by positivity)
  set A := D₃ / c ^ 2 + D₃ * √(D₂ * (2 * D₁)) * (4 / k) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(D₁ + 1) ^ 2 + D₂ * (2 * D₁) + A, max (1 / c) (√(12 * D₁ / k)), fun a ν ha ha' hν q hq => ?_⟩
  set C := (D₁ + 1) ^ 2 + D₂ * (2 * D₁) + A with hCd
  have hν0 : 0 < ν := by linarith
  set u := cosPerturbation d a ν with hu
  have hum : Measurable u := measurable_cosPerturbation a ν
  have hub : ∀ x, 9 / 10 ≤ u x ∧ u x ≤ 11 / 10 := cosPerturbation_mem ha ha' ν
  have hFm := measurable_oscProduct (ε := ε) (ρ := fun _ => r) (γ := γ) hum
  have hM := oscProduct_mem (ε := ε) (ρ := fun _ => r) (γ := γ) hum hub
  have hF0 (x : E d) : 0 ≤ oscProduct ε (fun _ => r) γ u x := by linarith [(hM x).1]
  set F := oscProduct ε (fun _ => r) γ u with hF
  set e := Real.exp (-k * ν ^ 2) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_pos hk0 (pow_pos hν0 2)])
  have hest (x y z : E d) := (h₁ a ν ha ha' hν x y z).trans
    (by gcongr; exact le_max_left C₁ 1 : C₁ * a * e ≤ D₁ * a * e)
  have e1 (x : E d) : |gaussAverage ε (fun _ => r) (oscFactor ε (fun _ => r) γ u) x - 1| ≤ D₁ * a * e := by
    linarith [hest x x x, abs_nonneg (F x - u x), abs_nonneg (gaussAverage ε (fun _ => r) F x - 1)]
  have e2 (x : E d) : |F x - u x| ≤ D₁ * a * e := by
    linarith [hest x x x, abs_nonneg (gaussAverage ε (fun _ => r) (oscFactor ε (fun _ => r) γ u) x - 1), abs_nonneg (gaussAverage ε (fun _ => r) F x - 1)]
  have e3 (x : E d) : |gaussAverage ε (fun _ => r) F x - 1| ≤ D₁ * a * e := by
    linarith [hest x x x, abs_nonneg (gaussAverage ε (fun _ => r) (oscFactor ε (fun _ => r) γ u) x - 1), abs_nonneg (F x - u x)]
  have e4 (x : E d) : |F x - 1| ≤ (D₁ + 1) * a := by
    have h1 := abs_sub_le (F x) (u x) 1
    have h2 := cosPerturbation_sub ha ν x
    have h3 : D₁ * a * e ≤ D₁ * a := mul_le_of_le_one_right (by positivity) he1
    linarith [e2 x]
  have hS : sinkhornDiv ε q γ ≤ D₂ * (2 * D₁) * a * e := by
    refine (h₂ u hum hub q hq _ _ e1 e3).trans ?_
    calc _ ≤ D₂ * (D₁ * a * e + D₁ * a * e) := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have hFi : Integrable F γ.meas := Integrable.of_mem_Icc _ _ hFm.aemeasurable (ae_of_all _ hM)
  refine ⟨?_, ?_, ?_, fun hν1 => ⟨?_, ?_⟩⟩
  · -- analyticity
    have h1 (x : E d) : AnalyticAt ℝ (fun x : E d => x 0) x := (EuclideanSpace.proj 0 : E d →L[ℝ] ℝ).analyticAt x
    have h2 (s : ℝ) (x : E d) : AnalyticAt ℝ (fun x : E d => Real.cos (s * x 0)) x := Real.analyticAt_cos.comp (analyticAt_const.mul (h1 x))
    have h3 : F = fun x => u x * (1 + a * Real.exp (-(1 - r ^ 2) * ν ^ 2 / 2) * Real.cos (r * ν * x 0)) /
        ∫ y, u y * gaussAverage ε (fun _ => r) u y ∂γ.meas := by
      funext x; rw [hF, oscProduct_eq hum hub, ← gaussAverage_cos hr]
    intro x _
    rw [h3]
    exact ((analyticAt_const.add (analyticAt_const.mul (h2 ν x))).mul (analyticAt_const.add (analyticAt_const.mul (h2 _ x)))).div_const
  · refine (Measure.klDiv_le_ofReal_sq_mul_measure_univ_of_abs_measureReal_sub_le q.meas γ.meas (δ := (D₁ + 1) * a) fun s hs => ?_).trans ?_
    · have h1 : q.meas.real s = ∫ x in s, F x ∂γ.meas := by
        rw [measureReal_def, hq, withDensity_apply _ hs, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFi.integrableOn.1]
      have h2 : γ.meas.real s = ∫ x in s, (1 : ℝ) ∂γ.meas := by simp
      rw [h1, h2, ← integral_sub hFi.integrableOn (integrable_const _), ← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, mul_one]; exact e4 x
    · simp only [measure_univ, mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow]
      have : (D₁ + 1) ^ 2 ≤ C := by rw [hCd]; have : 0 ≤ D₂ * (2 * D₁) := by positivity
                                    linarith
      gcongr
  · refine hS.trans ?_
    have : D₂ * (2 * D₁) ≤ C := by rw [hCd]; linarith [sq_nonneg (D₁ + 1)]
    gcongr
  · -- the test function
    have hL : LipschitzWith 1 fun x : E d => ν⁻¹ * Real.cos (ν * x 0) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have h1 : |Real.cos (ν * x 0) - Real.cos (ν * y 0)| ≤ |ν * x 0 - ν * y 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (ν * x 0) (ν * y 0)
      have h2 : |x 0 - y 0| ≤ dist x y := by rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x - y) 0
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hν0), NNReal.coe_one, one_mul]
      rw [← mul_sub, abs_mul, abs_of_pos hν0] at h1
      calc _ ≤ ν⁻¹ * (ν * |x 0 - y 0|) := by gcongr
        _ = |x 0 - y 0| := by field_simp
        _ ≤ _ := h2
    refine le_trans ?_ ((le_abs_self _).trans (abs_integral_sub_le_dist hL q γ))
    have hcm : Measurable fun x : E d => Real.cos (ν * x 0) := by fun_prop
    have hcb (x : E d) : ‖Real.cos (ν * x 0)‖ ≤ 1 := Real.abs_cos_le_one _
    have i1 := integrable_cos γ.meas ν (0 : Fin d)
    have i2 := integrable_cos γ.meas (2 * ν) (0 : Fin d)
    have i3 : Integrable (fun x => (F x - u x) * Real.cos (ν * x 0)) γ.meas :=
      Integrable.of_bound ((hFm.sub hum).mul hcm).aestronglyMeasurable (D₁ * a * e) (ae_of_all _ fun x => by
        rw [norm_mul]; exact (mul_le_mul (e2 x) (hcb x) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    have i4 : Integrable (fun x : E d => a / 2 + a / 2 * Real.cos (2 * ν * x 0)) γ.meas := (integrable_const _).add (i2.const_mul _)
    have h1 : ∫ x, ν⁻¹ * Real.cos (ν * x 0) ∂q.meas - ∫ x, ν⁻¹ * Real.cos (ν * x 0) ∂γ.meas =
        ν⁻¹ * (∫ x, (F x - u x) * Real.cos (ν * x 0) ∂γ.meas + (a / 2 + a / 2 * Real.exp (-((2 * ν) ^ 2 / 2)))) := by
      have h2 : a / 2 + a / 2 * Real.exp (-((2 * ν) ^ 2 / 2)) = ∫ x : E d, (a / 2 + a / 2 * Real.cos (2 * ν * x 0)) ∂γ.meas := by
        rw [integral_add (integrable_const _) (i2.const_mul _), integral_const_mul, integral_cos_standard hγ]; simp
      rw [hq, integral_withDensity_ofReal hFm hF0, ← integral_sub (by
        refine (i1.const_mul ν⁻¹).bdd_mul (c := 2) hFm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (hF0 x)]; exact (hM x).2) (i1.const_mul _), h2, ← integral_add i3 i4, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have := Real.cos_sq (ν * x 0)
      rw [← mul_assoc] at this
      simp only [hu, cosPerturbation]
      linear_combination ν⁻¹ * a * this
    rw [h1]
    have h2 : |∫ x, (F x - u x) * Real.cos (ν * x 0) ∂γ.meas| ≤ D₁ * a * e := by
      have := norm_integral_le_of_norm_le_const (μ := γ.meas) (C := D₁ * a * e) (f := fun x => (F x - u x) * Real.cos (ν * x 0))
        (ae_of_all _ fun x => by rw [norm_mul]; exact (mul_le_mul (e2 x) (hcb x) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
      simpa using this
    have h3 : D₁ * e ≤ 1 / 12 := by
      have h4 : √(12 * D₁ / k) ≤ ν := (le_max_right _ _).trans hν1
      have h5 : 12 * D₁ / k ≤ ν ^ 2 := by rwa [Real.sqrt_le_left hν0.le] at h4
      rw [div_le_iff₀ hk0] at h5
      have h6 := Real.add_one_le_exp (k * ν ^ 2)
      have h7 : e = (Real.exp (k * ν ^ 2))⁻¹ := by rw [he, ← Real.exp_neg]; congr 1; ring
      rw [h7, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    have h8 := (abs_le.1 h2).1
    have h9 : 0 < Real.exp (-((2 * ν) ^ 2 / 2)) := Real.exp_pos _
    have h10 : a / 3 ≤ ∫ x, (F x - u x) * Real.cos (ν * x 0) ∂γ.meas + (a / 2 + a / 2 * Real.exp (-((2 * ν) ^ 2 / 2))) := by
      have : D₁ * a * e ≤ a * (1 / 12) := by nlinarith
      nlinarith
    calc a / (3 * ν) = ν⁻¹ * (a / 3) := by field_simp
      _ ≤ _ := by gcongr
  · -- the upper bound for the initial distance
    have hqle : q.meas ≤ (2 : ℝ≥0∞) • γ.meas := by
      rw [hq, ← withDensity_const]
      refine withDensity_mono (ae_of_all _ fun x => ?_)
      simpa using ENNReal.ofReal_le_ofReal (hM x).2
    have hmom : ∫⁻ x, ENNReal.ofReal (Real.exp (b * ‖x‖ ^ 2)) ∂(q.meas + γ.meas) ≤ ENNReal.ofReal (3 * G.toReal) := by
      rw [lintegral_add_measure, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hGt]
      refine (add_le_add_left (lintegral_mono' hqle le_rfl) _).trans_eq ?_
      rw [lintegral_smul_measure, ← hG, smul_eq_mul, ENNReal.ofReal_ofNat]
      ring
    have hR : 1 ≤ c * ν := by
      have := (le_max_left _ _).trans hν1
      rwa [div_le_iff₀ hc0, mul_comm] at this
    have h1 := h₃ q γ hmom (c * ν) hR
    have hS0 := sinkhornDiv_nonneg ε q γ
    have h2 : √(sinkhornDiv ε q γ) ≤ √(D₂ * (2 * D₁)) * Real.exp (-(k / 2) * ν ^ 2) := by
      have : Real.exp (-(k / 2) * ν ^ 2) = √e := by
        rw [he, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [this, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt (hS.trans ?_)
      have : D₂ * (2 * D₁) * a ≤ D₂ * (2 * D₁) := mul_le_of_le_one_right (by positivity) (by linarith)
      gcongr
    have h3 : Real.exp (D₃ * (c * ν) ^ 2) * Real.exp (-(k / 2) * ν ^ 2) ≤ 4 / k / ν ^ 2 := by
      rw [← Real.exp_add, show D₃ * (c * ν) ^ 2 + -(k / 2) * ν ^ 2 = -(k / 4 * ν ^ 2) by rw [mul_pow, hc2]; field_simp; ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      have := Real.add_one_le_exp (k / 4 * ν ^ 2)
      calc (4 / k / ν ^ 2)⁻¹ = k / 4 * ν ^ 2 := by field_simp
        _ ≤ _ := by linarith
    calc dist q γ ^ 2 ≤ C₃ / (c * ν) ^ 2 + C₃ * Real.exp (C₃ * (c * ν) ^ 2) * √(sinkhornDiv ε q γ) := h1
      _ ≤ D₃ / (c * ν) ^ 2 + D₃ * Real.exp (D₃ * (c * ν) ^ 2) * (√(D₂ * (2 * D₁)) * Real.exp (-(k / 2) * ν ^ 2)) := by
        have : C₃ ≤ D₃ := le_max_left _ _
        gcongr
      _ = D₃ / c ^ 2 / ν ^ 2 + D₃ * √(D₂ * (2 * D₁)) * (Real.exp (D₃ * (c * ν) ^ 2) * Real.exp (-(k / 2) * ν ^ 2)) := by
        rw [mul_pow, div_div]; ring
      _ ≤ D₃ / c ^ 2 / ν ^ 2 + D₃ * √(D₂ * (2 * D₁)) * (4 / k / ν ^ 2) := by gcongr
      _ = A / ν ^ 2 := by rw [hA]; ring
      _ ≤ _ := by
        have : A ≤ C := by rw [hCd]; have : 0 ≤ D₂ * (2 * D₁) := by positivity
                           linarith [sq_nonneg (D₁ + 1)]
        gcongr

/-- l. 4711–4725 -/
theorem osc_lower {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 10) :
    ∃ B : ℝ, 0 < B ∧ ∀ T ≥ 2, ∀ q : ℝ → PTwo (E d), IsFlow (fun _ => ε) γ q → ((q 0).meas = γ.meas.withDensity fun x =>
        ENNReal.ofReal (oscProduct ε (fun _ => r) γ (cosPerturbation d a (B * √(1 + Real.log T))) x)) →
      ∀ t, 0 ≤ t → t ≤ T → a / (6 * B * √(1 + Real.log T)) ≤ dist (q t) γ := by
  obtain ⟨C, ν₀, h⟩ := osc_initial hγ hr
  have hr1 := hr.sq_lt_one
  set k := (1 - r ^ 2) / 2 with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  set D := max C 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ k * (max ν₀ 1) ^ 2 ≤ s ∧ 36 * D / k * ((2 + s) * Real.exp (-s)) ≤ a := by
    have h1 : Tendsto (fun s : ℝ => 36 * D / k * ((2 + s) * Real.exp (-s))) atTop (𝓝 0) := by
      have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2).add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      have h3 := h2.const_mul (36 * D / k)
      simp only [pow_zero, one_mul, pow_one, mul_zero, add_zero] at h3
      exact h3.congr fun s => by ring
    obtain ⟨s, ⟨h2, h3⟩, h4⟩ := (((h1.eventually_lt_const ha).and (eventually_ge_atTop 0)).and
      (eventually_ge_atTop (k * (max ν₀ 1) ^ 2))).exists
    exact ⟨s, h3, h4, h2.le⟩
  set B := √((2 + s) / k) with hB
  have hB2 : B ^ 2 = (2 + s) / k := Real.sq_sqrt (by positivity)
  have hBm : max ν₀ 1 ≤ B := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hk0]; linarith
  have hB1 : 1 ≤ B := (le_max_right _ _).trans hBm
  refine ⟨B, by linarith, fun T hT q hq hq0 t ht htT => ?_⟩
  set L := 1 + Real.log T with hL
  have hL1 : 1 ≤ L := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T); linarith
  have hTL : T ≤ Real.exp L := by
    have : T = Real.exp (Real.log T) := (Real.exp_log (by linarith)).symm
    rw [this]; exact Real.exp_le_exp.2 (by linarith)
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  set n := B * √L with hn
  have hn2 : n ^ 2 = B ^ 2 * L := by rw [hn, mul_pow, Real.sq_sqrt (show 0 ≤ L by linarith)]
  have hnB : B ≤ n := le_mul_of_one_le_right (by linarith) hsL
  have hn1 : 1 ≤ n := hB1.trans hnB
  obtain ⟨-, -, h3, h4⟩ := h a n ha ha' hn1 (q 0) hq0
  have h5 := (h4 (((le_max_left _ _).trans hBm).trans hnB)).1
  have h6 : dist (q t) (q 0) ^ 2 ≤ (a / (6 * n)) ^ 2 := by
    have h7 := hq.dist_sq_le ht
    have hSn := sinkhornDiv_nonneg ε (q 0) γ
    calc dist (q t) (q 0) ^ 2 ≤ t * sinkhornDiv ε (q 0) γ := h7.1.trans h7.2
      _ ≤ Real.exp L * (D * a * Real.exp (-k * n ^ 2)) := by
        refine mul_le_mul (htT.trans hTL) (h3.trans ?_) hSn (Real.exp_pos _).le
        gcongr; exact le_max_left _ _
      _ = D * a * (Real.exp (-L) * Real.exp (-(s * L))) := by
        have : -k * n ^ 2 = -(2 * L + s * L) := by rw [hn2, hB2]; field_simp
        rw [this, mul_left_comm, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ D * a * (L⁻¹ * Real.exp (-s)) := by
        have h5 : Real.exp (-L) ≤ L⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp L])
        have h6 : Real.exp (-(s * L)) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by nlinarith)
        gcongr
      _ ≤ a ^ 2 / (36 * n ^ 2) := by
        rw [le_div_iff₀ (by positivity), hn2, hB2]
        calc _ = a * (36 * D / k * ((2 + s) * Real.exp (-s))) := by field_simp
          _ ≤ a * a := by gcongr
          _ = _ := by ring
      _ = _ := by ring
  have h7 : dist (q t) (q 0) ≤ a / (6 * n) := (abs_le_of_sq_le_sq' h6 (by positivity)).2
  have h8 := dist_triangle_left (q 0) γ (q t)
  rw [mul_assoc]
  have h9 : a / (3 * n) = 2 * (a / (6 * n)) := by field_simp; ring
  linarith

end SGF

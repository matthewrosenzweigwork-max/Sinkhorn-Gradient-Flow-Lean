module
public import SinkhornGradientFlow.Independent.CutTargetLog

/-! # The limit of the second factor

Manuscript, l. 6656-6663 (row N143): `c_X ρ_X(A·) → u Hu(A·)` in every `C_b^k`, with a uniform positive lower bound, and the elementary bound of the
logarithm of a quotient of integrals. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.Arr
variable {d N : ℕ} {D : Data d N} {ϑ χ : E d → ℝ}

theorem second_factor_limit (hF : Full D ϑ χ) : (∀ (k : ℕ) (η : ℝ), 0 < η → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ w,
      ‖iteratedFDeriv ℝ k (fun w => D.cX ϑ a X e w * D.ρ a X (D.Az w) - D.u w * heat 1 D.u (D.Az w)) w‖ ≤ η) ∧
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ X, D.IsMotion a X → ∀ e, D.IsInverse χ a X e → ∀ w, m ≤ D.cX ϑ a X e w * D.ρ a X (D.Az w) := by
  have hD := hF.ok
  obtain ⟨K, m, -, hK, hm, hu, -⟩ := hD.exists_band
  obtain ⟨c, hc, hlow⟩ := hD.factor.1
  obtain ⟨-, U, -, -, hU⟩ := hD.exists_u_bound
  have hHu := hu.heat hm
  have hH : ∀ y, c ≤ heat 1 D.u y := fun y => (heat_mem_Icc (hu.contDiff (n := 0)).continuous hlow hU y).1
  have hu0 : ∀ w, 0 < D.u w := fun w => hc.trans_le (hlow w)
  have hH0 : ∀ w, 0 < heat 1 D.u w := fun w => hc.trans_le (hH w)
  have s1 := smallJets_cX hF
  have s2 := smallJets_ρ hF
  have hsm : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => D.cX ϑ r.1 r.2.1.1 r.2.1.2 w / D.u w - 1) ∧
      ContDiff ℝ ∞ (fun w => D.ρ r.1 r.2.1.1 w / heat 1 D.u w - 1) := by
    refine runs_of ?_
    filter_upwards [(cutoff_factor hD hF.dim hF.symϑ hF.symχ).2.1, eventually_contDiff_ρ hD] with a h1 h2 X hX e he _
    exact ⟨((h1 X hX e he).1.contDiff.div hu.contDiff fun w => (hu0 w).ne').sub contDiff_const,
      ((h2 X hX).div hHu.contDiff fun w => (hH0 w).ne').sub contDiff_const⟩
  have c1 := hsm.mono fun r h => h.1
  have c2 := hsm.mono fun r h => h.2
  have c2' : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => D.ρ r.1 r.2.1.1 (dgL D.α w) / heat 1 D.u (dgL D.α w) - 1) :=
    c2.mono fun r h => h.comp (dgL D.α).contDiff
  have s2' := s2.comp_clm c2 (dgL D.α)
  constructor
  · intro k η hη
    have s12 := s1.bdd.smul_small s2' c1 c2'
    have c12 : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => (D.cX ϑ r.1 r.2.1.1 r.2.1.2 w / D.u w - 1) •
        (D.ρ r.1 r.2.1.1 (dgL D.α w) / heat 1 D.u (dgL D.α w) - 1)) := (c1.and c2').mono fun r h => h.1.smul h.2
    have c3 : ∀ᶠ r in runs D χ, ContDiff ℝ ∞ (fun w => D.cX ϑ r.1 r.2.1.1 r.2.1.2 w / D.u w - 1 +
        (D.ρ r.1 r.2.1.1 (dgL D.α w) / heat 1 D.u (dgL D.α w) - 1)) := (c1.and c2').mono fun r h => h.1.add h.2
    have s3 := (s1.add s2' c1 c2').add s12 c3 c12
    have c4 := (c3.and c12).mono fun r h => h.1.add h.2
    have hbase : BddJets (runs D χ) fun _ w => D.u w * heat 1 D.u (D.Az w) := fun n => by
      obtain ⟨C₁, hC₁, h1⟩ := bddJets_band (l := runs D χ) hu hK hm n
      obtain ⟨C₂, hC₂, h2⟩ := bddJets_band (l := runs D χ) hHu hK hm n
      refine ⟨max 1 (2 ^ n * C₁ * (C₂ * max 1 ‖dgL D.α‖ ^ n)), le_max_left _ _, ?_⟩
      filter_upwards [h1, h2] with r h1 h2 x
      have h3 : JetLe n (fun w => heat 1 D.u (dgL D.α w)) x (C₂ * max 1 ‖dgL D.α‖ ^ n) :=
        (h2 (dgL D.α x)).comp_clm (dgL D.α) (le_max_left _ _) (le_max_right _ _) hHu.contDiff
      exact ((h1 x).mul h3 hu.contDiff (hHu.contDiff.comp (dgL D.α).contDiff)).mono (le_max_right _ _)
    have hbc : ContDiff ℝ ∞ fun w => D.u w * heat 1 D.u (D.Az w) := hu.contDiff.mul (hHu.contDiff.comp (dgL D.α).contDiff)
    have s4 := s3.smul hbase c4 (.of_forall fun _ => hbc)
    have h5 := eventually_runs.1 (s4 k η hη)
    filter_upwards [h5] with a h5 X hX e he w
    have h6 := h5 X e ⟨hX, he⟩ w k le_rfl
    refine le_of_eq_of_le ?_ h6
    congr 2
    funext y
    have := (hu0 y).ne'
    have := (hH0 (D.Az y)).ne'
    have e1 : dgL D.α y = D.Az y := rfl
    simp only [smul_eq_mul, e1]
    field_simp
    ring
  · have half : ∀ {F : Run D χ → E d → ℝ}, SmallJets (runs D χ) (fun r w => F r w - 1) → ∀ᶠ r in runs D χ, ∀ w, 1 / 2 ≤ F r w := fun h =>
      (h 0 (1 / 2) (by norm_num)).mono fun r h w => by
        have := (abs_le.1 (h w).abs_le).1; linarith
    refine ⟨c / 2 * (c / 2), by positivity, ?_⟩
    have h1 := eventually_runs.1 ((half s1).and (half s2))
    filter_upwards [h1] with a h1 X hX e he w
    obtain ⟨p1, p2⟩ := h1 X e ⟨hX, he⟩
    have h2 := (le_div_iff₀ (hu0 w)).1 (p1 w)
    have h3 := (le_div_iff₀ (hH0 (D.Az w))).1 (p2 (D.Az w))
    change 1 / 2 * D.u w ≤ D.cX ϑ a X e w at h2
    change 1 / 2 * heat 1 D.u (D.Az w) ≤ D.ρ a X (D.Az w) at h3
    have h4 := hlow w
    have h5 := hH (D.Az w)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

theorem log_integral_ratio {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0) {a₁ a₂ : α → ℝ} (h1 : ∀ x, 0 < a₁ x) (h2 : ∀ x, 0 < a₂ x)
    (i1 : Integrable a₁ μ) (i2 : Integrable a₂ μ) {η : ℝ} (h : ∀ x, |Real.log (a₁ x / a₂ x)| ≤ η) : |Real.log ((∫ x, a₁ x ∂μ) / ∫ x, a₂ x ∂μ)| ≤ η := by
  have hpos : ∀ {f : α → ℝ}, (∀ x, 0 < f x) → Integrable f μ → 0 < ∫ x, f x ∂μ := fun {f} hf hi => by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hf x).le) hi]
    have : Function.support f = univ := eq_univ_of_forall fun x => (hf x).ne'
    rw [this]
    exact Measure.measure_univ_pos.2 hμ
  have P1 := hpos h1 i1
  have P2 := hpos h2 i2
  have key : ∀ x, a₁ x ≤ Real.exp η * a₂ x ∧ Real.exp (-η) * a₂ x ≤ a₁ x := fun x => by
    have h3 := abs_le.1 (h x)
    have h4 := div_pos (h1 x) (h2 x)
    constructor
    · exact (div_le_iff₀ (h2 x)).1 ((Real.log_le_iff_le_exp h4).1 h3.2)
    · exact (le_div_iff₀ (h2 x)).1 ((Real.le_log_iff_exp_le h4).1 h3.1)
  have u1 : ∫ x, a₁ x ∂μ ≤ Real.exp η * ∫ x, a₂ x ∂μ := by
    rw [← integral_const_mul]; exact integral_mono i1 (i2.const_mul _) fun x => (key x).1
  have u2 : Real.exp (-η) * ∫ x, a₂ x ∂μ ≤ ∫ x, a₁ x ∂μ := by
    rw [← integral_const_mul]; exact integral_mono (i2.const_mul _) i1 fun x => (key x).2
  have h4 := div_pos P1 P2
  exact abs_le.2 ⟨(Real.le_log_iff_exp_le h4).2 ((le_div_iff₀ P2).2 u2), (Real.log_le_iff_le_exp h4).2 ((div_le_iff₀ P2).2 u1)⟩
end SGF.Arr

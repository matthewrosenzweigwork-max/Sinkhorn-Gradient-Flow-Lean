module
public import SinkhornGradientFlow.Flow.EndHypotheses
public import SinkhornGradientFlow.Independent.EndSetup
public import SinkhornGradientFlow.Defs.Flow
import SinkhornGradientFlow.Flow.PolygonBounds
import SinkhornGradientFlow.Flow.PolygonPaste
import SinkhornGradientFlow.Flow.PolygonSegment
import SinkhornGradientFlow.Flow.SegmentError
import SinkhornGradientFlow.Flow.ReferenceTarget
import SinkhornGradientFlow.Flow.JointReference
import SinkhornGradientFlow.Flow.EndComparison
import SinkhornGradientFlow.Flow.FlowStage
import SinkhornGradientFlow.Flow.ClipVelocity
import SinkhornGradientFlow.Flow.EndClip

/-! # The confinement for every finite number of steps, from the statement of Proposition C.11, l. 18622–18626 and 18660–18710 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
open SGF.Polygon

variable {J e e' : ℕ} [NeZero J]

theorem confine_polygon_of (HC : SlowConfinementText) (D : Setup J e e') {a₀ : ℝ} (ha : 0 < a₀) (C₀ K : ℝ) :
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ pt : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')), dist pt (D.p t) ≤ t ^ 30000 →
      ∃ δ₀ > 0, ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ p' : PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')), dist p' pt < δ₀ →
        GaussianMomentLE a₀ C₀ p'.meas → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ h₀) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (lab : Ω → (Fin D.S.n × Fin D.S'.n) × ℝ)
          (X : ℕ → Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P)
          (Xb : Lp (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) 2 P),
          HasLaw lab (labelMeasure D.B D.S D.S') P →
          (∀ k, X (k + 1) =ᵐ[P] fun w => X k w + h k • velocity ε (lawOf (X k)) p' (X k w)) →
          (∀ k, ∀ F : Set Ω, MeasurableSet F → eLpNorm (F.indicator (X k)) 2 P ≤
            ENNReal.ofReal (δ₀ + K * t ^ (-(1 / 2) : ℝ) * P.real F ^ (1 / 4 : ℝ))) →
          ‖X 0 - Xb‖ ≤ 3 * t ^ 900 →
          eLpNorm (fun w => Xb w - D.goal (cutL Λ t) (lab w)) ⊤ P ≤ ENNReal.ofReal (t ^ 27) →
          P.real {w | t ^ 27 < ‖X 0 w - Xb w‖} ≤ t ^ 1700 ∧
          ∀ k, P.real {w | t ^ (17 / 4 : ℝ) ≤ ‖blockOne (X k w) - D.S.x (lab w).1.1‖} ≤ t ^ 1700 := by
  obtain ⟨Λ₀, HS⟩ := confine_sequence_of HC D
  obtain ⟨a₁, C₁, ha₁, HR⟩ := D.exists_reference
  set a := min a₀ a₁ with haa
  have ha0 : 0 < a := lt_min ha ha₁
  obtain ⟨C, hC, HE⟩ := exists_segment_error (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) (|K| + 5) ha0 (max C₀ C₁)
  refine ⟨max Λ₀ 1, fun Λ hΛ => ?_⟩
  have hΛ1 : 1 ≤ Λ := (le_max_right _ _).trans hΛ
  have hΛ0 : 0 < Λ := by linarith
  have t9 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 / 9 := eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [HS Λ ((le_max_left _ _).trans hΛ), eventually_sqrt_mul_cutL_le (2 * Λ), eventually_le_cutL hΛ0 (2 * D.size 1), eventually_square_root_le C K,
    self_mem_nhdsWithin, t9, eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds D.time_pos)] with t HS hsqrt hcut hroot h0 ht9 htt ε hε pt hpt
  have h0 : 0 < t := h0
  have ht1 : t ≤ 1 := by linarith
  have ht : t ∈ Ioo 0 D.t₁ := ⟨h0, htt⟩
  have pw : ∀ {m n : ℕ}, m ≤ n → t ^ n ≤ t ^ m := fun h => pow_le_pow_of_le_one h0.le ht1 h
  obtain ⟨-, -, -, -, -, gt, -, -⟩ := HR t ht
  have gt' : GaussianMomentLE a (max C₀ C₁) (D.p t).meas := gt.mono (min_le_right _ _) (le_max_right _ _)
  set L := cutL Λ t with hLdef
  have e2 : cutL (2 * Λ) t = 2 * L := by rw [hLdef, cutL, cutL]; ring
  rw [e2] at hsqrt
  have hL : 0 ≤ L := cutL_nonneg hΛ0.le
  have hsq0 : 0 < √t := Real.sqrt_pos.2 h0
  have hhalf2 : t ^ (-(1 / 2) : ℝ) = (√t)⁻¹ := by rw [Real.rpow_neg h0.le, Real.sqrt_eq_rpow]
  have hLt : 2 * L ≤ t ^ (-(1 / 2) : ℝ) := by rw [hhalf2, ← one_div, le_div_iff₀ hsq0, mul_comm]; exact hsqrt
  have hu1 : 1 ≤ t ^ (-(1 / 2) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 ht1 (by norm_num)
  have hut : t ^ (-(1 / 2) : ℝ) * t ≤ 1 := by rw [← Real.rpow_add_one h0.ne']; exact Real.rpow_le_one h0.le ht1 (by norm_num)
  have b0 : 0 ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg h0.le _
  obtain ⟨⟨G, HG⟩, HE⟩ := HE t (2 * L) ε h0 ht1 hsqrt hε (D.p t) gt'
  obtain ⟨h₀, hh₀, hh₁, hstep⟩ := exists_step_bound hC (G := |G| + 1) (by linarith [abs_nonneg G]) (r := t ^ 50 / 2) (by positivity) (t ^ (-(1 / 4) : ℝ)) b0
  refine ⟨t ^ 400, by positivity, h₀, hh₀, hh₁, fun p' hp' gp h hh Ω _ P _ lab X Xb hlab hX htail hX0 hXb => ?_⟩
  have gp' : GaussianMomentLE a (max C₀ C₁) p'.meas := gp.mono (min_le_left _ _) (le_max_left _ _)
  set E : Set Ω := {w | t ^ 27 < ‖X 0 w - Xb w‖} with hEdef
  have hE : MeasurableSet E := by
    refine measurableSet_lt measurable_const ?_
    exact (((Lp.stronglyMeasurable (X 0)).measurable).sub (Lp.stronglyMeasurable Xb).measurable).norm
  have hPE : P.real E ≤ t ^ 1700 := by
    have h1 := mul_measureReal_lt_norm_le (X 0 - Xb) (c := t ^ 27) (by positivity)
    have h2 : P.real E = P.real {w | t ^ 27 < ‖(X 0 - Xb : Lp _ 2 P) w‖} := by
      refine measureReal_congr ?_
      filter_upwards [Lp.coeFn_sub (X 0) Xb] with w hw
      change t ^ 27 < ‖X 0 w - Xb w‖ ↔ t ^ 27 < ‖(X 0 - Xb : Lp _ 2 P) w‖
      rw [hw, Pi.sub_apply]
    rw [← h2] at h1
    have h3 : (3 * t ^ 900) ^ 2 ≤ (t ^ 27) ^ 2 * t ^ 1700 := by
      have h4 : 9 * t ^ 46 ≤ 1 := by
        have := pw (show 1 ≤ 46 by norm_num); rw [pow_one] at this; linarith
      calc (3 * t ^ 900) ^ 2 = (t ^ 27) ^ 2 * t ^ 1700 * (9 * t ^ 46) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h4
    have h5 : 0 < (t ^ 27) ^ 2 := by positivity
    exact le_of_mul_le_mul_left (h1.trans ((pow_le_pow_left₀ (norm_nonneg _) hX0 2).trans h3)) h5
  -- the auxiliary labels
  set A := auxLp ε (D.p t) p' h hE Xb X with hA
  have hAX : ∀ j, ∀ᵐ w ∂P, w ∉ E → A j w = X j w := fun j => auxLp_eq hX j
  have hinit : ∀ᵐ w ∂P, ‖A 0 w - D.goal L (lab w)‖ ≤ t ^ 26 / 2 := by
    have h1 := ae_norm_le_of_eLpNorm_top_le (by positivity) hXb
    have h2 : 2 * t ^ 27 ≤ t ^ 26 / 2 := by
      have h26 : 0 ≤ t ^ 26 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ht9 h26]
    have h27 : 0 ≤ t ^ 27 := by positivity
    filter_upwards [h1, pasteLp_ae hE Xb (X 0)] with w a1 a2
    refine le_trans ?_ h2
    by_cases hw : w ∈ E
    · rw [hA, auxLp, a2.1 hw]; linarith
    · rw [hA, auxLp, a2.2 hw]
      have a3 : ‖X 0 w - Xb w‖ ≤ t ^ 27 := not_lt.1 hw
      calc _ = ‖(X 0 w - Xb w) + (Xb w - D.goal L (lab w))‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hA0 : ∃ M, ∀ᵐ w ∂P, ‖A 0 w‖ ≤ M := by
    refine ⟨2 * D.size 1 + L + t ^ 26 / 2, ?_⟩
    filter_upwards [hinit] with w hw
    calc ‖A 0 w‖ = ‖D.goal L (lab w) + (A 0 w - D.goal L (lab w))‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (D.norm_goal_le hL _) hw)
  have hbd := auxLp_bounded (hE := hE) (gt'.hasGaussianMoment ha0) (gp'.hasGaussianMoment ha0) hX hA0
  have hin : ∀ w z, D.Inside t L (lab w) z → ‖z‖ ≤ 2 * (2 * L) := fun w z hz => (hz.norm_le h0 ht1 hcut).trans (by linarith)
  have key := HS ε hε Ω P lab hlab h A (fun j => pasteLp hE (drift ε (D.p t) (A j)) (drift ε p' (X j))) (fun j => (hh j).1) (fun j => rfl) hA0 (fun j => (hbd j).2) hinit
    fun j s hs i1 i2 => by
      have hr : t ^ 50 / 2 ≤ 1 := by have := pow_le_one₀ (n := 50) h0.le ht1; linarith
      have := segment_le (ε := ε) (p := D.p t) (p' := p') hE (hAX j) (I := fun w => D.Inside t L (lab w)) (r := t ^ 50 / 2) (h₀ := h₀) (G := |G|) hin (by positivity) hC (by positivity) hr b0
        (fun x hx => ?_) (abs_nonneg G) (fun hAn x hx => ?_) (fun B hAn hBn x y hx hy => ?_) hs.1 (hs.2.trans (hh j).2) hstep i1 i2
      · rwa [add_halves] at this
      · have hAn : ‖A j‖ ≤ 2 * (2 * L) := norm_Lp_le_of_ae (by positivity) (i1.mono fun w hw => hin w _ hw)
        exact (HG Ω P (A j) (hAn.trans (by nlinarith [abs_nonneg K])) x hx).trans (le_abs_self G)
      · -- the change of the law and of the target
        have hAe : ∀ᵐ w ∂P, ‖A j w‖ ≤ 2 * (2 * L) := i1.mono fun w hw => hin w _ hw
        have hXn : ‖X j‖ ≤ 1 + |K| * t ^ (-(1 / 2) : ℝ) := by
          have h1 := htail j univ MeasurableSet.univ
          rw [indicator_univ, probReal_univ, Real.one_rpow, mul_one] at h1
          have h2 : t ^ 400 + K * t ^ (-(1 / 2) : ℝ) ≤ 1 + |K| * t ^ (-(1 / 2) : ℝ) :=
            add_le_add (pow_le_one₀ h0.le ht1) (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith))
          rw [Lp.norm_def]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans (ENNReal.ofReal_le_ofReal h2))
        have h425 : P.real E ^ (1 / 4 : ℝ) ≤ t ^ 425 := by
          refine (Real.rpow_le_rpow measureReal_nonneg hPE (by norm_num)).trans_eq ?_
          rw [show t ^ 1700 = (t ^ 425) ^ (4 : ℝ) by rw [← Real.rpow_natCast t 425, ← Real.rpow_mul h0.le, ← Real.rpow_natCast]; norm_num, ← Real.rpow_mul (by positivity)]
          norm_num
        have hXE : eLpNorm (E.indicator (X j)) 2 P ≤ ENNReal.ofReal (t ^ 400 + |K| * t ^ 424) := by
          refine (htail j E hE).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
          have h1 : t ^ (-(1 / 2) : ℝ) * t ^ 425 ≤ t ^ 424 := by
            calc t ^ (-(1 / 2) : ℝ) * t ^ 425 = (t ^ (-(1 / 2) : ℝ) * t) * t ^ 424 := by ring
              _ ≤ _ := mul_le_of_le_one_left (by positivity) hut
          calc K * t ^ (-(1 / 2) : ℝ) * P.real E ^ (1 / 4 : ℝ) ≤ |K| * t ^ (-(1 / 2) : ℝ) * t ^ 425 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)) h425 (Real.rpow_nonneg measureReal_nonneg _) (by positivity)
            _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg K)
        have hdist := norm_sub_le_of_eq_off hE (hAX j) (a := 2 * (2 * L)) (b := t ^ 400 + |K| * t ^ 424) (θ := t ^ 850) (by positivity) (by positivity) (by positivity) hAe hXE
          (hPE.trans_eq (by rw [← pow_mul]))
        have h849 : 2 * (2 * L) * t ^ 850 ≤ 2 * t ^ 849 := by
          have h1 : 2 * L * t ≤ 1 := (mul_le_mul_of_nonneg_right hLt h0.le).trans hut
          have h2 : 0 ≤ t ^ 849 := by positivity
          calc 2 * (2 * L) * t ^ 850 = 2 * (2 * L * t) * t ^ 849 := by ring
            _ ≤ _ := by nlinarith
        have hpp : dist p' (D.p t) ≤ t ^ 400 + t ^ 30000 := (dist_triangle _ pt _).trans (add_le_add hp'.le hpt)
        refine ((HE Ω P (A j)).1 p' (X j) gp' ?_ x hx).trans ?_
        · nlinarith
        · have h3 := hroot (‖X j - A j‖ + dist p' (D.p t)) (by positivity) (by linarith)
          rwa [abs_of_nonneg hC] at h3
      · exact (HE Ω P (A j)).2 B (by nlinarith [abs_nonneg K]) x y hx hy
  refine ⟨hPE, fun k => le_trans ?_ hPE⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [key k, hAX k] with w a1 a2 hw
  by_contra hwE
  have a3 := (norm_blockOne_le_joinE (A k w) (D.S.x (lab w).1.1) (D.S'.x (lab w).1.2)).trans_lt a1.1
  rw [a2 hwE] at a3
  exact absurd hw (not_le.2 a3)

end SGF.EndText

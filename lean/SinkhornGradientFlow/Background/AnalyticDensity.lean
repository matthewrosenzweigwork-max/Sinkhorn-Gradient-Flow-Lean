module
public import SinkhornGradientFlow.Background.LogRatio

/-! # The second law has an analytic positive density

Support for Proposition 5.5 (manuscript, Section 5.4, line 6680). -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
theorem analyticOnNhd_exp_mul_norm_sq (c : ℝ) : AnalyticOnNhd ℝ (fun x : V => Real.exp (c * ‖x‖ ^ 2)) univ := by
  have h1 : AnalyticOnNhd ℝ (fun x : V => ‖x‖ ^ 2) univ := fun x _ => by
    have h2 : (fun x : V => ‖x‖ ^ 2) = fun x => innerSL ℝ x x := funext fun x => (real_inner_self_eq_norm_sq x).symm
    rw [h2]
    exact ((innerSL ℝ (E := V)).analyticAt_bilinear (x, x)).comp (f := fun x : V => (x, x)) (AnalyticAt.prod analyticAt_id analyticAt_id)
  exact fun x hx => (analyticAt_const.mul (h1 x hx)).rexp'

omit [MeasurableSpace V] [BorelSpace V] in
theorem analyticOnNhd_gauss : AnalyticOnNhd ℝ (gauss : V → ℝ) univ := by
  have h : (gauss : V → ℝ) = fun x => Real.exp (-(1 / 2) * ‖x‖ ^ 2) := funext fun x => by rw [gauss]; congr 1; ring
  rw [h]; exact analyticOnNhd_exp_mul_norm_sq _

omit [MeasurableSpace V] [BorelSpace V] in
theorem analyticOnNhd_siteSum {𝓛 : Submodule ℤ V} {N : ℕ} (S : Finset (Fin N × 𝓛)) (m : Fin N → ℝ)
    (z : Fin N × 𝓛 → V) (h : V → ℝ) : AnalyticOnNhd ℝ (siteSum S m z h) univ := fun y _ => by
  unfold siteSum
  refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
  exact (analyticOnNhd_gauss (y - z j) (mem_univ _)).comp (f := fun y => y - z j) (analyticAt_id.sub analyticAt_const)

/-- the image of a law with an analytic positive density under an invertible linear map -/
theorem hasAnalyticDensity_map_clm {T T' : V →L[ℝ] V} (h : ∀ x, T (T' x) = x) (h' : ∀ x, T' (T x) = x) {g : V → ℝ}
    (hg : AnalyticOnNhd ℝ g univ) (hpos : ∀ x, 0 < g x) :
    HasAnalyticDensity ((volume.withDensity fun w => ENNReal.ofReal (g w)).map T) := by
  obtain ⟨K, hK, h1⟩ := exists_volume_eq_map h
  have h2 : AnalyticOnNhd ℝ (fun x => K⁻¹ * g (T' x)) univ := fun x _ =>
    analyticAt_const.mul ((hg (T' x) (mem_univ _)).comp (T'.analyticAt x))
  refine ⟨_, h2, fun x => mul_pos (inv_pos.2 hK) (hpos _), ?_⟩
  rw [h1 _ h2.continuous.measurable]
  congr 2
  funext w
  rw [h', mul_inv_cancel_left₀ hK.ne']

namespace ArraySpec
variable {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} [DiscreteTopology 𝓛]
  [IsZLattice ℝ 𝓛] {D : ArraySpec V 𝓛 κ N}
  {a : ℝ} {X : Fin N × 𝓛 → V} (hD : D.OK) (hg : D.Good a) (hX : D.IsMotion a X) {ε : Coeff} {T T' : V →L[ℝ] V}
  (hT : ∀ z w, ⟪T z, T w⟫ = ε.1 * ⟪D.A z, w⟫)

include hD hg hX hT in
theorem pd_pos (w : V) : 0 < D.pd a X w := by
  have hcu := hD.cu_pos
  have h1 := (half_pos hcu).trans_le (hg.bounds X hX w).1.1
  have h2 := (half_pos hcu).trans_le (hg.bounds X hX (D.A w)).2.1
  have h3 := ρX_pos hD hg hX (D.A w)
  have h4 := ρt_pos hD hg hX hT (D.A w)
  have h5 := gaussConst_pos (V := V)
  have h6 := gauss_pos w
  unfold pd; positivity

include hD hg hX in
theorem analyticOnNhd_pd : AnalyticOnNhd ℝ (D.pd a X) univ := fun w _ => by
  have hA : AnalyticAt ℝ D.A w := D.A.analyticAt w
  have h1 := analyticOnNhd_gauss w (mem_univ _)
  have h2 : AnalyticAt ℝ (fun w => Real.exp (‖D.A w‖ ^ 2 / 2)) w := by
    have h := (analyticOnNhd_exp_mul_norm_sq (V := V) (1 / 2) (D.A w) (mem_univ _)).comp hA
    refine h.congr (.of_forall fun x => ?_)
    simp only [Function.comp]; congr 1; ring
  have h3 := (hg.smooth X hX).1 w (mem_univ _)
  have h4 := ((hg.smooth X hX).2 (D.A w) (mem_univ _)).comp hA
  have h5 : AnalyticAt ℝ (fun w => D.ρt a X (D.A w)) w :=
    (analyticOnNhd_siteSum _ _ _ _ (D.A w) (mem_univ _)).comp hA
  have h6 : AnalyticAt ℝ (fun w => D.ρX a X (D.A w)) w := by
    unfold ρX famρ
    exact (analyticOnNhd_siteSum _ _ _ _ (D.A w) (mem_univ _)).comp hA
  exact ((analyticAt_const.mul h1).mul h2).mul ((h3.mul h4).mul (h5.div h6 (ρX_pos hD hg hX _).ne'))

include hD hg hX hT in
/-- the second law has an analytic positive density -/
theorem hasAnalyticDensity_second (hTT : ∀ x, T (T' x) = x) (hTT' : ∀ x, T' (T x) = x) :
    HasAnalyticDensity ((volume.withDensity fun w => ENNReal.ofReal (D.pd a X w / D.Zn a X)).map T) :=
  hasAnalyticDensity_map_clm hTT hTT' (fun w hw => (analyticOnNhd_pd hD hg hX w hw).div analyticAt_const
    (Zn_pos hD hg hX).ne') fun w => div_pos (pd_pos hD hg hX hT w) (Zn_pos hD hg hX)
end ArraySpec
end SGF

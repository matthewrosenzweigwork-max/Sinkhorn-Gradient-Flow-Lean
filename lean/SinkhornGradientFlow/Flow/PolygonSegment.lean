module
public import SinkhornGradientFlow.Flow.PolygonPaste
import SinkhornGradientFlow.Flow.EndComparison

/-! # One segment of the auxiliary polygon, l. 18673–18695 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.EndText
open SGF.Polygon

/-- one segment of the auxiliary polygon, l. 18673–18695: `F_{p_t}(A_j)` on `E`, `F_{p'}(X_j)` outside -/
theorem segment_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ε : Coeff} {p p' : PTwo V} {E : Set Ω} (hE : MeasurableSet E)
    {A X : Lp V 2 P} (hAX : ∀ᵐ w ∂P, w ∉ E → A w = X w) {I : Ω → V → Prop} {L G C b r h₀ s : ℝ} (hI : ∀ w z, I w z → ‖z‖ ≤ L) (hL : 0 ≤ L) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hb : 0 ≤ b) (hG : ∀ x, ‖x‖ ≤ L → ‖velocity ε (lawOf A) p x‖ ≤ G) (hG0 : 0 ≤ G)
    (hlaw : ‖A‖ ≤ L → ∀ x, ‖x‖ ≤ L → ‖velocity ε (lawOf X) p' x - velocity ε (lawOf A) p x‖ ≤ r)
    (hseg : ∀ B : Lp V 2 P, ‖A‖ ≤ L → ‖B‖ ≤ L → ∀ x y, ‖x‖ ≤ L → ‖y‖ ≤ L → ‖velocity ε (lawOf A) p x - velocity ε (lawOf B) p y‖ ≤ C * ‖x - y‖ + C * b * √‖A - B‖)
    (hs : 0 ≤ s) (hsh : s ≤ h₀) (hstep : ∀ y, 0 ≤ y → y ≤ h₀ * (G + 1) → C * y + C * b * √y ≤ r)
    (i1 : ∀ᵐ w ∂P, I w (A w)) (i2 : ∀ᵐ w ∂P, I w (A w + s • pasteLp hE (drift ε p A) (drift ε p' X) w)) :
    ∀ᵐ w ∂P, ‖pasteLp hE (drift ε p A) (drift ε p' X) w - velocity ε (lawOf (A + s • pasteLp hE (drift ε p A) (drift ε p' X))) p (A w + s • pasteLp hE (drift ε p A) (drift ε p' X) w)‖ ≤ r + r := by
  set g := pasteLp hE (drift ε p A) (drift ε p' X) with hg
  have hAn : ‖A‖ ≤ L := norm_Lp_le_of_ae hL (i1.mono fun w hw => hI w _ hw)
  have eB : (A + s • g : Lp V 2 P) =ᵐ[P] fun w => A w + s • g w := by
    filter_upwards [Lp.coeFn_add A (s • g), Lp.coeFn_smul s g] with w a1 a2
    rw [a1, Pi.add_apply, a2, Pi.smul_apply]
  have hBn : ‖A + s • g‖ ≤ L := norm_Lp_le_of_ae hL (by filter_upwards [i2, eB] with w a1 a2; rw [a2]; exact hI w _ a1)
  -- the increment against the velocity at the node
  have hd : ∀ᵐ w ∂P, ‖g w - velocity ε (lawOf A) p (A w)‖ ≤ r := by
    filter_upwards [pasteLp_ae hE (drift ε p A) (drift ε p' X), coeFn_drift ε p A, coeFn_drift ε p' X, hAX, i1] with w a1 a2 a3 a4 a5
    by_cases hw : w ∈ E
    · rw [hg, a1.1 hw, a2, sub_self, norm_zero]; exact hr
    · rw [hg, a1.2 hw, a3, ← a4 hw]; exact hlaw hAn _ (hI w _ a5)
  have hgn : ∀ᵐ w ∂P, ‖g w‖ ≤ G + 1 := by
    filter_upwards [hd, i1] with w a1 a2
    calc ‖g w‖ = ‖velocity ε (lawOf A) p (A w) + (g w - velocity ε (lawOf A) p (A w))‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hG _ (hI w _ a2)) (a1.trans hr1))
  have hgL : ‖g‖ ≤ G + 1 := norm_Lp_le_of_ae (by linarith) hgn
  have hy : ‖A - (A + s • g)‖ ≤ h₀ * (G + 1) := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul hsh hgL (norm_nonneg _) (hs.trans hsh)
  filter_upwards [hd, hgn, i1, i2] with w a1 a2 a3 a4
  have h1 := hseg (A + s • g) hAn hBn (A w) (A w + s • g w) (hI w _ a3) (hI w _ a4)
  have h2 : ‖A w - (A w + s • g w)‖ ≤ h₀ * (G + 1) := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul hsh a2 (norm_nonneg _) (hs.trans hsh)
  have hm : max ‖A w - (A w + s • g w)‖ ‖A - (A + s • g)‖ ≤ h₀ * (G + 1) := max_le h2 hy
  have h3 := hstep _ ((norm_nonneg _).trans (le_max_left ‖A w - (A w + s • g w)‖ ‖A - (A + s • g)‖)) hm
  have h4 : C * ‖A w - (A w + s • g w)‖ + C * b * √‖A - (A + s • g)‖ ≤ r := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hC) ?_) h3
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) (mul_nonneg hC hb)
  calc _ = ‖(g w - velocity ε (lawOf A) p (A w)) + (velocity ε (lawOf A) p (A w) - velocity ε (lawOf (A + s • g)) p (A w + s • g w))‖ := by rw [sub_add_sub_cancel]
    _ ≤ r + r := (norm_add_le _ _).trans (add_le_add a1 (h1.trans h4))

end SGF.EndText

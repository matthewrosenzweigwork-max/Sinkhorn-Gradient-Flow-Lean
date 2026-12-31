module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Strict.Basin

/-! # Lemma 5.1, stability under forcing; manuscript l. 5501–5527 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem stability_under_forcing (ε : Coeff) {p : PTwo V} (hp : HasGaussianMoment p.meas) {n : ℕ}
    {z : Fin n → V} {a : Weights n} {κ : ℝ}
    (hs : IsStrictEquilibrium ε p z a.1 (discrete a z) κ) {hs' r : ℝ} (hh : 0 < hs')
    (hh2 : hs' < 2 / forceBound ε p a z) (hr : 0 < r) :
    ∃ b₀ c₀ : ℝ, 0 < b₀ ∧ 0 < c₀ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (grp : Ω → Fin n), Measurable grp → (∀ i, P (grp ⁻¹' {i}) = ENNReal.ofReal (a.1 i)) →
      ∀ (A : ℕ → Lp V 2 P) (f : ℕ → Ω → V) (h : ℕ → ℝ), (∀ k, 0 < h k ∧ h k ≤ hs') →
        (∀ k, ∀ᵐ w ∂P, ‖f k w‖ ≤ b₀) →
        (∀ k, A (k + 1) =ᵐ[P] fun w => A k w + h k • (velocity ε (lawOf (A k)) p (A k w) + f k w)) →
        (∀ᵐ w ∂P, ‖A 0 w - z (grp w)‖ ≤ c₀) →
        ∃ r' < r, ∀ k, ∀ᵐ w ∂P, ‖A k w - z (grp w)‖ ≤ r' := by
  obtain ⟨lam, hl, hG⟩ := id hp
  have hK := (integrable_iff_lintegral_ne_top lam).1 hG
  obtain ⟨δ, c, c₀, hδ, hc, hc₀, hsum, H⟩ := exists_basin hp hs hh hh2 hr hl
    (∫⁻ y, ENNReal.ofReal (Real.exp (lam * ‖y‖ ^ 2)) ∂p.meas).toNNReal
  refine ⟨δ, c₀, hδ, hc₀, fun Ω _ P _ grp hgrp hmass A f h hh' hf hA hA0 => ⟨r / 2 + r / 4, by linarith, fun k => ?_⟩⟩
  have hF : ∀ᵐ w ∂P, w ∈ {w | (∀ k, ‖f k w‖ ≤ δ) ∧
      (∀ k, A (k + 1) w = A k w + h k • (velocity ε (lawOf (A k)) p (A k w) + f k w)) ∧ ‖A 0 w - z (grp w)‖ ≤ c₀} := by
    filter_upwards [ae_all_iff.2 hf, ae_all_iff.2 hA, hA0] with w h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨C, hC⟩ := H Ω P (fun i => grp ⁻¹' {i}) (fun i => hgrp (measurableSet_singleton i))
    (fun i j hij => disjoint_left.2 fun w hi hj => hij (hi.symm.trans hj))
    (fun i => by rw [measureReal_def, hmass, ENNReal.toReal_ofReal (a.2.1 i)]; linarith)
    ε p (by simpa using hδ.le) (by simpa using hδ.le) (by rw [ENNReal.coe_toNNReal hK])
    (fun k => A k) (fun k => lawOf (A k)) f h _ δ (fun k => measurePreserving_lawOf (A k)) hh' hδ.le le_rfl hF
    (fun i w hw hi => by have := hw.2.2; rwa [show grp w = i from hi] at this)
    (fun i k w hw _ => ⟨hw.1 k, hw.2.1 k⟩)
  filter_upwards [hF] with w hw
  obtain ⟨h1, h2⟩ := hC k (grp w)
  have h3 := h2 w hw rfl
  have h4 : Real.exp (-c * time h k) ≤ 1 := by
    have : 0 ≤ time h k := Finset.sum_nonneg fun j _ => (hh' j).1.le
    exact Real.exp_le_one_iff.2 (by nlinarith)
  have h5 := mul_le_of_le_one_right hc₀.le h4
  refine (norm_sub_le_norm_sub_add_norm_sub _ (C k (grp w)) _).trans ?_
  linarith

end SGF

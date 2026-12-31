module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
public import SinkhornGradientFlow.DefsB.Rest2
public import SinkhornGradientFlow.DefsB.Rest3
public import SinkhornGradientFlow.DefsB.Rest4
import SinkhornGradientFlow.Slow.NoContact
import SinkhornGradientFlow.Slow.Setup
import SinkhornGradientFlow.Slow.Initial
import SinkhornGradientFlow.Slow.FirstContact

/-! # Proposition C.11 (`ng:prop:slow`, l. 17573–17582): confinement for the two arrays and the last coordinate -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem slow_confinement {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ}
    {S : SiteArray J e} {S' : SiteArray J e'} (H : IsCodePair v B η h S S') {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hθ : 0 < θ₀) (ht₁ : 0 < t₁) (hc₀ : 0 < c₀)
    {p₁ : ℝ → PTwo (Blk J e)} {r₁ : ℝ → Blk J e → ℝ} {p₂ : ℝ → PTwo (Blk J e')} {r₂ : ℝ → Blk J e' → ℝ}
    (h₁ : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁) (h₂ : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂)
    (hf₁ : IsFlat S t₁ p₁) (hf₂ : IsFlat S' t₁ p₂)
    {C c₁ : ℝ} {Ck' : ℕ → ℝ} (hc₁ : 0 < c₁)
    {p : ℝ → PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))} {r : ℝ → _ → ℝ}
    (hp : ∀ t ∈ Ioo 0 t₁, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' (p t) (r t)) :
    ∃ Cc : ℝ, ∀ Ccut ≥ Cc, ∃ t₀ > 0, ∀ t L : ℝ, 0 < t → t < t₀ → t < t₁ → L = Ccut * √(Real.log (1 / t)) →
      ∀ ε : Coeff, ε.1 = t⁻¹ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (lab : Ω → (Fin S.n × Fin S'.n) × ℝ), HasLaw lab (labelMeasure B S S') P →
      ∀ (T : ℝ) (X err : ℝ → Ω → Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e')) (q : ℝ → PTwo (Joint _ _)),
        Measurable (Function.uncurry X) → Measurable (Function.uncurry err) →
        (∀ u ∈ Ico 0 T, (q u).meas = P.map (X u) ∧ ∃ M : ℝ≥0, ∀ s ∈ Icc 0 u, eLpNorm (X s) ⊤ P ≤ M ∧ eLpNorm (err s) ⊤ P ≤ M) →
        (∀ᵐ w ∂P, ∀ u ∈ Ico 0 T,
          IntervalIntegrable (fun s => velocity ε (q s) (p t) (X s w) + err s w) volume 0 u ∧
          X u w = X 0 w + ∫ s in (0 : ℝ)..u, (velocity ε (q s) (p t) (X s w) + err s w)) →
        let ζ (u : ℝ) (w : Ω) := blocks (X u w) - joinE (S.x (lab w).1.1) (S'.x (lab w).1.2)
        let Inside (u : ℝ) : Prop := eLpNorm (ζ u) ⊤ P < ENNReal.ofReal (t ^ (17 / 4 : ℝ)) ∧
          eLpNorm (fun w => lastCoord (X u w)) ⊤ P < ENNReal.ofReal (2 * L)
        eLpNorm (ζ 0) ⊤ P + eLpNorm (fun w => lastCoord (X 0 w) - max (-L) (min (lab w).2 L)) ⊤ P ≤
          ENNReal.ofReal (t ^ 26) →
        (∀ u ∈ Ico 0 T, (∀ s ∈ Icc 0 u, Inside s) → eLpNorm (err u) ⊤ P ≤ ENNReal.ofReal (t ^ 50)) →
        ∀ u ∈ Ico 0 T, Inside u := by
  set D : SlowText.Data J e e' := SlowText.mkData H hδ hδ1 hθ ht₁ hc₀ h₁ h₂ hf₁ hf₂ hc₁ hp with hD
  obtain ⟨s, cs, hcs⟩ := D.exists_basis
  obtain ⟨Cc, nc⟩ := SlowText.Data.no_contact s hcs
  refine ⟨max Cc 1, fun Ccut hC => ?_⟩
  have C0 : 0 < Ccut := one_pos.trans_le ((le_max_right _ _).trans hC)
  obtain ⟨τ₁, τ10, nc⟩ := nc Ccut ((le_max_left _ _).trans hC)
  obtain ⟨τ₂, τ20, ib⟩ := SlowText.Data.initial_bounds s hcs C0
  obtain ⟨τ₃, τ30, τ31, cl⟩ := SlowText.cut_large C0 1
  refine ⟨min τ₁ (min τ₂ τ₃), lt_min τ10 (lt_min τ20 τ30), ?_⟩
  intro t L t0 tt tD hL ε hε Ω _ P _ lab hlab T X err q mX me hq heq ζ Inside start herr
  simp only [lt_min_iff] at tt
  obtain ⟨g1, g2, g3⟩ := tt
  have t1 := g3.trans_le τ31
  let Λ : D.Space := ⟨Ω, P, lab, hlab⟩
  have L1 : 1 ≤ D.L Ccut t := cl t ⟨t0, g3⟩
  have eL : L = D.L Ccut t := hL
  have mX0 : Measurable (X 0) := mX.comp measurable_prodMk_left
  have mH0 : Measurable fun w => lastCoord (X 0 w) := SlowText.continuous_lastCoord.measurable.comp mX0
  have mc : AEStronglyMeasurable (fun w => EndText.clip (D.L Ccut t) (Λ.lab w).2) Λ.P :=
    ((SlowText.measurable_clip _).comp_aemeasurable (measurable_snd.comp_aemeasurable Λ.law.aemeasurable)).aestronglyMeasurable
  have st1 : ∀ᵐ w ∂Λ.P, ‖blocks (X 0 w) - D.site (Λ.lab w).1‖ ≤ t ^ 26 :=
    SlowText.ae_le_of_top (Λ.aemeas_zeta mX0) (pow_nonneg t0.le _) (le_self_add.trans start)
  have st2 : ∀ᵐ w ∂Λ.P, |lastCoord (X 0 w) - EndText.clip (D.L Ccut t) (Λ.lab w).2| ≤ t ^ 26 := by
    rw [eL] at start
    exact SlowText.ae_le_of_top (mH0.aestronglyMeasurable.sub mc) (pow_nonneg t0.le _) ((le_add_of_nonneg_left (zero_le (a := eLpNorm (ζ 0) ⊤ P))).trans start)
  have small : t ^ 26 < t ^ (17 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_gt t0 t1 (by norm_num)
  have b26 : t ^ 26 < 1 := pow_lt_one₀ t0.le t1 (by norm_num)
  obtain ⟨i1, i2⟩ := ib t ⟨t0, g2⟩ tD Λ (fun w => lastCoord (X 0 w)) mH0 st2
  have sup0 : ∀ᵐ w ∂Λ.P, |lastCoord (X 0 w)| ≤ D.L Ccut t + t ^ 26 := st2.mono fun w hw => by
    have h1 := SlowText.abs_clip_le (zero_le_one.trans L1) (Λ.lab w).2
    have h2 := abs_add_le (lastCoord (X 0 w) - EndText.clip (D.L Ccut t) (Λ.lab w).2) (EndText.clip (D.L Ccut t) (Λ.lab w).2)
    rw [sub_add_cancel] at h2
    linarith
  have init : SlowText.Data.Region Λ s cs Ccut t (X 0) := by
    refine ⟨⟨SlowText.Data.top_lt (Λ.aemeas_zeta mX0) st1 small (Real.rpow_pos_of_pos t0 _),
      SlowText.Data.top_lt mH0.aestronglyMeasurable sup0 (by linarith) (by linarith)⟩, mH0, sup0.mono fun w hw => by linarith, i1.le, fun b => ?_⟩
    have h1 := i2 b
    have h2 : 0 ≤ cs * ∑ γ, b γ ^ 2 := mul_nonneg hcs.1.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have main := SlowText.Data.stays (D := D) (s := s) hcs.1 ⟨t0, tD⟩ L1 Λ hε mX me hq heq (st1.and st2) ?_ init fun T' R u hu => nc t ⟨t0, g1⟩ tD Λ T' R u hu
  · intro u hu
    have h := (main u hu).1
    rw [← eL] at h
    exact h
  · intro u hu reg
    refine SlowText.ae_le_of_top (me.comp measurable_prodMk_left).aestronglyMeasurable (pow_nonneg t0.le _) (herr u hu fun r hr => ?_)
    have h := (reg r hr).1
    rw [← eL] at h
    exact h

end SGF

module
public import SinkhornGradientFlow.DefsB.Rest4

/-! # The statements of Lemma C.10 and Proposition C.11 as propositions

They are the hypotheses of the `_of` lemmas of the assembly of Proposition 7.1, until both results are proved. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat
noncomputable section
namespace SGF.EndText

/-- the statement of Lemma C.10 (`SGF.startup`) -/
def StartupText : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] {B θ₀ K c₀ K₀ t₁ : ℝ} (hB : 0 < B) (hB1 : 1 < B ^ 2) (hB2 : B ^ 2 < 1.05)
      (hθ : 0 ≤ θ₀) (hc₀ : 0 < c₀) (ht₁ : 0 < t₁) {p : ℝ → PTwo (EuclideanSpace ℝ (ι ⊕ Unit))}
      {r : ℝ → EuclideanSpace ℝ (ι ⊕ Unit) → ℝ} (hp : ∀ t ∈ Ioo 0 t₁, IsStartTarget B θ₀ c₀ K₀ t (p t) (r t)),
      ∃ C t₀ α₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < α₀ ∧ ∀ t, 0 < t → t < t₀ → t < t₁ → ∀ α, 0 < α → α < α₀ →
        ∀ W : PTwo (EuclideanSpace ℝ ι), W.meas.support.Finite → ∫ w, w ∂W.meas = 0 →
          (∀ w ∈ W.meas.support, ‖w‖ ≤ K) → ∀ δ > 0,
          ∃ (p' : PTwo (EuclideanSpace ℝ (ι ⊕ Unit))) (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
            (m : ℝ → EuclideanSpace ℝ ι),
            let r' : EuclideanSpace ℝ (ι ⊕ Unit) → ℝ := fun z => r t z + ⟪A (firstPart z), m (lastPart z / B)⟫
            HasDensity p'.meas (fun z => r' z * splitDensity B z) ∧ AnalyticOnNhd ℝ r' univ ∧ (∀ z, 0 < r' z) ∧
            (∀ x, m (-x) = m x) ∧ Integrable m (gaussianReal 0 1) ∧ ∫ x, m x ∂gaussianReal 0 1 = 0 ∧
            p'.meas.map firstPart = (p t).meas.map firstPart ∧ p'.meas.map lastPart = (p t).meas.map lastPart ∧
            covarianceBilin p'.meas = covarianceBilin (p t).meas ∧
            (∀ k ≤ 2, ∀ z, ‖iteratedFDeriv ℝ k (fun z => Real.log (r' z / r t z)) z‖ < δ) ∧
            HessianGE 0.91 (fun z => -Real.log (r' z * splitDensity B z)) ∧
            ∀ ε : Coeff, ε.1 = t⁻¹ → ∀ goal : PTwo (EuclideanSpace ℝ (ι ⊕ Unit)),
              goal.meas = (W.meas.prod (lineGaussian B)).map (fun w => withLast (α • w.1) w.2) →
              ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsFlow (fun _ => ε) p' q →
                (q 0).meas = (stdGaussian (EuclideanSpace ℝ (ι ⊕ Unit))).map (fun z => σ • z) →
                ∃ T ≥ 0, dist (q T) goal ≤ C * α ^ (1.4 : ℝ) ∧
                  ∀ u ∈ Icc 0 T, √(∫ z, ‖firstPart z‖ ^ 2 ∂(q u).meas) ≤ C * α ^ (0.95 : ℝ)

/-- the statement of Proposition C.11 (`SGF.slow_confinement`) -/
def SlowConfinementText : Prop :=
  ∀ {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ}
      {S : SiteArray J e} {S' : SiteArray J e'} (H : IsCodePair v B η h S S') {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
      (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hθ : 0 < θ₀) (ht₁ : 0 < t₁) (hc₀ : 0 < c₀)
      {p₁ : ℝ → PTwo (Blk J e)} {r₁ : ℝ → Blk J e → ℝ} {p₂ : ℝ → PTwo (Blk J e')} {r₂ : ℝ → Blk J e' → ℝ}
      (h₁ : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁) (h₂ : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂)
      (hf₁ : IsFlat S t₁ p₁) (hf₂ : IsFlat S' t₁ p₂)
      {C c₁ : ℝ} {Ck' : ℕ → ℝ} (hc₁ : 0 < c₁)
      {p : ℝ → PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))} {r : ℝ → _ → ℝ}
      (hp : ∀ t ∈ Ioo 0 t₁, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' (p t) (r t)),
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
          ∀ u ∈ Ico 0 T, Inside u

end SGF.EndText

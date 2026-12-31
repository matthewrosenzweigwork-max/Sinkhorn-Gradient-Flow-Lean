module

public import SinkhornGradientFlow.Slow.Gram
public import SinkhornGradientFlow.Slow.Targets
import SinkhornGradientFlow.Independent.FastLaws

/-! # Proposition C.11: the data of the lemmas from the hypotheses of the proposition (l. 17548–17572) -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText

/-- the law of a site array as an element of `PTwo` -/
theorem exists_site_law {J e : ℕ} [NeZero J] {S : SiteArray J e} {v : ZMod J → E (J - 1)} {η : ℝ} (h : S.IsCode v η) : ∃ q : PTwo (Blk J e), q.meas = S.law :=
  ⟨_, Fast.qU_site h⟩

/-- the data of the lemmas -/
def mkData {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ}
    {S : SiteArray J e} {S' : SiteArray J e'} (H : IsCodePair v B η h S S') {δ θ₀ t₁ c₀ : ℝ} {Ck : ℕ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hθ : 0 < θ₀) (ht₁ : 0 < t₁) (hc₀ : 0 < c₀)
    {p₁ : ℝ → PTwo (Blk J e)} {r₁ : ℝ → Blk J e → ℝ} {p₂ : ℝ → PTwo (Blk J e')} {r₂ : ℝ → Blk J e' → ℝ}
    (h₁ : IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁) (h₂ : IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂)
    (hf₁ : IsFlat S t₁ p₁) (hf₂ : IsFlat S' t₁ p₂)
    {C c₁ : ℝ} {Ck' : ℕ → ℝ} (hc₁ : 0 < c₁)
    {p : ℝ → PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))} {r : ℝ → _ → ℝ}
    (hp : ∀ t ∈ Ioo 0 t₁, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' (p t) (r t)) : Data J e e' where
  v := v
  B := B
  η := η
  h := h
  S := S
  S' := S'
  δ := δ
  θ₀ := θ₀
  t₁ := t₁
  c₀ := c₀
  Ck := Ck
  p₁ := p₁
  r₁ := r₁
  p₂ := p₂
  r₂ := r₂
  C := C
  c₁ := c₁
  Ck' := Ck'
  p := p
  r := r
  q₁ := (exists_site_law H.code).choose
  q₂ := (exists_site_law H.code').choose
  pair := H
  delta_pos := hδ
  delta_le := hδ1
  theta_pos := hθ
  time_pos := ht₁
  c₀_pos := hc₀
  c₁_pos := hc₁
  block₁ := h₁
  block₂ := h₂
  flat₁ := hf₁
  flat₂ := hf₂
  target := hp
  source₁ := (exists_site_law H.code).choose_spec
  source₂ := (exists_site_law H.code').choose_spec

/-- the basis and the lower bound for the Gram matrices exist for all data -/
theorem Data.exists_basis {J e e' : ℕ} [NeZero J] (D : Data J e e') : ∃ (s : D.Selection) (cs : ℝ), IsGramBound s cs := by
  obtain ⟨s⟩ := selection_exists (D := D)
  exact ⟨s, gram_lower s⟩

end SGF.SlowText

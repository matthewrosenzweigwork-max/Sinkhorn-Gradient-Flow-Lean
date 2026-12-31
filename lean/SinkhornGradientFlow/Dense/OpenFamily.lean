module
public import SinkhornGradientFlow.Dense.Class
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Generic.FailBall

/-! # The sets `𝒪_r`

Manuscript, l. 7637–7663. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {m L lam : ℝ}

/-- a larger distance bound -/
theorem FailsOnBall.mono {J : Set Coeff} {r r' a : ℝ} {B : Set (PTwo V)} {φ : V → ℝ} {hs C : ℝ} {p : PTwo V} (h : FailsOnBall J r a B φ hs C p) (hr : r ≤ r') :
    FailsOnBall J r' a B φ hs C p := fun q₀ hq => ⟨(h q₀ hq).1.trans_le hr, (h q₀ hq).2⟩

/-- **l. 7637–7663**: the balls of the definition of `𝒪_r`, and `𝒪_r` is relatively open and contains every target with a strict pair -/
theorem exists_open_family [Nontrivial V] (hm : 0 < m) (hmL : m < L) {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) :
    ∃ ρ ρ' : PTwo V → PTwo V → ℝ, (∀ ps s, IsStrictPair ε m L (r / 3) ps s → 0 < ρ ps s ∧ ρ ps s < r / 3 ∧ 0 < ρ' ps s ∧ ρ' ps s < r / 3 ∧
      IsGoodBall (Metric.ball s (ρ' ps s)) ∧ ∃ (φ : V → ℝ) (hs C : ℝ) (J : Set Coeff), IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
        ∀ p ∈ Metric.ball ps (ρ ps s) ∩ targetClass ⊤ m L, FailsOnBall J r (1 - η) (Metric.ball s (ρ' ps s)) φ hs C p) ∧
      ∃ O : Set (PTwo V), O = {p ∈ targetClass ⊤ m L | ∃ ps s, IsStrictPair ε m L (r / 3) ps s ∧ dist p ps < ρ ps s} ∧
        (∃ G, IsOpen G ∧ O = targetClass ⊤ m L ∩ G) ∧ ∀ ps s, IsStrictPair ε m L (r / 3) ps s → ps ∈ O := by
  have h1 : ∀ ps s : PTwo V, IsStrictPair ε m L (r / 3) ps s → ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r / 3 ∧ 0 < r₂ ∧ r₂ < r / 3 ∧ IsGoodBall (Metric.ball s r₂) ∧
      ∃ (φ : V → ℝ) (hs C : ℝ) (J : Set Coeff), IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧ IsOpen J ∧ ε ∈ J ∧
        ∀ p ∈ Metric.ball ps r₁ ∩ targetClass ⊤ m L, FailsOnBall J r (1 - η) (Metric.ball s r₂) φ hs C p := fun ps s ⟨h1, h2, h3⟩ => by
    obtain ⟨r₁, r₂, φ, hs, C, J, hr₁, hr₁', hr₂, hr₂', hB, hφ, hhs, hC, hJ, hεJ, H⟩ := exists_fail_ball ε hm hmL h1 h2 (ρ := r / 6) (by positivity) hη hη2
    exact ⟨r₁, r₂, hr₁, by linarith, hr₂, by linarith, hB, φ, hs, C, J, hφ, hhs, hC, hJ, hεJ, fun p hp => FailsOnBall.mono (H p hp) (by linarith)⟩
  choose! ρ ρ' h2 using h1
  refine ⟨ρ, ρ', h2, _, rfl, ⟨⋃ (x : PTwo V × PTwo V) (_ : IsStrictPair ε m L (r / 3) x.1 x.2), Metric.ball x.1 (ρ x.1 x.2), ?_, ?_⟩, fun ps s h => ?_⟩
  · exact isOpen_iUnion fun x => isOpen_iUnion fun _ => Metric.isOpen_ball
  · ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, Metric.mem_ball, exists_prop, Prod.exists]
  · exact ⟨h.1, ps, s, h, by rw [dist_self]; exact (h2 ps s h).1⟩

end SGF.Dense

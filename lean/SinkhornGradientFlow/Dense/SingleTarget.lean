module
public import SinkhornGradientFlow.DefsB.Thms
import SinkhornGradientFlow.Strip.OneTarget
import SinkhornGradientFlow.Dense.Approx
import SinkhornGradientFlow.Dense.OpenFamily

/-! # One analytic target with failure at every scale

Manuscript, l. 7684–7691 and 7925–7929: the last clause of Theorem 2.7. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Dense

/-- failure for a set of coefficients and a gap is failure for smaller sets and gaps, and for larger radii -/
theorem FailsOnBall.mono_all {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {J J' : Set Coeff} {r r' a a' : ℝ} {B : Set (PTwo V)} {φ : V → ℝ} {hs C : ℝ} {p : PTwo V} (h : FailsOnBall J r a B φ hs C p) (hJ : J' ⊆ J) (hr : r ≤ r') (ha : a' ≤ a) :
    FailsOnBall J' r' a' B φ hs C p := fun q₀ hq => by
  obtain ⟨h1, h2, h3⟩ := h q₀ hq
  refine ⟨h1.trans_le hr, fun ε hε q hf h0 t ht => ha.trans (h2 ε (hJ hε) q hf h0 t ht), fun Ω _ P _ ξ ζ hs' N₀ hN₀ => (measure_mono fun w hw => ?_).trans (h3 Ω P ξ ζ hs' N₀ hN₀)⟩
  exact fun hw' => hw fun N M _ _ hN hM ε hε h' hh k => ha.trans (hw' N M hN hM ε (hJ hε) h' hh k)

/-- **the last clause of Theorem 2.7**, with gap `3/4` as in the text -/
theorem exists_single_target : ∃ D : ℝ → ℝ → ℕ, (∀ a A, 1 ≤ D a A) ∧ ∀ (d : ℕ) (ε : Coeff) (m L : ℝ), 0 < m → m < L →
    (ExplicitRange d (ε.1 * m) ∨ (D (ε.1 * m) (ε.1 * L) ≤ d ∧ ε.1 * m < 1 / √2)) →
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧ ∀ r > 0, ∃ (B : Set (PTwo (E d))) (φ : E d → ℝ) (hs C : ℝ), IsGoodBall B ∧ IsCutoff φ ∧ 0 < hs ∧ 0 < C ∧
      FailsOnBall {ε} r (3 / 4) B φ hs C p := by
  obtain ⟨D, hD1, hD⟩ := exists_parameters
  refine ⟨D, hD1, fun d ε m L hm hmL hr => ?_⟩
  obtain ⟨hd, lam, α, h1, h2, h3, h4, h5, 𝓛, i1, i2, M, n₀, J, h6, h7⟩ := hD d ε m L hm hmL hr
  have : NeZero d := ⟨hd⟩
  have : Nontrivial (E d) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    infer_instance
  choose ρ ρ' g1 O hO g2 g3 using fun j : ℕ => exists_open_family (V := E d) (ε := ε) hm hmL (r := 1 / ((j : ℝ) + 1)) (by positivity) (η := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨p, hp, hpa, hpO⟩ := Strip.single_target hm h1 h2 h3 h4 h5 𝓛 h6 h7 g2 (r := fun j => 1 / ((j : ℝ) + 1) / 3) (fun j => by positivity) fun j p s a1 a2 a3 => g3 j p s ⟨a1, a2, a3⟩
  refine ⟨p, hp, hpa, fun r hr => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  have b1 := mem_iInter.1 hpO j
  rw [hO j] at b1
  obtain ⟨-, ps, s, b2, b3⟩ := b1
  obtain ⟨-, -, -, -, b4, φ, hs, C, J', b5, b6, b7, -, b8, b9⟩ := g1 j ps s b2
  exact ⟨_, φ, hs, C, b4, b5, b6, b7, FailsOnBall.mono_all (b9 p ⟨b3, hp⟩) (singleton_subset_iff.2 b8) hj.le (by norm_num)⟩

end SGF.Dense

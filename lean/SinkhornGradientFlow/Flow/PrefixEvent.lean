module
public import SinkhornGradientFlow.Defs.Particles
import SinkhornGradientFlow.Flow.PositionsContinuous
import SinkhornGradientFlow.Flow.Empirical

/-! # The event of the uniform estimate for all sample sizes is measurable

Manuscript, lines 5750–5757 and 5925–5929, (eq:uniform-prefix). `prefixEvent` is the event in the display, `transferEvent` the event of the Theorem 5.2 (`strict_transfer`), which also contains the groups of particles. Both are sets of pairs of sample sequences.

The manuscript restricts to countable dense sets of coefficients and steps. Here each condition with fixed coefficient, steps and iteration is a closed
condition on the samples, by continuity in the positions, so the intersection over all of them is closed; only the intersections over the two
sample sizes and the finite union over the groups remain. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
noncomputable section
namespace SGF.StepText
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the event of (eq:uniform-prefix): `∫ φ d(q_k^{N,M} - p) ≥ 1 - η` for all coefficients within `δ` of `εs`, all sample sizes `N, M ≥ N₀`, all steps in
`(0, hs]` and all iterations -/
def prefixEvent (φ : V → ℝ) (p : PTwo V) (εs : Coeff) (δ hs η : ℝ) (N₀ : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {s | ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k,
    1 - η ≤ gap φ (iterate ε (empirical fun j : Fin M => s.2 j) h (empirical fun i : Fin N => s.1 i) k) p}

/-- the event of Theorem 5.2 as proved here: the same estimate, and for every `N` a set of at least `(1 - η) N` particles in `n` groups that contract
exponentially, with the same groups for all other parameters -/
def transferEvent (φ : V → ℝ) (p : PTwo V) (εs : Coeff) (δ hs η : ℝ) (N₀ n : ℕ) (c C : ℝ) : Set ((ℕ → V) × (ℕ → V)) :=
  {s | ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∃ (S : Finset (Fin N)) (grp : Fin N → Fin n),
    (1 - η) * N ≤ S.card ∧ ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ → ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k,
      1 - η ≤ gap φ (iterate ε (empirical fun j : Fin M => s.2 j) h (empirical fun i : Fin N => s.1 i) k) p ∧
      ∀ i ∈ S, ∀ j ∈ S, grp i = grp j →
        dist (particles ε (empirical fun l : Fin M => s.2 l) h (fun l : Fin N => s.1 l) k i)
          (particles ε (empirical fun l : Fin M => s.2 l) h (fun l : Fin N => s.1 l) k j) ≤ C * Real.exp (-c * time h k)}

/-- the positions as functions of the two sample sequences -/
theorem continuous_positions (ε : Coeff) (h : ℕ → ℝ) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) :
    Continuous fun s : (ℕ → V) × (ℕ → V) => particles ε (empirical fun j : Fin M => s.2 j) h (fun i : Fin N => s.1 i) k :=
  (StartText.continuous_particles ε N M k).comp
    (f := fun s : (ℕ → V) × (ℕ → V) => (h, (fun i : Fin N => s.1 i), fun j : Fin M => s.2 j)) (by fun_prop)

theorem continuous_gap_samples {φ : V → ℝ} (hφ : Continuous φ) (p : PTwo V) (ε : Coeff) (h : ℕ → ℝ) (N M : ℕ) [NeZero N] [NeZero M] (k : ℕ) :
    Continuous fun s : (ℕ → V) × (ℕ → V) => gap φ (iterate ε (empirical fun j : Fin M => s.2 j) h (empirical fun i : Fin N => s.1 i) k) p := by
  simp only [iterate_empirical]
  exact (StartText.continuous_gap_empirical hφ p N).comp (continuous_positions ε h N M k)

theorem measurableSet_prefixEvent {φ : V → ℝ} (hφ : Continuous φ) (p : PTwo V) (εs : Coeff) (δ hs η : ℝ) (N₀ : ℕ) :
    MeasurableSet (prefixEvent φ p εs δ hs η N₀) := by
  simp only [prefixEvent, ofPred_forall]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun M =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => IsClosed.measurableSet ?_
  exact isClosed_iInter fun ε => isClosed_iInter fun _ => isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_iInter fun k =>
    isClosed_le continuous_const (continuous_gap_samples hφ p ε h N M k)

theorem measurableSet_transferEvent {φ : V → ℝ} (hφ : Continuous φ) (p : PTwo V) (εs : Coeff) (δ hs η : ℝ) (N₀ n : ℕ) (c C : ℝ) :
    MeasurableSet (transferEvent φ p εs δ hs η N₀ n c C) := by
  simp only [transferEvent, ofPred_forall, ofPred_exists, ofPred_and]
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun grp =>
    (MeasurableSet.const _).inter (MeasurableSet.iInter fun M => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => IsClosed.measurableSet ?_)
  refine isClosed_iInter fun ε => isClosed_iInter fun _ => isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_iInter fun k =>
    (isClosed_le continuous_const (continuous_gap_samples hφ p ε h N M k)).inter ?_
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (((continuous_apply i).comp (continuous_positions ε h N M k)).dist ((continuous_apply j).comp (continuous_positions ε h N M k))) continuous_const

/-- **l. 5925–5929**: the event of (eq:uniform-prefix), and the event of Theorem 5.2 as proved here, are measurable: as sets of sample sequences, for measurable
samples, and up to null sets for the samples of `IsSampling`, whose variables are measurable almost everywhere only -/
theorem uniform_prefix_measurable {φ : V → ℝ} (hφ : IsCutoff φ) (p : PTwo V) (εs : Coeff) (δ hs η : ℝ) (N₀ n : ℕ) (c C : ℝ) :
    MeasurableSet (prefixEvent φ p εs δ hs η N₀) ∧ MeasurableSet (transferEvent φ p εs δ hs η N₀ n c C) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (ξ ζ : ℕ → Ω → V),
      let E₁ : Set Ω := {w | ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k, 1 - η ≤ gap φ (particleLaw ε h ξ ζ N M k w) p}
      let E₂ : Set Ω := {w | ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∃ (S : Finset (Fin N)) (grp : Fin N → Fin n),
        (1 - η) * N ≤ S.card ∧ ∀ (M : ℕ) [NeZero M], N₀ ≤ M → ∀ ε : Coeff, |ε.1 - εs.1| < δ →
        ∀ h : ℕ → ℝ, (∀ j, 0 < h j ∧ h j ≤ hs) → ∀ k,
          1 - η ≤ gap φ (particleLaw ε h ξ ζ N M k w) p ∧
          ∀ i ∈ S, ∀ j ∈ S, grp i = grp j →
            dist (particles ε (empirical fun l : Fin M => ζ l w) h (fun l : Fin N => ξ l w) k i)
              (particles ε (empirical fun l : Fin M => ζ l w) h (fun l : Fin N => ξ l w) k j) ≤
              C * Real.exp (-c * time h k)}
      ((∀ i, Measurable (ξ i)) → (∀ i, Measurable (ζ i)) → MeasurableSet E₁ ∧ MeasurableSet E₂) ∧
      ∀ (P : Measure Ω) (q₀ : PTwo V), IsSampling P q₀ p ξ ζ → NullMeasurableSet E₁ P ∧ NullMeasurableSet E₂ P := by
  have cφ : Continuous φ := by
    obtain ⟨K, hK⟩ := hφ.2.1
    exact hK.continuous
  have m1 := measurableSet_prefixEvent cφ p εs δ hs η N₀
  have m2 := measurableSet_transferEvent cφ p εs δ hs η N₀ n c C
  refine ⟨m1, m2, fun Ω _ ξ ζ => ?_⟩
  intro E₁ E₂
  -- both events are preimages under the map to the two sample sequences
  have e1 : E₁ = (fun w => (fun i => ξ i w, fun i => ζ i w)) ⁻¹' prefixEvent φ p εs δ hs η N₀ := rfl
  have e2 : E₂ = (fun w => (fun i => ξ i w, fun i => ζ i w)) ⁻¹' transferEvent φ p εs δ hs η N₀ n c C := rfl
  rw [e1, e2]
  constructor
  · intro hξ hζ
    have m : Measurable fun w => ((fun i => ξ i w : ℕ → V), (fun i => ζ i w : ℕ → V)) := (Measurable.of_eval hξ).prodMk (Measurable.of_eval hζ)
    exact ⟨m m1, m m2⟩
  · intro P q₀ h
    have m : AEMeasurable (fun w => ((fun i => ξ i w : ℕ → V), (fun i => ζ i w : ℕ → V))) P :=
      (AEMeasurable.of_eval fun i => (h.hasLaw_init i).aemeasurable).prodMk (AEMeasurable.of_eval fun i => (h.hasLaw_target i).aemeasurable)
    exact ⟨m.nullMeasurableSet_preimage m1, m.nullMeasurableSet_preimage m2⟩

end SGF.StepText

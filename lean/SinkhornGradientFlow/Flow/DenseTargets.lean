module
public import SinkhornGradientFlow.Flow.PotentialSpace
public import SinkhornGradientFlow.Flow.MeshSeparates
import SinkhornGradientFlow.Flow.SeparatedApproxScale
import SinkhornGradientFlow.Dense.Perturb
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic

/-! # Dense `G_δ` sets of potentials with separated flows

Manuscript, l. 10358–10395: Baire's theorem in the spaces of normalized potentials. For every sequence of coefficients tending to zero the potentials
whose target has the lower bound for infinitely many members of the sequence form a dense `G_δ`, in the local `C^k` topology with the factor `c₀/√k`,
where `c₀` depends on `d` and `L/m` only, and in the local `C^∞` topology with any factor that tends to zero. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF

/-- **Baire's theorem in the space of potentials**, l. 10362–10377 -/
theorem NormPot.dense_gdelta {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {K : ℕ∞}
    (hK : 2 ≤ K) (hm : 0 < m) {G : ℕ → Set (PTwo V)} (hG : ∀ j, IsOpen (G j))
    (hd : ∀ U : V → ℝ, IsClassOf K m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → (k : ℕ∞) ≤ K → ∀ N : ℕ, ∃ j ≥ N, ∃ (p : PTwo V) (U' : V → ℝ),
      IsClassOf K m L U' ∧ HasPotential p U' ∧ Near R δ k U' U ∧ p ∈ G j) :
    IsGδ {U : NormPot V K m L | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, p ∈ G j} ∧
      Dense {U : NormPot V K m L | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, p ∈ G j} := by
  choose law hlaw using fun U : NormPot V K m L => U.exists_law hK hm
  have hc := NormPot.continuous_law hK hm hlaw
  let O : ℕ → Set (NormPot V K m L) := fun N => ⋃ j, ⋃ (_ : N ≤ j), law ⁻¹' G j
  have hO : ∀ N, IsOpen (O N) := fun N => isOpen_iUnion fun j => isOpen_iUnion fun _ => (hG j).preimage hc
  have e : {U : NormPot V K m L | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, p ∈ G j} = ⋂ N, O N := by
    ext U
    simp only [mem_ofPred_eq, mem_iInter, O, mem_iUnion, mem_preimage, exists_prop]
    refine ⟨?_, fun h => ⟨law U, hlaw U, h⟩⟩
    rintro ⟨p, hp, h⟩
    rwa [(hlaw U).unique hp]
  rw [e]
  refine ⟨.iInter_of_isOpen hO, ?_⟩
  have := NormPot.isCompletelyMetrizableSpace (V := V) (m := m) (L := L) hK
  refine dense_iInter_of_isOpen_nat hO fun N => NormPot.dense_of_near fun U R δ k hδ hk => ?_
  obtain ⟨j, hj, p, U', h1, h2, h3, h4⟩ := hd U.1 U.2.1 (max R 0) (δ / 2) k (by positivity) hk N
  have cU' : ContDiff ℝ K U' := h1.1
  have hn : IsClassOf K m L fun x => U' x + -U' 0 := by
    have h2 : ContDiff ℝ 2 U' := cU'.of_le (by exact WithTop.coe_le_coe.2 hK)
    have e : ∀ x v : V, iteratedFDeriv ℝ 2 (fun y => U' y + -U' 0) x ![v, v] = iteratedFDeriv ℝ 2 U' x ![v, v] := fun x v => by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, show fderiv ℝ (fun y => U' y + -U' 0) = fderiv ℝ U' from funext fun y => fderiv_add_const _]
    exact ⟨cU'.add contDiff_const, fun x v => (h1.2.1 x v).trans_eq (e x v).symm, fun x v => (e x v).trans_le (h1.2.2 x v)⟩
  let U₁ : NormPot V K m L := ⟨fun x => U' x + -U' 0, hn, add_neg_cancel _⟩
  refine ⟨U₁, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, ?_⟩⟩, ?_⟩
  · have e1 : law U₁ = p := (hlaw U₁).unique (HasPotential.add_const h2 _)
    change law U₁ ∈ G j
    rw [e1]; exact h4
  · have := near_normalize (cU'.of_le (by exact WithTop.coe_le_coe.2 hk)) (le_max_right _ _) U.2.2 h3
    exact this.mono (le_max_left _ _) (by linarith) le_rfl

variable {d : ℕ}

/-- the normalized potentials whose target has the lower bound `r j` for infinitely many coefficients of the sequence, l. 10378–10380 -/
def separatedPots (K : ℕ∞) (m L : ℝ) (ε : ℕ → Coeff) (r : ℕ → ℝ) : Set (NormPot (E d) K m L) :=
  {U | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, IsSeparated (ε j) m L (r j) p}

/-- **the dense `G_δ` sets**, l. 10358–10395, both topologies, with one constant for the first -/
theorem dense_separatedPots (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c₀ > 0, ∀ m L : ℝ, 0 < m → L / m = Λ → ∀ ε : ℕ → Coeff, Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
    (∀ k : ℕ, 2 ≤ k → IsGδ (separatedPots (d := d) k m L ε fun j => c₀ / √k * sharpRate m (ε j).1) ∧
      Dense (separatedPots (d := d) k m L ε fun j => c₀ / √k * sharpRate m (ε j).1)) ∧
    ∀ om : ℝ → ℝ, Tendsto om (𝓝[>] 0) (𝓝 0) → IsGδ (separatedPots (d := d) ⊤ m L ε fun j => om (ε j).1 * sharpRate m (ε j).1) ∧
      Dense (separatedPots (d := d) ⊤ m L ε fun j => om (ε j).1 * sharpRate m (ε j).1) := by
  obtain ⟨c₀, hc₀, H⟩ := separated_approx hd hΛ
  refine ⟨c₀, hc₀, fun m L hm hL ε hε => ?_⟩
  have hε' : Tendsto (fun j => (ε j).1) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hε, .of_forall fun j => (ε j).2⟩
  refine ⟨fun k hk => ?_, fun om hom => ?_⟩
  · refine NormPot.dense_gdelta (by exact_mod_cast hk) hm (fun j => isOpen_isSeparated (ε j) m L _) fun U hU R δ i hδ hi N => ?_
    obtain ⟨j, h1, h2⟩ := ((hε'.eventually (H m L hm hL k U hU R δ k hδ hk le_rfl)).and (eventually_ge_atTop N)).exists
    obtain ⟨p, U', g1, g2, g3, -, g5⟩ := h1 (ε j) rfl
    exact ⟨j, h2, p, U', IsClass.classOf g1 k, g2, g3.mono le_rfl le_rfl (by exact_mod_cast hi), g5⟩
  · refine NormPot.dense_gdelta le_top hm (fun j => isOpen_isSeparated (ε j) m L _) fun U hU R δ i hδ hi N => ?_
    have hk : 2 ≤ max i 2 := le_max_right _ _
    have h3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), om e ≤ c₀ / √(max i 2 : ℕ) := hom.eventually (Iic_mem_nhds (by positivity))
    obtain ⟨j, ⟨h1, h4⟩, h2⟩ := ((hε'.eventually ((H m L hm hL ⊤ U hU R δ (max i 2) hδ hk le_top).and h3)).and (eventually_ge_atTop N)).exists
    obtain ⟨p, U', g1, g2, g3, -, g5⟩ := h1 (ε j) rfl
    exact ⟨j, h2, p, U', IsClass.classOf g1 ⊤, g2, g3.mono le_rfl le_rfl (le_max_left _ _), g5.mono (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))⟩

/-- the spaces of potentials are not empty -/
theorem nonempty_normPot {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m L : ℝ} (h : m ≤ L) (K : ℕ∞) : Nonempty (NormPot V K m L) := by
  have h1 : ∀ x v : V, iteratedFDeriv ℝ 2 (fun x : V => m * ‖x‖ ^ 2 / 2) x ![v, v] = m * ‖v‖ ^ 2 := fun x v => hessian_quadratic x v
  exact ⟨fun x => m * ‖x‖ ^ 2 / 2, ⟨contDiff_quadratic.of_le (by exact WithTop.coe_le_coe.2 le_top), fun x v => (h1 x v).ge, fun x v => (h1 x v).trans_le (by gcongr)⟩, by simp⟩

/-- one target serves infinitely many members of the sequence -/
theorem exists_target_of_dense {K : ℕ∞} (hK : 2 ≤ K) {m L : ℝ} (hmL : m ≤ L) {ε : ℕ → Coeff} {r : ℕ → ℝ} (h : Dense (separatedPots (d := d) K m L ε r)) :
    ∃ p ∈ targetClass (V := E d) K m L, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, ∃ B : Set (PTwo (E d)), IsGoodBall B ∧
      ∀ q, IsFlow (fun _ => ε (σ j)) p q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t → r (σ j) ≤ W1 (q t) p := by
  have := nonempty_normPot (V := E d) hmL K
  obtain ⟨U, p, hp, hU⟩ := h.nonempty
  obtain ⟨σ, hσ, h1⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hU)
  have cU : ContDiff ℝ K U.1 := U.2.1.1
  refine ⟨p, ⟨U.1, cU, U.2.1.2.1, U.2.1.2.2, hp⟩, σ, hσ, fun j => ?_⟩
  obtain ⟨B, 𝒰, φ, g1, -, g3, -, -, g6⟩ := h1 j
  exact ⟨B, g1, fun q hq hq0 t ht => (g6 p ⟨g3, U.1, U.contDiff_two hK, U.2.1.2.1, U.2.1.2.2, hp⟩ q hq hq0 t ht).1.trans
    (g6 p ⟨g3, U.1, U.contDiff_two hK, U.2.1.2.1, U.2.1.2.2, hp⟩ q hq hq0 t ht).2⟩

end SGF

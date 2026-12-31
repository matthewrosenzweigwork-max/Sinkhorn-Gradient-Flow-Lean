module
public import SinkhornGradientFlow.Background.ArrayScale
public import SinkhornGradientFlow.Background.ResidualBound

/-! # The heat integral of the retained sites

Support for Proposition 5.5 (manuscript, Section 5.4, "The finite array" and "Truncation of the self factor", from line
6480). The finite sum over the retained sites is the periodic array restricted to these sites. As the scale `a` tends to
zero it agrees with a band-limited part of the periodic array up to an exponentially small error, well inside the ball. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {𝓛 : Submodule ℤ V} {κ : Type} [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ ℤ 𝓛) {N : ℕ}

/-- the heat integral of `h` times a finite array of sites `z` with masses `m` -/
def siteSum (S : Finset (Fin N × 𝓛)) (m : Fin N → ℝ) (z : Fin N × 𝓛 → V) (h : V → ℝ) (y : V) : ℝ :=
  ∑ j ∈ S, m j.1 * h (z j) * gauss (y - z j)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- the mass of a site with cubature weight `t` at scale `a` -/
def siteMass (𝓛 : Submodule ℤ V) (a t : ℝ) : ℝ := latticeMass 𝓛 a * t

/-- the sites of the periodic array that are retained -/
def retainedSet (n : ℕ) (a R : ℝ) (w : Fin N → V) : Set ((Fin N × (κ → Fin (2 * n))) × 𝓛) :=
  {p | p.2 = 0 ∧ (p.1.1, cellPt b n p.1.2) ∈ retained b n a R w}

variable [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛]

include b in
omit [DecidableEq κ] [MeasurableSpace V] [BorelSpace V] in
theorem finrank_eq_card :
    Module.finrank ℝ V = Fintype.card κ := by
  rw [← ZLattice.rank ℝ 𝓛, Module.finrank_eq_card_basis b]

include b in
omit [DecidableEq κ] in
theorem latticeMass_mul_nodeShare {n : ℕ} (hn : 0 < n) (a : ℝ) (om : Fin N → ℝ) (p : Fin N × (κ → Fin (2 * n))) :
    latticeMass 𝓛 (2 * n * a) * nodeShare n om p = siteMass 𝓛 a (om p.1) := by
  have h : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
  rw [latticeMass, siteMass, latticeMass, nodeShare, finrank_eq_card b]
  have : 2 * (n : ℝ) * a / √(2 * π) = ((2 * n : ℕ) : ℝ) * (a / √(2 * π)) := by push_cast; ring
  rw [this, mul_pow]; field_simp

theorem gconv_retained {n : ℕ} (hn : 0 < n) {a R : ℝ} (w : Fin N → V) (X : Fin N × 𝓛 → V) (om : Fin N → ℝ)
    (u : V → ℝ) (y : V) :
    gconv Measure.count (arraySite 𝓛 (2 * n * a) (nodePos b n a w X)) ((retainedSet b n a R w).indicator
      (arrayWeight 𝓛 (2 * n * a) (nodeShare n om) (nodePos b n a w X) u)) y =
    siteSum (retained b n a R w) (fun i => siteMass 𝓛 a (om i)) (nodeSite a w X) u y := by
  classical
  set f : (Fin N × (κ → Fin (2 * n))) × 𝓛 → ℝ := fun p =>
    gauss (y - arraySite 𝓛 (2 * n * a) (nodePos b n a w X) p) * (retainedSet b n a R w).indicator
      (arrayWeight 𝓛 (2 * n * a) (nodeShare n om) (nodePos b n a w X) u) p with hf
  have h0 : ∀ p ∉ (Finset.univ ×ˢ {0} : Finset ((Fin N × (κ → Fin (2 * n))) × 𝓛)), f p = 0 := by
    intro p hp
    have h1 : p ∉ retainedSet b n a R w := fun h => hp (Finset.mem_product.2 ⟨Finset.mem_univ _, by simpa using h.1⟩)
    simp only [hf]; rw [indicator_of_notMem h1, mul_zero]
  have hs : Summable f := summable_of_ne_finset_zero h0
  rw [gconv, integral_count_eq_tsum hs.norm, tsum_eq_sum h0, Finset.sum_product, siteSum, retained, Finset.sum_filter,
    Finset.sum_image]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_singleton]
    have hp : arraySite 𝓛 (2 * n * a) (nodePos b n a w X) (p, 0) = nodeSite a w X (p.1, cellPt b n p.2) := by
      rw [arraySite, ZeroMemClass.coe_zero, smul_zero, add_zero, nodePos, nodeSite]
    have hr : ((p, (0 : 𝓛)) ∈ retainedSet b n a R w) ↔ ‖a • (w p.1 + (cellPt b n p.2 : V))‖ ≤ R := by
      simp only [retainedSet, mem_ofPred_eq, true_and, retained, Finset.mem_filter, Finset.mem_image, Finset.mem_univ]
      exact and_iff_right ⟨p, rfl⟩
    simp only [hf]
    split_ifs with h
    · rw [indicator_of_mem (hr.2 h), hp, arrayWeight, latticeMass_mul_nodeShare b hn, hp]; ring
    · rw [indicator_of_notMem fun h' => h (hr.1 h'), mul_zero]
  · intro p _ q _ h
    have h1 := congrArg Prod.fst h
    have h2 := cellPt_injective b n (congrArg Prod.snd h)
    exact Prod.ext h1 h2

/-- the retained sum is bounded below by a single site -/
theorem siteSum_ge {S : Finset (Fin N × 𝓛)} {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i) {z : Fin N × 𝓛 → V} {h : V → ℝ} {cu : ℝ}
    (hcu : 0 < cu) (hh : ∀ w, cu ≤ h w) {y : V} {j : Fin N × 𝓛} (hj : j ∈ S) {d : ℝ} (hd : ‖z j - y‖ ≤ d) :
    m j.1 * cu * Real.exp (-(d ^ 2 / 2)) ≤ siteSum S m z h y := by
  have h3 : ∀ i ∈ S, 0 ≤ m i.1 * h (z i) * gauss (y - z i) := fun i _ =>
    mul_nonneg (mul_nonneg (hm _) (hcu.le.trans (hh _))) (gauss_pos _).le
  refine le_trans ?_ (Finset.single_le_sum h3 hj)
  have h4 : Real.exp (-(d ^ 2 / 2)) ≤ gauss (y - z j) := by
    rw [gauss_sub_comm, gauss, Real.exp_le_exp]
    have : ‖z j - y‖ ^ 2 ≤ d ^ 2 := by gcongr
    linarith
  have := hm j.1
  gcongr
  · exact mul_nonneg this (hcu.le.trans (hh _))
  · exact hh _

theorem contDiff_siteSum {S : Finset (Fin N × 𝓛)} {m : Fin N → ℝ} {z : Fin N × 𝓛 → V} {h : V → ℝ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (siteSum S m z h) := by
  unfold siteSum
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_gauss.comp (contDiff_id.sub contDiff_const))
end SGF

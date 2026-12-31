module
public import SinkhornGradientFlow.Flow.MollifyClass
public import SinkhornGradientFlow.Dense.Approx
import SinkhornGradientFlow.Flow.LawContinuity
import SinkhornGradientFlow.Flow.Empirical
import SinkhornGradientFlow.Functional.Moments
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # The spaces of normalized potentials

Manuscript, l. 10313–10321 and 10362–10383: the potentials `U` with `U(0) = 0` and `m ≤ D²U ≤ L`, with the local `C^K` topology, `2 ≤ K ≤ ∞`,
that is local uniform convergence of the derivatives through order `K`. The space is completely metrizable and the law is a continuous function of the
potential. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {K : ℕ∞}

/-- derivatives through order `K`, as continuous functions -/
abbrev JetOf (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ℕ∞) := ∀ i : {i : ℕ // (i : ℕ∞) ≤ K}, C(V, V [×i.1]→L[ℝ] ℝ)

/-- **the normalized potentials of class `C^K`**, l. 10313–10318 -/
def NormPot (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ℕ∞) (m L : ℝ) : Type := {U : V → ℝ // IsClassOf K m L U ∧ U 0 = 0}

/-- the derivatives of a normalized potential -/
def NormPot.jet (U : NormPot V K m L) : JetOf V K := fun i => ⟨iteratedFDeriv ℝ i U.1, U.2.1.1.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.2 i.2)⟩

/-- the local `C^K` topology -/
instance : TopologicalSpace (NormPot V K m L) := .induced NormPot.jet inferInstance

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem NormPot.isInducing_jet : IsInducing (NormPot.jet : NormPot V K m L → JetOf V K) := ⟨rfl⟩

theorem tendsto_jetOf_iff {ι : Type*} {l : Filter ι} {F : ι → JetOf V K} {G : JetOf V K} :
    Tendsto F l (𝓝 G) ↔ ∀ i, TendstoLocallyUniformly (fun j => ⇑(F j i)) (G i) l := by
  rw [tendsto_pi_nhds]
  exact forall_congr' fun i => ContinuousMap.tendsto_iff_tendstoLocallyUniformly

/-- convergence in the space of potentials is local uniform convergence of all derivatives through order `K` -/
theorem NormPot.tendsto_iff {ι : Type*} {l : Filter ι} {Uj : ι → NormPot V K m L} {U : NormPot V K m L} :
    Tendsto Uj l (𝓝 U) ↔ ∀ i : ℕ, (i : ℕ∞) ≤ K → TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ i (Uj j).1) (iteratedFDeriv ℝ i U.1) l := by
  rw [NormPot.isInducing_jet.tendsto_nhds_iff, tendsto_jetOf_iff]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩

/-- a limit of derivatives of `C^K` functions consists of the derivatives of a `C^K` function -/
theorem exists_of_tendsto_jetOf {ι : Type*} {l : Filter ι} [l.NeBot] {Uj : ι → V → ℝ} (hU : ∀ j, ContDiff ℝ K (Uj j)) {F : ∀ i : ℕ, V → V [×i]→L[ℝ] ℝ}
    (hF : ∀ i : ℕ, (i : ℕ∞) ≤ K → Continuous (F i))
    (h : ∀ i : ℕ, (i : ℕ∞) ≤ K → TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ i (Uj j)) (F i) l) :
    ContDiff ℝ K (fun x => (F 0 x).curry0) ∧ ∀ i : ℕ, (i : ℕ∞) ≤ K → iteratedFDeriv ℝ i (fun x => (F 0 x).curry0) = F i := by
  have h2 : HasFTaylorSeriesUpTo K (fun x => (F 0 x).curry0) fun x i => F i x := by
    refine ⟨fun x => rfl, fun i hi x => ?_, fun i hi => hF i (WithTop.coe_le_coe.1 hi)⟩
    have hi0 : (i : ℕ∞) < K := WithTop.coe_lt_coe.1 hi
    have hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ K := by push_cast; exact Order.add_one_le_of_lt hi0
    have h3 : TendstoLocallyUniformly (fun j x => (iteratedFDeriv ℝ (i + 1) (Uj j) x).curryLeft) (fun x => (F (i + 1) x).curryLeft) l :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V) ℝ).isometry.uniformContinuous.comp_tendstoLocallyUniformly (h (i + 1) hi1)
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := l) (f := fun j => iteratedFDeriv ℝ i (Uj j)) isOpen_univ
      (tendstoLocallyUniformlyOn_univ.2 h3) (fun j y _ => ?_) (fun y _ => TendstoLocallyUniformly.tendsto_at (h i hi0.le) y) (mem_univ x)
    exact ((hU j).ftaylorSeries).fderiv i hi y
  exact ⟨h2.contDiff, fun i hi => funext fun x => (h2.eq_iteratedFDeriv (by exact WithTop.coe_le_coe.2 hi) x).symm⟩

theorem NormPot.jet_injective : Function.Injective (NormPot.jet : NormPot V K m L → JetOf V K) := fun U U' h => Subtype.ext (funext fun x => by
  have h1 := congrArg (fun F : JetOf V K => (F ⟨0, by simp⟩ x).curry0) h
  exact h1)

/-- **l. 10318–10319**: the space of potentials is closed in the space of all functions -/
theorem NormPot.isClosed_range_jet (hK : 2 ≤ K) : IsClosed (range (NormPot.jet : NormPot V K m L → JetOf V K)) := by
  refine IsSeqClosed.isClosed fun F G hF hG => ?_
  choose Uj hUj using hF
  have h1 : ∀ i : ℕ, ∀ hi : (i : ℕ∞) ≤ K, TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ i (Uj j).1) (G ⟨i, hi⟩) atTop := fun i hi => by
    have := tendsto_jetOf_iff.1 hG ⟨i, hi⟩
    simp only [← hUj] at this
    exact this
  let G' : ∀ i : ℕ, V → V [×i]→L[ℝ] ℝ := fun i => if hi : (i : ℕ∞) ≤ K then G ⟨i, hi⟩ else 0
  have hG' : ∀ i : ℕ, ∀ hi : (i : ℕ∞) ≤ K, G' i = G ⟨i, hi⟩ := fun i hi => by simp only [G', hi, dite_true]
  obtain ⟨c1, c2⟩ := exists_of_tendsto_jetOf (fun j => (Uj j).2.1.1) (F := G') (fun i hi => by rw [hG' i hi]; exact (G ⟨i, hi⟩).continuous)
    fun i hi => by rw [hG' i hi]; exact h1 i hi
  set U : V → ℝ := fun x => (G' 0 x).curry0
  have h2 : ∀ x v : V, Tendsto (fun j => iteratedFDeriv ℝ 2 (Uj j).1 x ![v, v]) atTop (𝓝 (iteratedFDeriv ℝ 2 U x ![v, v])) := fun x v => by
    rw [c2 2 hK, hG' 2 hK]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V) ℝ ![v, v]).continuous.tendsto _).comp (TendstoLocallyUniformly.tendsto_at (h1 2 hK) x)
  have h0 : Tendsto (fun j => (Uj j).1 0) atTop (𝓝 (U 0)) := by
    have h3 := TendstoLocallyUniformly.tendsto_at (h1 0 (by simp)) (0 : V)
    have h4 := ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto _).comp h3
    have e : U 0 = continuousMultilinearCurryFin0 ℝ V ℝ (G ⟨0, by simp⟩ 0) := by
      change (G' 0 0).curry0 = _
      rw [hG' 0 (by simp)]; rfl
    rw [e]; exact h4
  refine ⟨⟨U, ⟨c1, fun x v => ge_of_tendsto' (h2 x v) fun j => (Uj j).2.1.2.1 x v, fun x v => le_of_tendsto' (h2 x v) fun j => (Uj j).2.1.2.2 x v⟩, ?_⟩, ?_⟩
  · exact tendsto_nhds_unique h0 (by simp only [(Uj _).2.2]; exact tendsto_const_nhds)
  · exact funext fun i => ContinuousMap.ext fun x => by
      change iteratedFDeriv ℝ i.1 U x = G i x
      rw [c2 i.1 i.2, hG' i.1 i.2]

/-- the space of normalized potentials is completely metrizable, l. 10318–10319 -/
theorem NormPot.isCompletelyMetrizableSpace (hK : 2 ≤ K) : TopologicalSpace.IsCompletelyMetrizableSpace (NormPot V K m L) :=
  have : ∀ i : {i : ℕ // (i : ℕ∞) ≤ K}, TopologicalSpace.IsCompletelyMetrizableSpace C(V, V [×i.1]→L[ℝ] ℝ) := fun i =>
    TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable (X := C(V, V [×i.1]→L[ℝ] ℝ))
  Topology.IsClosedEmbedding.IsCompletelyMetrizableSpace ⟨⟨NormPot.isInducing_jet, NormPot.jet_injective⟩, NormPot.isClosed_range_jet hK⟩

/-- potentials approximated on every ball through every order lie in the closure -/
theorem NormPot.dense_of_near {S : Set (NormPot V K m L)}
    (h : ∀ (U : NormPot V K m L) (R δ : ℝ) (k : ℕ), 0 < δ → (k : ℕ∞) ≤ K → ∃ U' ∈ S, Near R δ k U'.1 U.1) : Dense S := fun U => by
  let k : ℕ → ℕ := fun n => (min (n : ℕ∞) K).toNat
  have hk : ∀ n, ((k n : ℕ) : ℕ∞) = min (n : ℕ∞) K := fun n => ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _))
  choose U' h1 h2 using fun n : ℕ => h U n (1 / ((n : ℝ) + 1)) (k n) (by positivity) (by rw [hk]; exact min_le_right _ _)
  refine mem_closure_of_tendsto (b := atTop) (f := U') (NormPot.tendsto_iff.2 fun i hi => ?_) (.of_forall h1)
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro C hC
  obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  have t1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [t1.eventually (gt_mem_nhds he), tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B), eventually_ge_atTop i] with n hn hn2 hn3 x hx
  have hik : i ≤ k n := by
    have : (i : ℕ∞) ≤ k n := by rw [hk]; exact le_min (by exact_mod_cast hn3) hi
    exact_mod_cast this
  rw [dist_comm, dist_eq_norm]
  exact (h2 n i hik x ((hB x hx).trans hn2)).trans_lt hn

theorem HasPotential.unique {p p' : PTwo V} {U : V → ℝ} (h : HasPotential p U) (h' : HasPotential p' U) : p = p' :=
  PTwo.ext_meas (by rw [show p.meas = _ from h, show p'.meas = _ from h'])

theorem NormPot.contDiff_two (hK : 2 ≤ K) (U : NormPot V K m L) : ContDiff ℝ 2 U.1 := U.2.1.1.of_le (by exact WithTop.coe_le_coe.2 hK)

theorem NormPot.exists_law (hK : 2 ≤ K) (hm : 0 < m) (U : NormPot V K m L) : ∃ p : PTwo V, HasPotential p U.1 := by
  obtain ⟨-, h1, h2, -⟩ := target_moments hm (U.contDiff_two hK) U.2.1.2.1
  exact ⟨WassersteinSpace.mk ⟨_, h1⟩ h2, PTwo.meas_mk _ _⟩

/-- **l. 10319–10321**: the law is a continuous function of the potential -/
theorem NormPot.continuous_law (hK : 2 ≤ K) (hm : 0 < m) {law : NormPot V K m L → PTwo V} (hlaw : ∀ U, HasPotential (law U) U.1) : Continuous law := by
  have := NormPot.isCompletelyMetrizableSpace (V := V) (m := m) (L := L) hK
  refine continuous_iff_seqContinuous.2 fun F G hF => ?_
  refine tendsto_law_of_local hm (fun j => (F j).contDiff_two hK) (fun j => (F j).2.1.2.1) (G.contDiff_two hK).continuous ?_ (fun j => hlaw (F j)) (hlaw G)
  exact (continuousMultilinearCurryFin0 ℝ V ℝ).isometry.uniformContinuous.comp_tendstoLocallyUniformly (NormPot.tendsto_iff.1 hF 0 (by simp))

/-- subtracting the value at zero at most doubles the error, l. 10351–10353 -/
theorem near_normalize {R δ : ℝ} {k : ℕ} {U U' : V → ℝ} (cU : ContDiff ℝ k U') (hR : 0 ≤ R) (h0 : U 0 = 0) (h : Near R δ k U' U) :
    Near R (2 * δ) k (fun x => U' x + -U' 0) U := fun i hi x hx => by
  have h1 := h i hi x hx
  have h2 : ‖U' 0‖ ≤ δ := by
    have h3 := h 0 (Nat.zero_le _) 0 (by simpa using hR)
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, h0, sub_zero] at h3
    exact h3
  have e1 : iteratedFDeriv ℝ i (fun x => U' x + -U' 0) x = iteratedFDeriv ℝ i U' x + iteratedFDeriv ℝ i (fun _ => -U' 0) x :=
    iteratedFDeriv_add_apply (cU.of_le (by exact_mod_cast hi)).contDiffAt contDiffAt_const
  have h4 : ‖iteratedFDeriv ℝ i (fun _ : V => -U' 0) x‖ ≤ δ := by
    rcases i with _ | i
    · rwa [norm_iteratedFDeriv_zero, norm_neg]
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]; simpa using (norm_nonneg _).trans h2
  rw [e1, add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

end SGF

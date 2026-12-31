module
public import SinkhornGradientFlow.Dense.Class
import SinkhornGradientFlow.Flow.Empirical
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-! # Baire's theorem in the curvature class

Manuscript, l. 7666–7682. The smooth functions with local convergence of all derivatives are realised in the countable product of the spaces
`C(V, V [×i]→L[ℝ] ℝ)`; the class is closed there, and the law is a continuous function of the potential. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Dense
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ}

/-- all derivatives of a function, as continuous functions -/
abbrev Jet (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] := ∀ i : ℕ, C(V, V [×i]→L[ℝ] ℝ)

/-- the derivatives of a smooth function -/
def jet {U : V → ℝ} (hU : ContDiff ℝ ∞ U) : Jet V := fun i => ⟨iteratedFDeriv ℝ i U, hU.continuous_iteratedFDeriv (by exact_mod_cast le_top)⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem jet_apply {U : V → ℝ} (hU : ContDiff ℝ ∞ U) (i : ℕ) (x : V) : jet hU i x = iteratedFDeriv ℝ i U x := rfl

theorem tendsto_jet_iff {ι : Type*} {l : Filter ι} {F : ι → Jet V} {G : Jet V} :
    Tendsto F l (𝓝 G) ↔ ∀ i, TendstoLocallyUniformly (fun j => ⇑(F j i)) (G i) l := by
  rw [tendsto_pi_nhds]
  exact forall_congr' fun i => ContinuousMap.tendsto_iff_tendstoLocallyUniformly

/-- a limit of derivatives of smooth functions consists of the derivatives of a smooth function -/
theorem exists_of_tendsto_jet {ι : Type*} {l : Filter ι} [l.NeBot] {Uj : ι → V → ℝ} (hU : ∀ j, ContDiff ℝ ∞ (Uj j)) {F : Jet V}
    (h : Tendsto (fun j => jet (hU j)) l (𝓝 F)) : ∃ (U : V → ℝ) (hU' : ContDiff ℝ ∞ U), F = jet hU' := by
  have h1 := tendsto_jet_iff.1 h
  have h2 : HasFTaylorSeriesUpTo ∞ (fun x => (F 0 x).curry0) fun x i => F i x := by
    refine ⟨fun x => rfl, fun i _ x => ?_, fun i _ => (F i).continuous⟩
    have h3 : TendstoLocallyUniformly (fun j x => (iteratedFDeriv ℝ (i + 1) (Uj j) x).curryLeft) (fun x => (F (i + 1) x).curryLeft) l :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V) ℝ).isometry.uniformContinuous.comp_tendstoLocallyUniformly (h1 (i + 1))
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := l) (f := fun j => iteratedFDeriv ℝ i (Uj j)) isOpen_univ
      (tendstoLocallyUniformlyOn_univ.2 h3) (fun j y _ => ?_) (fun y _ => TendstoLocallyUniformly.tendsto_at (h1 i) y) (mem_univ x)
    exact ((hU j).ftaylorSeries).fderiv i (by exact_mod_cast WithTop.coe_lt_top i) y
  have h4 : ContDiff ℝ ∞ fun x => (F 0 x).curry0 := h2.contDiff
  refine ⟨_, h4, funext fun i => ContinuousMap.ext fun x => ?_⟩
  exact h2.eq_iteratedFDeriv (by exact_mod_cast le_top) x

theorem tendsto_zero_of_jet {ι : Type*} {l : Filter ι} {Uj : ι → V → ℝ} {U : V → ℝ} (h : TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ 0 (Uj j)) (iteratedFDeriv ℝ 0 U) l) :
    TendstoLocallyUniformly Uj U l :=
  (continuousMultilinearCurryFin0 ℝ V ℝ).isometry.uniformContinuous.comp_tendstoLocallyUniformly h

/-- **l. 7667–7674**: the class is closed, and the smooth functions are complete for local convergence of all derivatives -/
theorem class_closed : (∀ (Uj : ℕ → V → ℝ) (U : V → ℝ), (∀ j, IsClass m L (Uj j)) → ContDiff ℝ ∞ U →
      (∀ i : ℕ, TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ i (Uj j)) (iteratedFDeriv ℝ i U) atTop) → IsClass m L U) ∧
    ∀ Uj : ℕ → V → ℝ, (∀ j, ContDiff ℝ ∞ (Uj j)) → (∀ (i : ℕ) (R δ : ℝ), 0 < δ → ∃ n, ∀ j ≥ n, ∀ j' ≥ n, Near R δ i (Uj j) (Uj j')) →
      ∃ U, ContDiff ℝ ∞ U ∧ ∀ i : ℕ, TendstoLocallyUniformly (fun j => iteratedFDeriv ℝ i (Uj j)) (iteratedFDeriv ℝ i U) atTop := by
  refine ⟨fun Uj U hj hU h => ?_, fun Uj hU h => ?_⟩
  · have h1 : ∀ x v : V, Tendsto (fun j => iteratedFDeriv ℝ 2 (Uj j) x ![v, v]) atTop (𝓝 (iteratedFDeriv ℝ 2 U x ![v, v])) := fun x v =>
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V) ℝ ![v, v]).continuous.tendsto _).comp (TendstoLocallyUniformly.tendsto_at (h 2) x)
    exact ⟨hU, fun x v => ge_of_tendsto' (h1 x v) fun j => (hj j).2.1 x v, fun x v => le_of_tendsto' (h1 x v) fun j => (hj j).2.2 x v⟩
  · have h1 : CauchySeq fun j => jet (hU j) := by
      refine (cauchy_pi_iff _).2 fun i => ?_
      refine cauchySeq_iff.2 fun X hX => ?_
      obtain ⟨K, S, hK, hS, hKS⟩ := (ContinuousMap.mem_compactConvergence_entourage_iff X).1 hX
      obtain ⟨e, he, heS⟩ := Metric.mem_uniformity_dist.1 hS
      obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
      obtain ⟨n, hn⟩ := h i B (e / 2) (half_pos he)
      refine ⟨n, fun j hj j' hj' => hKS fun x hx => heS ?_⟩
      rw [dist_eq_norm]
      exact (hn j hj j' hj' i le_rfl x (hB x hx)).trans_lt (half_lt_self he)
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete h1
    obtain ⟨U, hU', rfl⟩ := exists_of_tendsto_jet hU hF
    exact ⟨U, hU', tendsto_jet_iff.1 hF⟩

/-- the class as a set of derivatives -/
def classJet (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m L : ℝ) : Set (Jet V) :=
  {F | ∃ (U : V → ℝ) (hU : IsClass m L U), F = jet hU.1}

theorem isClosed_classJet : IsClosed (classJet V m L) := by
  refine IsSeqClosed.isClosed fun F G hF hG => ?_
  choose Uj hj hFj using hF
  have h1 : Tendsto (fun j => jet (hj j).1) atTop (𝓝 G) := by simpa only [← hFj] using hG
  obtain ⟨U, hU, rfl⟩ := exists_of_tendsto_jet _ h1
  exact ⟨U, class_closed.1 Uj U hj hU (tendsto_jet_iff.1 h1), rfl⟩

instance : BaireSpace (classJet V m L) := by
  have : CompleteSpace (classJet V m L) := (isClosed_classJet (V := V) (m := m) (L := L)).completeSpace_coe
  let _ := UniformSpace.pseudoMetricSpace (classJet V m L)
  infer_instance

theorem near_of_nhds {U : V → ℝ} (hU : ContDiff ℝ ∞ U) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ F in 𝓝 (jet hU), ∀ i ≤ k, ∀ x, ‖x‖ ≤ R → ‖F i x - iteratedFDeriv ℝ i U x‖ ≤ δ := by
  have h1 : ∀ᶠ F in 𝓝 (jet hU), ∀ i ∈ Iic k, ∀ x ∈ Metric.closedBall (0 : V) R, dist (jet hU i x) (F i x) < δ := by
    refine (eventually_all_finite (finite_Iic k)).2 fun i _ => ?_
    have h2 := tendsto_jet_iff.1 (tendsto_id (x := 𝓝 (jet hU))) i
    exact Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0 : V) R)).1
      (h2.tendstoLocallyUniformlyOn (s := Metric.closedBall 0 R))) δ hδ
  filter_upwards [h1] with F hF i hi x hx
  have := hF i hi x (mem_closedBall_zero_iff.2 hx)
  rw [dist_comm, dist_eq_norm] at this
  exact this.le

theorem tendsto_of_near {U : V → ℝ} (hU : ContDiff ℝ ∞ U) {U' : ℕ → V → ℝ} (hU' : ∀ n, ContDiff ℝ ∞ (U' n)) (h : ∀ n : ℕ, Near n (1 / ((n : ℝ) + 1)) n (U' n) U) :
    Tendsto (fun n => jet (hU' n)) atTop (𝓝 (jet hU)) := by
  refine tendsto_jet_iff.2 fun i => ?_
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  have t1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [t1.eventually (gt_mem_nhds he), tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B), eventually_ge_atTop i] with n hn hn2 hn3 x hx
  rw [dist_comm, dist_eq_norm]
  exact (h n i hn3 x ((hB x hx).trans hn2)).trans_lt hn

/-- **l. 7666–7682**: Baire's theorem in the class of potentials; both closures of the display -/
theorem baire_closures (hm : 0 < m) {O : ℕ → Set (PTwo V)} (hO : ∀ j, ∃ G, IsOpen G ∧ O j = targetClass ⊤ m L ∩ G)
    (hd : ∀ j, ∀ U : V → ℝ, IsClass m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → ∃ p ∈ O j, ∃ U', IsClass m L U' ∧ HasPotential p U' ∧ Near R δ k U' U) :
    (∀ U : V → ℝ, IsClass m L U → ∀ (R δ : ℝ) (k : ℕ), 0 < δ → ∃ p ∈ ⋂ j, O j, ∃ U', IsClass m L U' ∧ HasPotential p U' ∧ Near R δ k U' U) ∧
      targetClass ⊤ m L ⊆ closure (⋂ j, O j) := by
  -- the law of a potential
  choose pot hpot using fun F : classJet V m L => F.2
  choose hpc hpj using hpot
  choose law hlaw using fun F : classJet V m L => (hpc F).exists_law hm
  have huniq : ∀ {U : V → ℝ} (hU : IsClass m L U) {p : PTwo V}, HasPotential p U → law ⟨jet hU.1, U, hU, rfl⟩ = p := fun {U} hU {p} hp => by
    have e : jet hU.1 = jet (hpc ⟨jet hU.1, U, hU, rfl⟩).1 := hpj ⟨jet hU.1, U, hU, rfl⟩
    have e2 : U = pot ⟨jet hU.1, U, hU, rfl⟩ := funext fun x => by
      have := congrArg (fun F : Jet V => (F 0 x).curry0) e
      simpa [jet_apply] using this
    refine PTwo.ext_meas ?_
    rw [show p.meas = _ from hp, show (law ⟨jet hU.1, U, hU, rfl⟩).meas = _ from hlaw _, ← e2]
  have hcont : Continuous law := by
    refine continuous_iff_seqContinuous.2 fun F G hF => ?_
    have h1 : Tendsto (fun j => jet (hpc (F j)).1) atTop (𝓝 (jet (hpc G).1)) := by
      have := (continuous_subtypeVal.tendsto G).comp hF
      rw [hpj G] at this
      exact this.congr fun j => hpj (F j)
    exact (tendsto_of_local hm (fun j => hpc (F j)) (hpc G) (tendsto_zero_of_jet (tendsto_jet_iff.1 h1 0)) (fun j => hlaw (F j)) (hlaw G)).2
  choose G hG hOG using hO
  have hmem : ∀ F, law F ∈ targetClass ⊤ m L := fun F => (hpc F).mem (hlaw F)
  have hdense : Dense (⋂ j, law ⁻¹' G j) := by
    refine dense_iInter_of_isOpen_nat (fun j => (hG j).preimage hcont) fun j F => ?_
    choose p hp U' h1 h2 h3 using fun n : ℕ => hd j _ (hpc F) n (1 / ((n : ℝ) + 1)) n (by positivity)
    have h4 : Tendsto (fun n => (⟨jet (h1 n).1, U' n, h1 n, rfl⟩ : classJet V m L)) atTop (𝓝 F) := by
      refine tendsto_subtype_rng.2 ?_
      rw [hpj F]
      exact tendsto_of_near _ (fun n => (h1 n).1) h3
    refine mem_closure_of_tendsto h4 (.of_forall fun n => ?_)
    rw [mem_preimage, huniq (h1 n) (h2 n)]
    exact ((hOG j) ▸ hp n).2
  have hin : ∀ F ∈ ⋂ j, law ⁻¹' G j, law F ∈ ⋂ j, O j := fun F hF => mem_iInter.2 fun j => by
    rw [hOG j]; exact ⟨hmem F, mem_iInter.1 hF j⟩
  refine ⟨fun U hU R δ k hδ => ?_, fun p hp => ?_⟩
  · have h1 := (continuous_subtypeVal.tendsto (⟨jet hU.1, U, hU, rfl⟩ : classJet V m L)).eventually (near_of_nhds hU.1 R hδ k)
    obtain ⟨F, hF, hF2⟩ := mem_closure_iff_nhds.1 (hdense ⟨jet hU.1, U, hU, rfl⟩) _ h1
    refine ⟨law F, hin F hF2, pot F, hpc F, hlaw F, fun i hi x hx => ?_⟩
    have := hF i hi x hx
    rwa [hpj F] at this
  · obtain ⟨U, hU, hpU⟩ := exists_isClass_of_mem hp
    rw [← huniq hU hpU]
    refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨_, hdense _, rfl⟩)
    rintro _ ⟨F, hF, rfl⟩
    exact hin F hF

end SGF.Dense

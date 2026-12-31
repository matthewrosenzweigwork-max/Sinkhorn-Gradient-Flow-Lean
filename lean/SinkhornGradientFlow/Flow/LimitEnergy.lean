module
public import SinkhornGradientFlow.Flow.StationaryEnergy
public import SinkhornGradientFlow.Flow.SmoothBound
public import SinkhornGradientFlow.Defs.Flow
import SinkhornGradientFlow.Flow.Energy
import SinkhornGradientFlow.Flow.Limits
import SinkhornGradientFlow.Flow.Selection

/-! # The limiting value of the Sinkhorn divergence, l. 9473–9495 -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ε : Coeff} {p : PTwo V} {q : ℝ → PTwo V}

/-- along the flow `S_ε(q_t, p)` converges -/
theorem IsFlow.exists_tendsto_sinkhornDiv (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) :
    ∃ S : ℝ, Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 S) := by
  obtain ⟨B, hB⟩ := ((hq.isCompact_closure hp).image (continuous_sinkhornDiv ε p)).bddBelow
  have h1 : Antitone fun t => sinkhornDiv ε (q (max t 0)) p := fun s t hst =>
    hq.antitoneOn_sinkhornDiv (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hst)
  refine ⟨_, (tendsto_atTop_ciInf h1 ⟨B, ?_⟩).congr' ((eventually_ge_atTop 0).mono fun t ht => by simp only [max_eq_left ht])⟩
  rintro _ ⟨t, rfl⟩
  exact hB ⟨_, subset_closure ⟨_, le_max_right t 0, rfl⟩, rfl⟩

/-- **N194**, l. 9476–9480: every limit along times tending to infinity has the value `lim S_ε(q_t, p)` -/
theorem IsFlow.sinkhornDiv_eq_lim {S : ℝ} (hS : Tendsto (fun t => sinkhornDiv ε (q t) p) atTop (𝓝 S)) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    {s : PTwo V} (hs : Tendsto (fun j => q (τ j)) atTop (𝓝 s)) : sinkhornDiv ε s p = S :=
  tendsto_nhds_unique (((continuous_sinkhornDiv ε p).tendsto s).comp hs) (hS.comp hτ)

/-- a bound which holds at every limit of the flow holds for the upper limit of a continuous function -/
theorem IsFlow.limsup_le_of_limits (hp : HasGaussianMoment p.meas) (hq : IsFlow (fun _ => ε) p q) {F : PTwo V → ℝ} (hF : Continuous F) {b : ℝ}
    (h : ∀ (τ : ℕ → ℝ) (s : PTwo V), Tendsto τ atTop atTop → Tendsto (fun j => q (τ j)) atTop (𝓝 s) → F s ≤ b) :
    limsup (fun t => F (q t)) atTop ≤ b := by
  have hK := hq.isCompact_closure hp
  obtain ⟨B, hB⟩ := (hK.image hF).bddBelow
  have hcob : IsCoboundedUnder (· ≤ ·) atTop fun t => F (q t) :=
    (isBoundedUnder_of_eventually_ge ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hB ⟨_, subset_closure ⟨t, ht, rfl⟩, rfl⟩)).isCoboundedUnder_le
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  refine limsup_le_of_le hcob ?_
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨τ, hτ, h1⟩ := exists_seq_forall_of_frequently (hcon.and_eventually (eventually_ge_atTop 0))
  obtain ⟨s, _, φ, hφ, h2⟩ := hK.tendsto_subseq fun n => subset_closure ⟨τ n, (h1 n).2, rfl⟩
  have h3 := h (τ ∘ φ) s (hτ.comp hφ.tendsto_atTop) h2
  have h4 : c ≤ F s := ge_of_tendsto' ((hF.tendsto s).comp h2) fun n => (not_le.1 (h1 (φ n)).1).le
  linarith

end

variable {d : ℕ} {ε : Coeff} {p : PTwo (E d)} {q : ℝ → PTwo (E d)} {U : E d → ℝ} {m L : ℝ}

/-- **(sh:energy) at every limit**, l. 9483–9489 -/
theorem IsFlow.sinkhornDiv_limit_le (hm : 0 < m) (hmL : m ≤ L) (hU : ContDiff ℝ 2 U) (h1 : HessianGE m U) (h2 : HessianLE L U)
    (hp : HasPotential p U) (hq : IsFlow (fun _ => ε) p q) (hac : (q 0).meas ≪ volume) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop)
    {s : PTwo (E d)} (hs : Tendsto (fun j => q (τ j)) atTop (𝓝 s)) : sinkhornDiv ε s p ≤ 2 * ε.1 ^ 2 * fisherInfo U p := by
  have hsc : IsStronglyLogConcave m p := ⟨U, hU, h1, hp⟩
  obtain ⟨S, hS⟩ := hq.exists_tendsto_sinkhornDiv (hsc.hasGaussianMoment hm)
  obtain ⟨_, τ', s', hτ', hs', hst⟩ := stationary_selection ε hm hsc hq hac
  rw [IsFlow.sinkhornDiv_eq_lim hS hτ hs, ← IsFlow.sinkhornDiv_eq_lim hS hτ' hs']
  exact sinkhornDiv_stationary_le hm hmL hU h1 h2 hp hst

end SGF

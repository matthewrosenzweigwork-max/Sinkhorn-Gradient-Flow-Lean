module
public import SinkhornGradientFlow.Defs.Shared
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.ContDiff.Compactness

/-! # Convergence of all derivatives on compact sets

Tools for Lemma 3.2 of the manuscript (line 1240). `TauCeti.TendstoContDiffAt ℝ ⊤ F G atTop x` at every point `x` is the
convergence `TendstoLocallySmoothly`. It follows from pointwise convergence and local bounds on all derivatives, and
it follows when every sequence `(n_i, x_i)` has a subsequence along which it holds. -/

public section
open MeasureTheory TauCeti Filter Topology Set SGF
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- pointwise convergence and local bounds on all derivatives give convergence of all derivatives -/
theorem tendstoContDiffAt_of_bounded [FiniteDimensional ℝ W] {F : ℕ → V → W} {G : V → W}
    (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hB : ∀ (k : ℕ) (R : ℝ), ∃ B : ℝ, ∀ n x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k (F n) x‖ ≤ B)
    (hG : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) (x : V) :
    TendstoContDiffAt ℝ ⊤ F G atTop x := by
  rw [tendstoContDiffAt_iff]
  intro k _
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  rw [tendsto_prod_iff'] at hns
  obtain ⟨σ, hσ, g, hg, hlim⟩ := isOpen_univ.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv
    (f := fun i => F (ns i).1) (fun i => (hF _).contDiffOn) (by
      intro K hK _ m
      obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
      obtain ⟨B, hB⟩ := hB m R
      exact ⟨B, Eventually.of_forall fun i y hy => hB _ y (hR y hy)⟩)
  have hgG : g = G := by
    funext y
    have h1 := (hlim 0 {y} isCompact_singleton (subset_univ _)).tendsto_at (mem_singleton y)
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at h1
    have h2 := ((continuousMultilinearCurryFin0 ℝ V W).continuous.tendsto _).comp h1
    simp only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] at h2
    exact tendsto_nhds_unique h2 (((hG y).comp hns.1).comp hσ.tendsto_atTop)
  refine ⟨σ, ?_⟩
  rw [← hgG]
  have hc : Continuous (iteratedFDeriv ℝ k g) :=
    (contDiffOn_univ.1 hg).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hx : Tendsto (fun i => (ns (σ i)).2) atTop (𝓝 x) := hns.2.comp hσ.tendsto_atTop
  have h3 := hlim k _ (isCompact_closedBall x 1) (subset_univ _)
  exact h3.tendsto_comp hc.continuousAt.continuousWithinAt
    (tendsto_nhdsWithin_iff.2 ⟨hx, hx.eventually (Metric.closedBall_mem_nhds x one_pos)⟩)

/-- constant functions -/
theorem tendstoContDiffAt_constFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ → W} {p₀ : W}
    (h : Tendsto p atTop (𝓝 p₀)) (x : E) : TendstoContDiffAt ℝ ⊤ (fun n (_ : E) => p n) (fun _ => p₀) atTop x := by
  rw [tendstoContDiffAt_iff]
  rintro (_ | k) _
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E W).symm.continuous.tendsto _).comp (h.comp tendsto_fst)
  · simp only [iteratedFDeriv_succ_const]
    exact tendsto_const_nhds

/-- affine maps with converging coefficients -/
theorem tendstoContDiffAt_affine {c : ℕ → ℝ} {c₀ : ℝ} {a : ℕ → V} {a₀ : V} (hc : Tendsto c atTop (𝓝 c₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (x : V) :
    TendstoContDiffAt ℝ ⊤ (fun n x => c n • (x - a n)) (fun x => c₀ • (x - a₀)) atTop x := by
  have h1 : TendstoContDiffAt ℝ ⊤ (fun n (x : V) => (x, (c n, a n))) (fun x => (x, (c₀, a₀))) atTop x :=
    (contDiffAt_id.tendstoContDiffAt_const).prodMk (tendstoContDiffAt_constFamily (hc.prodMk_nhds ha) x)
      (Eventually.of_forall fun _ => contDiffAt_id) (Eventually.of_forall fun _ => contDiffAt_const)
      contDiffAt_id contDiffAt_const
  have h2 : ContDiff ℝ ∞ fun z : V × (ℝ × V) => z.2.1 • (z.1 - z.2.2) := by fun_prop
  exact (h2.contDiffAt.tendstoContDiffAt_const).comp h1 (Eventually.of_forall fun _ => h2.contDiffAt)
    (Eventually.of_forall fun _ => by fun_prop) h2.contDiffAt (by fun_prop)

theorem tendstoLocallySmoothly_iff {F : ℕ → V → V} {G : V → V} (hG : ContDiff ℝ ∞ G) :
    TendstoLocallySmoothly F G ↔ ∀ x, TendstoContDiffAt ℝ ⊤ F G atTop x := by
  have h := tendstoContDiffAt_iff_tendstoLocallyUniformlyOn (𝕜 := ℝ) (n := ⊤) (l := atTop) (f := F) isOpen_univ
    fun k _ => (hG.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
  simp only [mem_univ, true_imp_iff, tendstoLocallyUniformlyOn_univ, le_top] at h
  exact h.symm

/-- the subsequence principle -/
theorem tendstoContDiffAt_of_subseq {F : ℕ → V → W} {G : V → W}
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      ∀ x, TendstoContDiffAt ℝ ⊤ (fun i => F (ns (σ i))) G atTop x) (x : V) : TendstoContDiffAt ℝ ⊤ F G atTop x := by
  rw [tendstoContDiffAt_iff]
  intro k hk
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  rw [tendsto_prod_iff'] at hns
  obtain ⟨σ, hσ, hlim⟩ := h _ hns.1
  exact ⟨σ, ((hlim x).tendsto_iteratedFDeriv hk).comp (tendsto_id.prodMk (hns.2.comp hσ))⟩

end SGF

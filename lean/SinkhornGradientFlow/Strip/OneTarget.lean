module
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Strip.Background
import SinkhornGradientFlow.Strip.Target
import SinkhornGradientFlow.Strip.Limit
import SinkhornGradientFlow.Dense.Perturb
import SinkhornGradientFlow.Dense.Class
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

/-! # One analytic target in countably many relatively open sets

Manuscript, l. 7870–7925. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF.Strip

/-- a sequence of dependent choices -/
theorem exists_seq_step {X : Type*} {P : ℕ → X → Prop} {R : ℕ → X → X → Prop} {x₀ : X} (h0 : P 0 x₀) (h : ∀ j x, P j x → ∃ y, P (j + 1) y ∧ R j x y) :
    ∃ f : ℕ → X, f 0 = x₀ ∧ ∀ j, P j (f j) ∧ R j (f j) (f (j + 1)) := by
  classical
  choose g hg using h
  let F : ∀ j : ℕ, {x // P j x} := fun j => Nat.rec (motive := fun j => {x // P j x}) ⟨x₀, h0⟩ (fun j x => ⟨g j x.1 x.2, (hg j x.1 x.2).1⟩) j
  exact ⟨fun j => (F j).1, rfl, fun j => ⟨(F j).2, (hg j (F j).1 (F j).2).2⟩⟩

variable {d : ℕ} {ε : Coeff} {m L lam α : ℝ}

/-- **l. 7870–7925**: one analytic target in the intersection of relatively open sets that contain the targets with a close strict finite equilibrium -/
theorem single_target (hm : 0 < m) (h1 : m < lam) (h2 : lam < L) (hα : 0 < α) (hα1 : α < 1) (h : ε.1 * lam = (1 - α ^ 2) / α)
    (𝓛 : Submodule ℤ (E d)) [DiscreteTopology 𝓛] [IsZLattice ℝ 𝓛] [NeZero d] {M n₀ : ℝ} {J : ℕ} (hcub : HasInterpolatedCubature 𝓛 M n₀ J False) (hrange : n₀ / α ^ 2 < M)
    {O : ℕ → Set (PTwo (E d))} (hO : ∀ j, ∃ G, IsOpen G ∧ O j = targetClass ⊤ m L ∩ G) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hOs : ∀ j p s, p ∈ targetClass ⊤ m L → HasStrictEquilibrium ε p s → dist s p < r j → p ∈ O j) :
    ∃ p ∈ targetClass ⊤ m L, HasAnalyticDensity p.meas ∧ p ∈ ⋂ j, O j := by
  classical
  set μ := min (lam - m) (L - lam) with hμd
  have hμ : 0 < μ := lt_min (by linarith) (by linarith)
  have hμ1 : μ ≤ lam - m := min_le_left _ _
  have hμ2 : μ ≤ L - lam := min_le_right _ _
  have hεm : 0 < ε.1 * √m := mul_pos ε.2 (Real.sqrt_pos.2 hm)
  set ϱ := min (1 / 8) (ε.1 * √m / 2) with hϱd
  have hϱ : 0 < ϱ := lt_min (by norm_num) (by linarith)
  have hϱ1 : ϱ ≤ 1 / 8 := min_le_left _ _
  have hϱ2 : ϱ < ε.1 * √m := (min_le_right _ _).trans_lt (by linarith)
  let mar : ℕ → ℝ := fun j => μ * (1 / 2 + (1 / 2) ^ (j + 1))
  have hmar : ∀ j, μ / 2 < mar j ∧ mar j ≤ μ := fun j => by
    have h3 : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
    have h4 : ((1 : ℝ) / 2) ^ (j + 1) ≤ 1 / 2 := by rw [pow_succ]; linarith [pow_le_one₀ (n := j) (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
    exact ⟨by simp only [mar]; nlinarith, by simp only [mar]; nlinarith⟩
  let P : ℕ → (PTwo (E d) × (E d → ℝ) × (CE d → ℂ) × Set (CE d) × ℝ) → Prop := fun j t =>
    HasPotential t.1 t.2.1 ∧ IsClass (m + mar j) (L - mar j) t.2.1 ∧ IsOpen t.2.2.2.1 ∧ tube d ((j : ℝ) + 1) ϱ ⊆ t.2.2.2.1 ∧ DifferentiableOn ℂ t.2.2.1 t.2.2.2.1 ∧
      (∀ x, t.2.2.1 (toC x) = (dens t.2.1 x : ℝ)) ∧ 0 < t.2.2.2.2
  let R : ℕ → (PTwo (E d) × (E d → ℝ) × (CE d → ℂ) × Set (CE d) × ℝ) → (PTwo (E d) × (E d → ℝ) × (CE d → ℂ) × Set (CE d) × ℝ) → Prop := fun j t t' =>
    (∀ z ∈ tube d j ϱ, ‖t'.2.2.1 z - t.2.2.1 z‖ ≤ (1 / 2) ^ (j + 1)) ∧ dist t'.1 t.1 ≤ (1 / 2) ^ (j + 1) ∧
      Metric.closedBall t'.1 t'.2.2.2.2 ⊆ Metric.closedBall t.1 t.2.2.2.2 ∧ targetClass ⊤ m L ∩ Metric.closedBall t'.1 t'.2.2.2.2 ⊆ O j
  -- the initial Gaussian target
  have hU₀ : IsClass (V := E d) lam lam fun x => lam * ‖x‖ ^ 2 / 2 := ⟨contDiff_quadratic, fun x v => (hessian_quadratic x v).ge, fun x v => (hessian_quadratic x v).le⟩
  obtain ⟨p₀, hp₀⟩ := hU₀.exists_law (hm.trans h1)
  have hP0 : P 0 (p₀, fun x => lam * ‖x‖ ^ 2 / 2, fun z => ((∫ y : E d, Real.exp (-(lam * ‖y‖ ^ 2 / 2)))⁻¹ : ℝ) * gaussL d lam z, univ, 1) := by
    refine ⟨hp₀, hU₀.mono (by linarith [(hmar 0).2]) (by linarith [(hmar 0).2]), isOpen_univ, subset_univ _, (differentiable_gaussL.const_mul _).differentiableOn, fun x => ?_, one_pos⟩
    simp only [gaussL_toC, dens]; push_cast; rfl
  -- the step
  have hstep : ∀ j t, P j t → ∃ t', P (j + 1) t' ∧ R j t t' := by
    rintro j ⟨p, U, F, W, ρ⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
    have hκ : 0 < μ * (1 / 2) ^ (j + 2) := by positivity
    have hκ1 : mar j - μ * (1 / 2) ^ (j + 2) = mar (j + 1) := by simp only [mar]; ring
    have hnb : ∀ x ∈ Metric.closedBall (0 : E d) j, ∀ y : E d, ‖y‖ ≤ 1 → x + y ∈ Metric.closedBall (0 : E d) ((j : ℝ) + 1) := fun x hx y hy => by
      rw [mem_closedBall_zero_iff] at hx ⊢; exact (norm_add_le _ _).trans (add_le_add hx hy)
    obtain ⟨p', s, U', W', F', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := inductive_step (δ := min ((1 / 2) ^ (j + 1)) (min (r j) (ρ / 2))) hm hα hα1 h
      (by linarith [(hmar j).2] : m + mar j ≤ lam) (by linarith [(hmar j).2]) 𝓛 hcub hrange hϱ1 le_rfl hϱ2 a2 a1 a3 a5 (isCompact_closedBall 0 (j : ℝ)) (isCompact_closedBall 0 ((j : ℝ) + 1)) hnb (by rwa [← tube_eq]) (fun y _ => a6 y)
      (isCompact_closedBall 0 (((j + 1 : ℕ) : ℝ) + 1)) (Metric.closedBall_subset_closedBall (by push_cast; linarith)) hκ (by linarith [(hmar (j + 1)).1]) (lt_min (by positivity) (lt_min (hr j) (half_pos a7)))
    rw [← tube_eq] at b8 b11
    rw [hκ1] at b2
    have hmem : p' ∈ targetClass ⊤ m L := (b2.mono (by linarith [(hmar (j + 1)).1]) (by linarith [(hmar (j + 1)).1])).mem b1
    obtain ⟨G, hG, hOG⟩ := hO j
    have hpO := hOs j p' s hmem b4 (b5.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [hOG] at hpO
    obtain ⟨t, ht, htG⟩ := Metric.isOpen_iff.1 hG p' hpO.2
    refine ⟨(p', U', F', W', min (t / 2) (ρ / 2)), ⟨b1, b2, b7, b8, b9, b10, lt_min (half_pos ht) (half_pos a7)⟩,
      fun z hz => (b11 z hz).trans (min_le_left _ _), b6.le.trans (min_le_left _ _), fun q hq => ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hq ⊢
      have c1 := hq.trans (min_le_right _ _)
      have c2 := b6.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [dist_triangle q p' p]
    · rw [hOG]
      refine inter_subset_inter_right _ fun q hq => htG ?_
      rw [Metric.mem_closedBall] at hq
      exact Metric.mem_ball.2 ((hq.trans (min_le_left _ _)).trans_lt (half_lt_self ht))
  obtain ⟨f, -, hf⟩ := exists_seq_step hP0 hstep
  -- the limit
  have hc : CauchySeq fun j => (f j).1 := cauchySeq_of_le_geometric_two (C := 1) fun j => by
    rw [dist_comm]
    refine (hf j).2.2.1.trans (le_of_eq ?_)
    rw [pow_succ, one_div_pow]; field_simp
  obtain ⟨ν, hν⟩ := cauchySeq_tendsto_of_complete hc
  have hlim : ν ∈ targetClass ⊤ m L ∧ HasAnalyticDensity ν.meas :=
    limit_density hϱ hν (fun j => (hf j).1.2.1.mono (by linarith [(hmar j).1]) (by linarith [(hmar j).1])) (fun j => (hf j).1.1)
      (fun j => (tube_mono (by linarith) le_rfl).trans (hf j).1.2.2.2.1) (fun j => (hf j).1.2.2.2.2.1) (fun j x _ => (hf j).1.2.2.2.2.2.1 x) fun j => (hf j).2.1
  refine ⟨ν, hlim.1, hlim.2, mem_iInter.2 fun j => (hf j).2.2.2.2 ⟨hlim.1, ?_⟩⟩
  have hnest : ∀ k, Metric.closedBall (f (j + 1 + k)).1 (f (j + 1 + k)).2.2.2.2 ⊆ Metric.closedBall (f (j + 1)).1 (f (j + 1)).2.2.2.2 := fun k => by
    induction k with
    | zero => exact subset_rfl
    | succ k ih => exact ((hf (j + 1 + k)).2.2.2.1).trans ih
  refine Metric.isClosed_closedBall.mem_of_tendsto hν ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hnest k (Metric.mem_closedBall_self (hf _).1.2.2.2.2.2.2.le)

end SGF.Strip

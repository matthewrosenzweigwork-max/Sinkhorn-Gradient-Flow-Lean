module
public import SinkhornGradientFlow.Background.Jets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Families of functions with uniformly bounded derivatives

Support for Lemma 5.11 (manuscript, l. 7461–7580): products, exponentials and logarithms, and the interpolation principle that a small
function with bounded second derivative has a small derivative. -/

public section
open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace SGF
variable {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Filter ι}

theorem BddJets.smul {F : ι → V → ℝ} {G : ι → V → W} (hF : BddJets L F) (hG : BddJets L G)
    (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) (hG' : ∀ᶠ i in L, ContDiff ℝ ∞ (G i)) : BddJets L fun i x => F i x • G i x := fun n => by
  obtain ⟨C, hC, h1⟩ := hF n
  obtain ⟨C', hC', h2⟩ := hG n
  refine ⟨2 ^ n * C * C', one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hC) hC', ?_⟩
  filter_upwards [h1, h2, hF', hG'] with i h1 h2 h3 h4 x using (h1 x).smul (h2 x) h3 h4

/-- a bound for each order suffices -/
theorem BddJets.of_forall {F : ι → V → W} (h : ∀ j : ℕ, ∃ C, ∀ᶠ i in L, ∀ x, ‖iteratedFDeriv ℝ j (F i) x‖ ≤ C) : BddJets L F := fun n => by
  choose C hC using h
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |C j|, by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n + 1)) => abs_nonneg (C j)], ?_⟩
  filter_upwards [(Finset.eventually_all (Finset.range (n + 1))).2 fun j _ => hC j] with i hi x j hj
  have h1 := Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  linarith [hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) x, le_abs_self (C j)]

theorem BddJets.const (g : V → W) (h : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C) : BddJets L fun _ : ι => g :=
  .of_forall fun j => let ⟨C, hC⟩ := h j; ⟨C, .of_forall fun _ => hC⟩

theorem bddJets_of_hasCompactSupport {g : V → W} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : BddJets L fun _ : ι => g :=
  .const g fun j => (hc.iteratedFDeriv j).exists_bound_of_continuous (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))

theorem BddJets.neg {F : ι → V → W} (hF : BddJets L F) : BddJets L fun i x => -F i x := fun n => by
  obtain ⟨C, hC, h1⟩ := hF n
  refine ⟨C, hC, h1.mono fun i h x j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (-F i) x‖ ≤ C
  rw [iteratedFDeriv_neg_apply, norm_neg]; exact h x j hj

theorem BddJets.sub {F G : ι → V → W} (hF : BddJets L F) (hG : BddJets L G) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (hG' : ∀ᶠ i in L, ContDiff ℝ ∞ (G i)) : BddJets L fun i x => F i x - G i x := by
  simp_rw [sub_eq_add_neg]; exact hF.add hG.neg hF' (hG'.mono fun i h => h.neg)

theorem BddJets.const_mul_bdd {F : ι → V → ℝ} (hF : BddJets L F) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) {c : ι → ℝ}
    (hc : ∀ i, |c i| ≤ 1) : BddJets L fun i x => c i * F i x := .of_forall fun j => by
  obtain ⟨C, hC, h⟩ := hF j
  refine ⟨C, ?_⟩
  filter_upwards [h, hF'] with i h1 h2 x
  have h3 := (h1 x).const_mul (c i) h2 j le_rfl
  exact h3.trans (mul_le_of_le_one_left (by linarith) (hc i))

theorem BddJets.fderiv {F : ι → V → W} (hF : BddJets L F) : BddJets L fun i x => fderiv ℝ (F i) x :=
  .of_forall fun j => by
    obtain ⟨C, -, h1⟩ := hF (j + 1)
    refine ⟨C, h1.mono fun i h x => ?_⟩
    rw [show (fun x => _root_.fderiv ℝ (F i) x) = _root_.fderiv ℝ (F i) from rfl, norm_iteratedFDeriv_fderiv]; exact h x _ le_rfl

/-- composition with a function whose derivatives are bounded on the range -/
theorem BddJets.comp {F : ι → V → ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hF : BddJets L F) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (h : ∀ j : ℕ, ∃ C, ∀ᶠ i in L, ∀ x, ‖iteratedFDeriv ℝ j φ (F i x)‖ ≤ C) : BddJets L fun i x => φ (F i x) := .of_forall fun n => by
  obtain ⟨C, hC, h1⟩ := hF n
  choose D hD using h
  have h2 : ∀ᶠ i in L, ∀ j ∈ Finset.range (n + 1), ∀ x, ‖iteratedFDeriv ℝ j φ (F i x)‖ ≤ D j := (Finset.eventually_all _).2 fun j _ => hD j
  refine ⟨(n.factorial : ℝ) * (∑ j ∈ Finset.range (n + 1), |D j|) * C ^ n, ?_⟩
  filter_upwards [h1, h2, hF'] with i h1 h2 h3 x
  refine norm_iteratedFDeriv_comp_le hφ h3 (by exact_mod_cast le_top) x (fun j hj => ?_) fun j hj1 hj => (h1 x j hj).trans (le_self_pow₀ hC (by omega))
  have h4 := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  exact (h2 j h4 x).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |D j|) (fun j _ => abs_nonneg _) h4))

theorem BddJets.exp {F : ι → V → ℝ} (hF : BddJets L F) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) : BddJets L fun i x => Real.exp (F i x) := by
  obtain ⟨C, hC, h1⟩ := hF 0
  refine hF.comp Real.contDiff_exp hF' fun j => ⟨Real.exp C, h1.mono fun i h x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (h x).abs_le)

theorem BddJets.log {F : ι → V → ℝ} (hF : BddJets L F) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i)) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in L, ∀ x, c ≤ F i x) : BddJets L fun i x => Real.log (F i x) := .of_forall fun j => by
  rcases j with _ | j
  · obtain ⟨C, hC, h1⟩ := hF 0
    refine ⟨|Real.log c| + |Real.log C|, ?_⟩
    filter_upwards [h1, h] with i h1 h2 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h3 := Real.log_le_log hc (h2 x)
    have h4 := Real.log_le_log (hc.trans_le (h2 x)) ((le_abs_self _).trans (h1 x).abs_le)
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)], by linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩
  · have hI := hF.inv hc hF' h
    have hId : ∀ᶠ i in L, ContDiff ℝ ∞ fun x => (F i x)⁻¹ := by
      filter_upwards [hF', h] with i h2 h3 using contDiff_inv_of_pos h2 fun x => hc.trans_le (h3 x)
    have hdd : ∀ᶠ i in L, ContDiff ℝ ∞ fun x => _root_.fderiv ℝ (F i) x := hF'.mono fun i h => h.fderiv_right (by simp)
    obtain ⟨C, -, hp⟩ := hI.smul hF.fderiv hId hdd j
    refine ⟨C, ?_⟩
    filter_upwards [hp, hF', h] with i hi h2 h3 x
    have h4 : _root_.fderiv ℝ (fun x => Real.log (F i x)) = fun x => (F i x)⁻¹ • _root_.fderiv ℝ (F i) x := by
      funext x
      exact fderiv.log (h2.differentiable (by simp)).differentiableAt (hc.trans_le (h3 x)).ne'
    rw [← norm_iteratedFDeriv_fderiv, h4]
    exact hi x j le_rfl

theorem contDiff_log_of_pos {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ x, 0 < f x) : ContDiff ℝ ∞ fun x => Real.log (f x) :=
  hf.log fun x => (h x).ne'

/-- interpolation: the derivative at a point is controlled by the values nearby and a bound for the second derivative -/
theorem norm_fderiv_le_of_bounds {G : V → W} (hd : Differentiable ℝ G) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, ‖fderiv ℝ G y - fderiv ℝ G x‖ ≤ C * ‖y - x‖) {h : ℝ} (hh : 0 < h) {e : ℝ} {x : V}
    (he : ∀ y, ‖y - x‖ ≤ h → ‖G y‖ ≤ e) : ‖fderiv ℝ G x‖ ≤ 2 * e / h + C * h := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he x (by simpa using hh.le))
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
  have h1 : ∀ z ∈ Metric.closedBall x h, ‖fderiv ℝ G z - fderiv ℝ G x‖ ≤ C * h := fun z hz => by
    refine (hC x z).trans ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    gcongr
  have hy : ‖x + h • u - x‖ = h := by rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hh.le]
  have h2 := (convex_closedBall x h).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := G) (φ := fderiv ℝ G x)
    (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt) h1 (Metric.mem_closedBall_self hh.le) (y := x + h • u) (by rw [Metric.mem_closedBall, dist_eq_norm, hy])
  rw [hy, add_sub_cancel_left, map_smul] at h2
  have h3 : ‖h • fderiv ℝ G x u‖ ≤ 2 * e + C * h * h := by
    have h4 := norm_sub_norm_le (h • fderiv ℝ G x u) (G (x + h • u) - G x)
    rw [norm_sub_rev (h • fderiv ℝ G x u)] at h4
    have h5 := norm_sub_le (G (x + h • u)) (G x)
    linarith [he _ hy.le, he x (by simpa using hh.le)]
  rw [norm_smul, Real.norm_of_nonneg hh.le] at h3
  rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh, mul_comm]
  exact h3

/-- **interpolation**: with all derivatives bounded, a function that is small near `x` has small derivatives at `x` -/
theorem exists_small_iteratedFDeriv (B : ℕ → ℝ) (j : ℕ) : ∀ ρ > 0, ∀ e > 0, ∃ d > 0, ∀ G : V → W, ContDiff ℝ ∞ G → (∀ k ≤ j + 1, ∀ x, ‖iteratedFDeriv ℝ k G x‖ ≤ B k) →
    ∀ x, (∀ y, ‖y - x‖ ≤ ρ → ‖G y‖ ≤ d) → ‖iteratedFDeriv ℝ j G x‖ ≤ e := by
  induction j with
  | zero => exact fun ρ hρ e he => ⟨e, he, fun G _ _ x h => by rw [norm_iteratedFDeriv_zero]; exact h x (by simpa using hρ.le)⟩
  | succ j ih =>
    intro ρ hρ e he
    set C := |B (j + 2)| + 1 with hC
    have hC0 : 0 < C := by positivity
    set h := min (ρ / 2) (e / (2 * C)) with hh
    have hh0 : 0 < h := by positivity
    obtain ⟨d, hd, H⟩ := ih (ρ / 2) (by positivity) (e * h / 4) (by positivity)
    refine ⟨d, hd, fun G hG hB x hx => ?_⟩
    have h1 : ∀ k : ℕ, Differentiable ℝ (iteratedFDeriv ℝ k G) := fun k => hG.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    have h2 : ∀ z y, ‖fderiv ℝ (iteratedFDeriv ℝ j G) y - fderiv ℝ (iteratedFDeriv ℝ j G) z‖ ≤ C * ‖y - z‖ := fun z y => by
      rw [fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply]
      refine (dist_eq_norm _ _).ge.trans (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => V) W).isometry.dist_eq _ _).le.trans ?_)
      rw [dist_eq_norm]
      refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => h1 _ z) (fun z _ => ?_) (mem_univ z) (mem_univ y)
      rw [norm_fderiv_iteratedFDeriv, hC]; linarith [hB (j + 2) le_rfl z, le_abs_self (B (j + 2))]
    have h3 := norm_fderiv_le_of_bounds (h1 j) hC0.le h2 hh0 (e := e * h / 4) (x := x) fun y hy => H G hG (fun k hk => hB k (hk.trans (Nat.le_succ _))) y fun z hz => hx z (by
      have := norm_add_le (z - y) (y - x)
      rw [sub_add_sub_cancel] at this
      linarith [hy.trans (min_le_left _ _)])
    rw [norm_fderiv_iteratedFDeriv] at h3
    refine h3.trans ?_
    have h4 : C * h ≤ e / 2 := by
      calc C * h ≤ C * (e / (2 * C)) := by gcongr; exact min_le_right _ _
        _ = e / 2 := by field_simp
    have h5 : 2 * (e * h / 4) / h = e / 2 := by field_simp; norm_num
    linarith

/-- a uniformly small family with bounded derivatives has uniformly small derivatives -/
theorem SmallJets.of_bdd {F : ι → V → W} (hb : BddJets L F) (hF' : ∀ᶠ i in L, ContDiff ℝ ∞ (F i))
    (h0 : ∀ δ > 0, ∀ᶠ i in L, ∀ x, ‖F i x‖ ≤ δ) : SmallJets L F := .of_forall fun j δ hδ => by
  obtain ⟨C, -, h1⟩ := hb (j + 1)
  obtain ⟨d, hd, H⟩ := exists_small_iteratedFDeriv (V := V) (W := W) (fun _ => C) j 1 one_pos δ hδ
  filter_upwards [h1, hF', h0 d hd] with i h1 h2 h3 x
  exact H (F i) h2 (fun k hk y => h1 y k hk) x fun y _ => h3 y

end SGF

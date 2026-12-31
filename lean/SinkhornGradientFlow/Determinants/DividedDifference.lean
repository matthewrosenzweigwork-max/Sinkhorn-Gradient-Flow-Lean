module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-!
# Divided differences in two variables

General supporting lemmas for the determinants with repeated arguments in Appendix A.2 of the
manuscript (l. 11600 ff.). The mean value theorem for divided differences, applied first in the
second variable and then in the first, shows that a double divided difference converges to a mixed
derivative as the points merge. The order of differentiation is explicit: `G r s` is the `r`-th
derivative in `x` of the `s`-th derivative in `y`. If the derivatives in the other order also exist
and are continuous at the point, they agree (`MixedDerivAt.eq_swap`).
-/

open Filter Topology Set

namespace SGF

@[expose] public section

/-- The divided difference of `f` at the points `v i`, `i ∈ s`. -/
noncomputable def divDiff {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, f (v i) / ∏ j ∈ s.erase i, (v i - v j)

/-- `G r s` is, near `(x₀, y₀)`, obtained from `G 0 0` by `s` derivatives in `y` followed by `r`
derivatives in `x`, and it is continuous at `(x₀, y₀)`. Only the derivatives that occur on this way
are required. -/
def MixedDerivAt (G : ℕ → ℕ → ℝ → ℝ → ℝ) (r s : ℕ) (x₀ y₀ : ℝ) : Prop :=
  (∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y₀),
    (∀ j < s, HasDerivAt (fun y => G 0 j p.1 y) (G 0 (j + 1) p.1 p.2) p.2) ∧
      ∀ i < r, HasDerivAt (fun x => G i s x p.2) (G (i + 1) s p.1 p.2) p.1) ∧
    ContinuousAt (fun p : ℝ × ℝ => G r s p.1 p.2) (x₀, y₀)

end

/-- **Mean value theorem for divided differences.** -/
theorem exists_divDiff_eq {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ} {n : ℕ}
    (hs : s.card = n + 1) (hv : InjOn v s) {t : Set ℝ} [t.OrdConnected] (ht : ∀ i ∈ s, v i ∈ t)
    {F : ℕ → ℝ → ℝ} (hF : ∀ k < n, ∀ x ∈ t, HasDerivAt (F k) (F (k + 1) x) x) :
    ∃ ξ ∈ t, divDiff s v (F 0) = F n ξ / n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs
    exact ⟨v i, ht i (by simp), by simp [divDiff]⟩
  set P := Lagrange.interpolate s v fun i => F 0 (v i) with hP
  have hdeg : P.degree < s.card := Lagrange.degree_interpolate_lt _ hv
  have hev : ∀ i ∈ s, P.eval (v i) = F 0 (v i) := fun i hi =>
    Lagrange.eval_interpolate_at_node _ hv hi
  have hc : divDiff s v (F 0) = P.coeff n := by
    have := Lagrange.coeff_eq_sum hv hdeg
    rw [hs, Nat.add_sub_cancel] at this
    rw [this, divDiff]
    exact Finset.sum_congr rfl fun i hi => by rw [hev i hi]
  obtain ⟨Z', hZt, hZ0, hcard⟩ := TauCeti.exists_card_le_card_add_of_hasDerivAt (t := t)
    (F := fun k x => F k x - (Polynomial.derivative^[k] P).eval x) (k := n) (Z := s.image v)
    (fun x hx => ((hF 0 hn x hx).continuousAt.sub (Polynomial.hasDerivAt _ _).continuousAt).continuousWithinAt)
    (fun k hk x hx => by
      have := (hF k hk x (interior_subset hx)).sub
        ((Polynomial.derivative^[k] P).hasDerivAt x)
      rwa [← Function.iterate_succ_apply' Polynomial.derivative k P] at this)
    (by simpa using ht) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      simp [hev i hi])
  rw [Finset.card_image_of_injOn hv, hs] at hcard
  obtain ⟨ξ, hξ⟩ := Finset.card_pos.1 (show 0 < Z'.card by omega)
  refine ⟨ξ, hZt ξ hξ, ?_⟩
  have h1 : F n ξ = (Polynomial.derivative^[n] P).eval ξ := sub_eq_zero.1 (hZ0 ξ hξ)
  have hnat : P.natDegree ≤ n := by
    rw [hs] at hdeg
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun N hN => (Polynomial.degree_lt_iff_coeff_zero P (n + 1)).1 hdeg N hN
  have h2 : (Polynomial.derivative^[n] P).natDegree = 0 := by
    have := Polynomial.natDegree_iterate_derivative P n
    omega
  rw [h1, Polynomial.eq_C_of_natDegree_eq_zero h2, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hc, nsmul_eq_mul]
  field_simp

theorem hasDerivAt_divDiff {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ}
    {f f' : ℝ → ℝ → ℝ} {y : ℝ} (h : ∀ i ∈ s, HasDerivAt (fun y => f (v i) y) (f' (v i) y) y) :
    HasDerivAt (fun y => divDiff s v fun x => f x y) (divDiff s v fun x => f' x y) y :=
  HasDerivAt.fun_sum fun i hi => (h i hi).div_const _

public section

theorem divDiff_comm {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (v : ι → ℝ) (w : κ → ℝ) (J : ℝ → ℝ → ℝ) :
    (divDiff s v fun x => divDiff t w fun y => J x y) =
      divDiff t w fun y => divDiff s v fun x => J x y := by
  simp only [divDiff, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [div_right_comm]

/-- **The limit of double divided differences** is the mixed derivative, `y` first and then `x`. -/
theorem MixedDerivAt.tendsto_divDiff {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ]
    {G : ℕ → ℕ → ℝ → ℝ → ℝ} {r s : ℕ} {x₀ y₀ : ℝ} (hG : MixedDerivAt G r s x₀ y₀)
    {S : Finset ι} {T : Finset κ} (hS : S.card = r + 1) (hT : T.card = s + 1) {l : Filter α}
    {x : α → ι → ℝ} {y : α → κ → ℝ} (hx : ∀ i ∈ S, Tendsto (fun a => x a i) l (𝓝 x₀))
    (hy : ∀ j ∈ T, Tendsto (fun a => y a j) l (𝓝 y₀)) (hxi : ∀ᶠ a in l, InjOn (x a) S)
    (hyi : ∀ᶠ a in l, InjOn (y a) T) :
    Tendsto (fun a => divDiff S (x a) fun x' => divDiff T (y a) fun y' => G 0 0 x' y') l
      (𝓝 (G r s x₀ y₀ / (r.factorial * s.factorial))) := by
  obtain ⟨hd, hc⟩ := hG
  have hc' : ContinuousAt (fun p : ℝ × ℝ => G r s p.1 p.2 / (r.factorial * s.factorial))
      (x₀, y₀) := hc.div_const _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hd.and (Metric.tendsto_nhds.1 hc' ε hε))
  have hbox {p q : ℝ} (hp : p ∈ Metric.ball x₀ δ) (hq : q ∈ Metric.ball y₀ δ) :
      (p, q) ∈ Metric.ball (x₀, y₀) δ := by
    rw [← ball_prod_same]; exact ⟨hp, hq⟩
  have o1 : (Metric.ball x₀ δ).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have o2 : (Metric.ball y₀ δ).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have ex : ∀ᶠ a in l, ∀ i ∈ S, x a i ∈ Metric.ball x₀ δ :=
    (Filter.eventually_all_finset S).2 fun i hi => hx i hi (Metric.ball_mem_nhds _ hδ)
  have ey : ∀ᶠ a in l, ∀ j ∈ T, y a j ∈ Metric.ball y₀ δ :=
    (Filter.eventually_all_finset T).2 fun j hj => hy j hj (Metric.ball_mem_nhds _ hδ)
  filter_upwards [ex, ey, hxi, hyi] with a h1 h2 h3 h4
  rw [divDiff_comm]
  obtain ⟨η, hη, e1⟩ := exists_divDiff_eq hT h4 h2
    (F := fun j y' => divDiff S (x a) fun x' => G 0 j x' y') fun j hj y' hy' =>
      hasDerivAt_divDiff fun i hi => (hball _ (hbox (h1 i hi) hy')).1.1 j hj
  obtain ⟨ξ, hξ, e2⟩ := exists_divDiff_eq hS h3 h1 (F := fun i x' => G i s x' η)
    fun i hi x' hx' => (hball _ (hbox hx' hη)).1.2 i hi
  rw [e1, e2, div_div]
  exact (hball _ (hbox hξ hη)).2

/-- **The order of differentiation does not matter** when the derivatives in both orders exist near
the point and the final ones are continuous at it. -/
theorem MixedDerivAt.eq_swap {G H : ℕ → ℕ → ℝ → ℝ → ℝ} {r s : ℕ} {x₀ y₀ : ℝ}
    (hG : MixedDerivAt G r s x₀ y₀) (hH : MixedDerivAt H s r y₀ x₀)
    (h0 : ∀ x y, G 0 0 x y = H 0 0 y x) : G r s x₀ y₀ = H s r y₀ x₀ := by
  have ht (z : ℝ) (n : ℕ) (i : Fin (n + 1)) :
      Tendsto (fun a : ℝ => z + a * (i : ℕ)) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun a : ℝ => z + a * (i : ℕ)) (𝓝 0) (𝓝 (z + 0 * (i : ℕ))) :=
      (Continuous.tendsto (by fun_prop) _)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hinj (z : ℝ) (n : ℕ) : ∀ᶠ a : ℝ in 𝓝[>] 0,
      InjOn (fun i : Fin (n + 1) => z + a * (i : ℕ)) (Finset.univ : Finset (Fin (n + 1))) := by
    filter_upwards [self_mem_nhdsWithin] with a ha i _ j _ hij
    have ha : (0 : ℝ) < a := ha
    have := mul_left_cancel₀ ha.ne' (add_left_cancel hij)
    exact Fin.ext (by exact_mod_cast this)
  have l1 := hG.tendsto_divDiff (S := (Finset.univ : Finset (Fin (r + 1))))
    (T := (Finset.univ : Finset (Fin (s + 1)))) (by simp) (by simp) (fun i _ => ht x₀ r i)
    (fun j _ => ht y₀ s j) (hinj x₀ r) (hinj y₀ s)
  have l2 := hH.tendsto_divDiff (S := (Finset.univ : Finset (Fin (s + 1))))
    (T := (Finset.univ : Finset (Fin (r + 1)))) (by simp) (by simp) (fun i _ => ht y₀ s i)
    (fun j _ => ht x₀ r j) (hinj y₀ s) (hinj x₀ r)
  have l3 := l2.congr fun a => (divDiff_comm _ _ _ _ (fun y x => H 0 0 y x))
  simp only [← h0] at l3
  have := tendsto_nhds_unique l1 l3
  have h1 : ((r.factorial : ℝ)) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have h2 : ((s.factorial : ℝ)) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  field_simp at this
  exact this

end

end SGF

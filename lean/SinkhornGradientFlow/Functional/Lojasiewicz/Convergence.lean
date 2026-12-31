module
public import SinkhornGradientFlow.Functional.Lojasiewicz.Gradient
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Calculus.Morse.Lojasiewicz

/-!
# Convergence of bounded descent orbits of analytic functions

The finite-length argument at l. 8277 of the manuscript, for the discrete scheme and for the
gradient flow of a real analytic function on a finite-dimensional space.
-/

public section

open Filter Topology Set
open scoped Gradient

namespace SGF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ}

/-- Along a bounded orbit whose energies tend to `e`, the gradient inequality holds from some time
on with common constants. -/
theorem eventually_mul_rpow_le_norm_gradient {κ : Type*} {l : Filter κ} {X : κ → E} {e R : ℝ}
    (hf : ∀ x, AnalyticAt ℝ f x) (hR : ∀ᶠ k in l, ‖X k‖ ≤ R)
    (he : Tendsto (fun k => f (X k)) l (𝓝 e)) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ c > 0, ∀ᶠ k in l, c * |f (X k) - e| ^ (1 - θ) ≤ ‖∇ f (X k)‖ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hB := isCompact_closedBall (0 : E) R
  obtain ⟨θ, hθ, c, hc, h⟩ := exists_mul_rpow_le_norm_gradient_of_isCompact
    (hB.inter_right (isClosed_eq hfc continuous_const : IsClosed {x | f x = e}))
    (fun x _ => hf x) (fun x hx => hx.2)
  refine ⟨θ, hθ, c, hc, ?_⟩
  obtain ⟨U, hU, hKU, hUi⟩ := mem_nhdsSet_iff_exists.1 h
  -- away from the level set the energy stays away from `e`
  have hC : IsClosed (f '' (Metric.closedBall 0 R \ U)) := ((hB.diff hU).image hfc).isClosed
  have hne : e ∉ f '' (Metric.closedBall 0 R \ U) := by
    rintro ⟨x, hx, hxe⟩
    exact hx.2 (hKU ⟨hx.1, hxe⟩)
  filter_upwards [he.eventually (hC.isOpen_compl.mem_nhds hne), hR] with k h1 h2
  refine hUi ?_
  by_contra h3
  exact h1 ⟨X k, ⟨by simpa using h2, h3⟩, rfl⟩

/-- **Discrete orbits.** A bounded sequence along which an analytic function decreases by at least
`a ‖∇ f (X k)‖ ‖X (k + 1) - X k‖`, and which is constant once the function is, converges. -/
theorem exists_tendsto_of_descent {X : ℕ → E} {a R : ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (hR : ∀ k, ‖X k‖ ≤ R) (ha : 0 < a)
    (hdesc : ∀ k, a * ‖∇ f (X k)‖ * ‖X (k + 1) - X k‖ ≤ f (X k) - f (X (k + 1)))
    (hstop : ∀ k, f (X (k + 1)) = f (X k) → X (k + 1) = X k) :
    ∃ x, Tendsto X atTop (𝓝 x) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hanti : Antitone fun k => f (X k) := antitone_nat_of_succ_le fun k => by
    have := hdesc k
    have h0 : 0 ≤ a * ‖∇ f (X k)‖ * ‖X (k + 1) - X k‖ := by positivity
    linarith
  obtain ⟨b, hb⟩ := ((isCompact_closedBall (0 : E) R).image hfc).bddBelow
  have hbdd : BddBelow (range fun k => f (X k)) :=
    ⟨b, by rintro _ ⟨k, rfl⟩; exact hb ⟨X k, by simpa using hR k, rfl⟩⟩
  have he := tendsto_atTop_ciInf hanti hbdd
  set e := ⨅ k, f (X k) with hedef
  have hge (k : ℕ) : e ≤ f (X k) := ciInf_le hbdd k
  obtain ⟨θ, hθ, c, hc, h⟩ := eventually_mul_rpow_le_norm_gradient hf (.of_forall hR) he
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  -- one step is bounded by the decrease of a power of the excess energy
  have hstep : ∀ k ≥ K, a * c * θ * ‖X (k + 1) - X k‖ ≤
      (f (X k) - e) ^ θ - (f (X (k + 1)) - e) ^ θ := by
    intro k hk
    have h0 : 0 ≤ f (X (k + 1)) - e := sub_nonneg.2 (hge _)
    rcases (sub_nonneg.2 (hge k)).eq_or_lt with h1 | h1
    · have h2 : f (X (k + 1)) = f (X k) :=
        le_antisymm (hanti (Nat.le_succ k)) (by linarith [hge (k + 1)])
      rw [hstop k h2]; simp
    · set s := f (X k) - e with hs
      set s' := f (X (k + 1)) - e with hs'
      have h2 : s' ^ θ ≤ s ^ θ * (1 + θ * (s' / s - 1)) := by
        have h3 := _root_.rpow_one_add_le_one_add_mul_self (s := s' / s - 1)
          (by linarith [div_nonneg h0 h1.le]) hθ.1.le hθ.2.le
        rw [add_sub_cancel, Real.div_rpow h0 h1.le, div_le_iff₀ (Real.rpow_pos_of_pos h1 _)] at h3
        linarith
      have h3 : s ^ θ = s ^ (θ - 1) * s := by
        rw [← Real.rpow_add_one h1.ne', sub_add_cancel]
      have h4 : θ * s ^ (θ - 1) * (s - s') ≤ s ^ θ - s' ^ θ := by
        have : s ^ θ * (1 + θ * (s' / s - 1)) = s ^ θ - θ * s ^ (θ - 1) * (s - s') := by
          rw [h3]; field_simp; ring
        linarith
      refine le_trans ?_ h4
      have h5 := hK k hk
      rw [abs_of_pos h1] at h5
      have h6 : s ^ (θ - 1) * s ^ (1 - θ) = 1 := by
        rw [← Real.rpow_add h1]; simp
      have h7 : a * (c * s ^ (1 - θ)) * ‖X (k + 1) - X k‖ ≤ s - s' :=
        le_trans (by gcongr) ((hdesc k).trans_eq (by rw [hs, hs']; ring))
      calc a * c * θ * ‖X (k + 1) - X k‖
          = θ * s ^ (θ - 1) * (a * (c * s ^ (1 - θ)) * ‖X (k + 1) - X k‖) := by
            linear_combination (-(a * c * θ * ‖X (k + 1) - X k‖)) * h6
        _ ≤ _ := by
            have := hθ.1
            gcongr
  have hp : 0 < a * c * θ := mul_pos (mul_pos ha hc) hθ.1
  have hsum : Summable fun k => dist (X (k + K)) (X (k + 1 + K)) := by
    refine summable_of_sum_range_le (c := (f (X K) - e) ^ θ / (a * c * θ))
      (fun _ => dist_nonneg) fun n => ?_
    rw [le_div_iff₀ hp, Finset.sum_mul]
    calc _ ≤ ∑ k ∈ Finset.range n, ((f (X (k + K)) - e) ^ θ - (f (X (k + 1 + K)) - e) ^ θ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := hstep (k + K) (Nat.le_add_left _ _)
          rw [dist_comm, dist_eq_norm, mul_comm, show k + 1 + K = k + K + 1 by ring]
          exact this
      _ = (f (X K) - e) ^ θ - (f (X (n + K)) - e) ^ θ := by
          rw [Finset.sum_range_sub' fun k => (f (X (k + K)) - e) ^ θ]
          simp
      _ ≤ _ := sub_le_self _ (Real.rpow_nonneg (sub_nonneg.2 (hge _)) _)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  exact ⟨x, (tendsto_add_atTop_iff_nat K).1 hx⟩

/-- **The gradient flow.** A bounded solution of `X' = -∇ f (X)` on a half-line converges. -/
theorem exists_tendsto_of_gradientFlow {X : ℝ → E} {t₀ R : ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    (hX : IsIntegralCurveOn X (fun _ x => -∇ f x) (Ici t₀)) (hR : ∀ t ≥ t₀, ‖X t‖ ≤ R) :
    ∃ x, Tendsto X atTop (𝓝 x) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hanti := hX.antitoneOn_comp_neg_gradient (convex_Ici t₀) fun t _ => (hf _).differentiableAt
  obtain ⟨b, hb⟩ := ((isCompact_closedBall (0 : E) R).image hfc).bddBelow
  have hbt : ∀ t ≥ t₀, b ≤ f (X t) := fun t ht => hb ⟨X t, by simpa using hR t ht, rfl⟩
  -- the energies converge to their infimum
  set Y : ℝ → ℝ := fun t => f (X (max t t₀)) with hY
  have hYa : Antitone Y := fun s t hst =>
    hanti (le_max_right s t₀) (le_max_right t t₀) (max_le_max_right t₀ hst)
  have hYb : BddBelow (range Y) := ⟨b, by rintro _ ⟨t, rfl⟩; exact hbt _ (le_max_right _ _)⟩
  have hYe := tendsto_atTop_ciInf hYa hYb
  set e := ⨅ t, Y t with he
  have hYX : ∀ t ≥ t₀, Y t = f (X t) := fun t ht => by simp only [hY, max_eq_left ht]
  have hge : ∀ t ≥ t₀, e ≤ f (X t) := fun t ht => hYX t ht ▸ ciInf_le hYb t
  have hlim : Tendsto (fun t => f (X t)) atTop (𝓝 e) :=
    hYe.congr' ((eventually_ge_atTop t₀).mono fun t ht => hYX t ht)
  obtain ⟨θ, hθ, c, hc, h⟩ := eventually_mul_rpow_le_norm_gradient hf
    ((eventually_ge_atTop t₀).mono hR) hlim
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop t₀))
  have hTt : t₀ ≤ T := (hT T le_rfl).2
  obtain ⟨x, hx, -⟩ := (hX.mono (Ici_subset_Ici.2 hTt)).exists_tendsto_atTop_of_lojasiewicz
    (b := e) (c := c) (θ := 1 - θ) (fun t _ => (hf _).differentiableAt) hc (by linarith [hθ.1])
    (fun t ht => hge t (hTt.trans ht)) fun t ht => by
      have := (hT t ht).1
      rwa [abs_of_nonneg (sub_nonneg.2 (hge t (hTt.trans ht)))] at this
  exact ⟨x, hx⟩

end SGF

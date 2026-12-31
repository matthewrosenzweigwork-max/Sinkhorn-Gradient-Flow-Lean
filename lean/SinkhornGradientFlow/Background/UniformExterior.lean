module
public import SinkhornGradientFlow.Background.ResidualBound
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # The exterior and the residual estimate, uniformly in the contraction

Support for Lemma 8.3 (manuscript, Section 8.2, "Truncation of the array", lines 10142 to 10215). The norm `α < 1` of `A`
tends to one there, so the constants must not depend on it. At distance `x ≥ δ` from the point the weight grows at most
like `exp ((x - δ + 1)²/2)`, which gains `exp (-δ²/8 - x)` against the Gaussian. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF

/-- the heat integral of a weight that is small in a ball and controlled outside, uniformly in the contraction -/
theorem exists_exterior_unif (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (n : ℕ) : ∃ B > 0, ∀ a : ℝ, 0 ≤ a → a < 1 → ∀ (χ : V → ℝ), Measurable χ →
    ∀ (b₁ b₂ R δ : ℝ), 0 ≤ b₁ → 0 ≤ b₂ → 4 ≤ δ → (∀ w, ‖w‖ ≤ R → |χ w| ≤ b₁) →
      (∀ w, R < ‖w‖ → |χ w| ≤ b₂ * Real.exp ((max (a * ‖w‖ - R) 0 + 1) ^ 2 / 2)) → ∀ y : V, ‖y‖ + δ ≤ R →
        ‖iteratedFDeriv ℝ n (gconv (volume : Measure V) (fun w => w) χ) y‖ ≤ B * (b₁ + b₂ * Real.exp (-(δ ^ 2 / 8))) := by
  set m := n + (Module.finrank ℝ V + 1) with hm
  set r : ℝ := (Module.finrank ℝ V : ℝ) + 1 with hr
  have hJ : Integrable (fun v : V => (1 + ‖v‖) ^ (-r)) := integrable_one_add_norm (by linarith)
  set G := ∫ v : V, (1 + ‖v‖) ^ (-r) with hG
  have hG0 : 0 ≤ G := integral_nonneg fun v => by positivity
  -- the polynomial weight against `e^{-x}`
  have hpoly : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ n * Real.exp (-x) ≤ m ! * Real.exp 1 * (1 + x) ^ (-r) := fun x hx => by
    have h1 := Real.pow_div_factorial_le_exp (1 + x) (by linarith) m
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : (1 + x) ^ (-r) = ((1 + x) ^ (Module.finrank ℝ V + 1))⁻¹ := by
      rw [Real.rpow_neg (by linarith), hr]; congr 1; exact_mod_cast Real.rpow_natCast (1 + x) (Module.finrank ℝ V + 1)
    rw [h2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = (1 + x) ^ m * Real.exp (-x) := by rw [hm, pow_add]; ring
      _ ≤ Real.exp (1 + x) * m ! * Real.exp (-x) := by gcongr
      _ = m ! * (Real.exp (1 + x) * Real.exp (-x)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring_nf
  refine ⟨2 ^ n * n ! * (m ! * Real.exp 1 * Real.exp 1 * (G + 1)), by positivity,
    fun a ha0 ha χ hχ b₁ b₂ R δ hb₁ hb₂ hδ hin hout y hy => ?_⟩
  have hR : 0 ≤ R := by linarith [norm_nonneg y]
  have hyR : ‖y‖ ≤ R := by linarith
  have hall : ∀ w, |χ w| ≤ (b₁ + b₂) * Real.exp ((a * ‖w‖ + 1) ^ 2 / 2) := fun w => by
    have h1 : 1 ≤ Real.exp ((a * ‖w‖ + 1) ^ 2 / 2) := Real.one_le_exp (by positivity)
    rcases le_or_gt ‖w‖ R with h | h
    · calc _ ≤ b₁ := hin w h
        _ ≤ (b₁ + b₂) * 1 := by linarith
        _ ≤ _ := by gcongr
    · have h2 : 0 ≤ max (a * ‖w‖ - R) 0 := le_max_right _ _
      have h3 : max (a * ‖w‖ - R) 0 ≤ a * ‖w‖ := max_le (by linarith) (by positivity)
      calc _ ≤ b₂ * Real.exp ((max (a * ‖w‖ - R) 0 + 1) ^ 2 / 2) := hout w h
        _ ≤ _ := by gcongr; linarith
  have htail := hasTail_volume ha0 ha hχ hall
  refine (norm_iteratedFDeriv_gconv_le htail n y).trans ?_
  set c := b₁ + b₂ * Real.exp (-(δ ^ 2 / 8)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ w, (1 + ‖w - y‖) ^ n * (gauss (y - w) * ‖χ w‖) ≤
      m ! * Real.exp 1 * Real.exp 1 * c * (1 + ‖w - y‖) ^ (-r) := by
    intro w
    set x := ‖w - y‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    have hgx : gauss (y - w) = Real.exp (-(x ^ 2 / 2)) := by rw [gauss_sub_comm, gauss]
    have key : gauss (y - w) * ‖χ w‖ ≤ Real.exp 1 * c * Real.exp (-x) := by
      rw [hgx, Real.norm_eq_abs]
      rcases le_or_gt ‖w‖ R with h | h
      · calc _ ≤ Real.exp (1 + -x) * b₁ := by
              gcongr
              · nlinarith [sq_nonneg (x - 1)]
              · exact hin w h
          _ = Real.exp 1 * b₁ * Real.exp (-x) := by rw [Real.exp_add]; ring
          _ ≤ _ := by gcongr; rw [hc]; exact le_add_of_nonneg_right (by positivity)
      · have hwx : ‖w‖ ≤ x + ‖y‖ := by
          have := norm_add_le (w - y) y; rwa [sub_add_cancel] at this
        have hδx : δ ≤ x := by linarith
        have h5 : max (a * ‖w‖ - R) 0 ≤ x - δ := by
          refine max_le ?_ (by linarith)
          have : a * ‖w‖ ≤ 1 * ‖w‖ := by gcongr
          linarith
        have h6 : 0 ≤ max (a * ‖w‖ - R) 0 := le_max_right _ _
        have h7 : -(x ^ 2 / 2) + (max (a * ‖w‖ - R) 0 + 1) ^ 2 / 2 ≤ -(δ ^ 2 / 8) + -x := by
          have h8 : (max (a * ‖w‖ - R) 0 + 1) ^ 2 ≤ (x - δ + 1) ^ 2 := by gcongr
          nlinarith [mul_nonneg (sub_nonneg.2 hδx) (sub_nonneg.2 hδ)]
        calc _ ≤ Real.exp (-(x ^ 2 / 2)) * (b₂ * Real.exp ((max (a * ‖w‖ - R) 0 + 1) ^ 2 / 2)) := by
              gcongr; exact hout w h
          _ = b₂ * Real.exp (-(x ^ 2 / 2) + (max (a * ‖w‖ - R) 0 + 1) ^ 2 / 2) := by rw [Real.exp_add]; ring
          _ ≤ b₂ * Real.exp (-(δ ^ 2 / 8) + -x) := by gcongr
          _ = 1 * (b₂ * Real.exp (-(δ ^ 2 / 8))) * Real.exp (-x) := by rw [Real.exp_add]; ring
          _ ≤ _ := by
              gcongr
              · exact Real.one_le_exp zero_le_one
              · rw [hc]; exact le_add_of_nonneg_left hb₁
    calc _ ≤ (1 + x) ^ n * (Real.exp 1 * c * Real.exp (-x)) := by gcongr
      _ = Real.exp 1 * c * ((1 + x) ^ n * Real.exp (-x)) := by ring
      _ ≤ Real.exp 1 * c * (m ! * Real.exp 1 * (1 + x) ^ (-r)) :=
          mul_le_mul_of_nonneg_left (hpoly x hx0) (by positivity)
      _ = _ := by ring
  have hint : Integrable fun w : V => m ! * Real.exp 1 * Real.exp 1 * c * (1 + ‖w - y‖) ^ (-r) :=
    (hJ.comp_sub_right y).const_mul _
  have h8 := integral_mono_of_nonneg (ae_of_all _ fun w => by have := gauss_pos (y - w); positivity) hint
    (ae_of_all _ hpt)
  rw [integral_const_mul, integral_sub_right_eq_self (fun v : V => (1 + ‖v‖) ^ (-r)) y] at h8
  calc _ ≤ 2 ^ n * n ! * (m ! * Real.exp 1 * Real.exp 1 * c * G) := by gcongr
    _ ≤ 2 ^ n * n ! * (m ! * Real.exp 1 * Real.exp 1 * c * (G + 1)) := by gcongr; linarith
    _ = _ := by ring

/-- the residual estimate for one array, uniformly in `A` -/
theorem exists_residual_jetLe_unif (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (n : ℕ) : ∃ B > 0, ∀ {A : V →L[ℝ] V} {α : ℝ}, 0 ≤ α → α < 1 →
      (∀ w, ‖A w‖ ≤ α * ‖w‖) → ∀ {c κ Ψ ρ Q : V → ℝ} {l C₁ m₀ e₁ e₂ S D R δ : ℝ},
      4 ≤ δ → ResidualData n α c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ → ∀ z, ‖A z‖ + δ ≤ R →
        JetLe n (fun z => factorRatio A c κ ρ z - 1 - l * Q (A z)) z
          (residualBound n B (gaussConst V) 0 l C₁ m₀ e₁ e₂ S D δ) := by
  have hex : ∀ j : ℕ, _ := fun j => exists_exterior_unif V j
  choose B hB hb using hex
  refine ⟨∑ j ∈ Finset.range (n + 1), B j, Finset.sum_pos (fun j _ => hB j) ⟨0, by simp⟩, ?_⟩
  intro A α hα0 hα1 hA c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ hδ4 h z hz
  have hpos := h.pos
  have htail := h.hasTail hα0 hα1 hA
  have hnum := h.contDiff_num hα0 hα1 hA
  obtain ⟨⟨hc, hκ, hΨ, hρ, hQ⟩, ⟨hcC, hκC, hH⟩, ⟨⟨hm, hm1, hD, hδ, hR⟩, hlow⟩, hjet⟩ := h
  have hR0 : 0 ≤ R := by nlinarith [norm_nonneg (A z)]
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hcC 0)
  have hAn : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun w =>
    (hA w).trans (mul_le_mul_of_nonneg_right hα1.le (norm_nonneg _))
  obtain ⟨j1, j2, j3, j4⟩ := hjet (A z) hz
  have he₁ := j1.nonneg
  have hg := gaussConst_pos (V := V)
  have hcont : Continuous (truncError A c κ ρ) := by
    have h1 := hκ.continuous
    have h2 := hρ.continuous
    unfold truncError
    exact continuous_const.mul (hc.mul (Continuous.div (by fun_prop) (by fun_prop) fun w => (hpos _).ne'))
  have herr := exists_abs_truncError_le hα1 hA hC₁ hm he₁ hα0 hcC hκC hlow
    fun y hy => (hjet y (by linarith)).1.abs_le
  set b₁ := gaussConst V * (C₁ * (e₁ * (Real.exp (1 / 2) / m₀)))
  set b₂ := gaussConst V * (C₁ * (C₁ / m₀ + 1))
  have hext : JetLe n (gconv (volume : Measure V) (fun w => w) (truncError A c κ ρ)) (A z)
      ((∑ j ∈ Finset.range (n + 1), B j) * (b₁ + b₂ * Real.exp (-((1 - (0 : ℝ) ^ 2) / 8 * δ ^ 2)))) := by
    intro j hj
    rw [show (1 - (0 : ℝ) ^ 2) / 8 * δ ^ 2 = δ ^ 2 / 8 by ring]
    refine (hb j α hα0 hα1 _ hcont.measurable b₁ b₂ R δ (by positivity) (by positivity) hδ4 (fun w hw => (herr w).1 hw)
      (fun w _ => (herr w).2) (A z) hz).trans ?_
    gcongr
    exact Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_range.2 (by omega))
  have hN : JetLe n (residualNum A c κ ρ Q l) (A z) (e₁ + |l| * (2 ^ n * S * e₂) +
      (∑ j ∈ Finset.range (n + 1), B j) * (b₁ + b₂ * Real.exp (-((1 - (0 : ℝ) ^ 2) / 8 * δ ^ 2)))) := by
    have e : residualNum A c κ ρ Q l = fun y => (κ y - ρ y) + l * (Q y * (Ψ y - ρ y)) +
        gconv (volume : Measure V) (fun w => w) (truncError A c κ ρ) y :=
      funext fun y => residualNum_eq hc hcC hpos htail hH y
    rw [e]
    have k1 := hκ.sub hρ
    have k2 := hΨ.sub hρ
    exact (j1.add ((j4.mul j2 hQ k2).const_mul l (hQ.mul k2)) k1 (contDiff_const.mul (hQ.mul k2))).add hext
      (k1.add (contDiff_const.mul (hQ.mul k2))) (contDiff_gconv htail)
  have hmρ : m₀ * Real.exp (-(1 / 2)) ≤ ρ (A z) := by
    have h1 := hlow (A z)
    rwa [max_eq_right (by linarith), zero_add, one_pow] at h1
  have hm' : m₀ * Real.exp (-(1 / 2)) ≤ 1 :=
    (mul_le_mul hm1 (Real.exp_le_one_iff.2 (by norm_num)) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have hq := (hN.div j3 hnum hρ hpos (by positivity) hm' hmρ hD).comp_clm A le_rfl hAn (by
    simp_rw [div_eq_mul_inv]; exact hnum.mul (contDiff_inv_of_pos hρ hpos))
  have e2 : (fun z => factorRatio A c κ ρ z - 1 - l * Q (A z)) =
      fun z => residualNum A c κ ρ Q l (A z) / ρ (A z) := by
    funext z
    have := (hpos (A z)).ne'
    rw [factorRatio, residualNum]; field_simp
  rw [e2]
  rwa [one_pow, mul_one] at hq
end SGF

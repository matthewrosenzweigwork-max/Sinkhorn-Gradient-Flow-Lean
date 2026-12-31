module
public import SinkhornGradientFlow.Background.Residual
public import SinkhornGradientFlow.Background.Jets
public import SinkhornGradientFlow.Background.Rates

/-! # The residual estimate

Support for Proposition 5.5 (manuscript, Section 5.4, (eq:residual), line 6560). The quotient of the two Laplace factors is
`1 + ℓ Q` up to an error that is bounded with all derivatives up to order `n`. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace ENNReal NNReal Nat Real
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- the quotient `F/G` of the two Laplace factors at the point `z`, in the variable `y = A z` -/
def factorRatio (A : V →L[ℝ] V) (c κ ρ : V → ℝ) (z : V) : ℝ := heat 1 (truncFactor A c κ ρ) (A z) / ρ (A z)

/-- the functions of one array and the bounds that enter the residual -/
def ResidualData (n : ℕ) (α : ℝ) (c κ Ψ ρ Q : V → ℝ) (l C₁ m₀ e₁ e₂ S D R δ : ℝ) : Prop :=
  (Continuous c ∧ ContDiff ℝ ∞ κ ∧ ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ Q) ∧
  ((∀ w, |c w| ≤ C₁) ∧ (∀ w, |κ w| ≤ C₁) ∧ (∀ y, heat 1 c y = κ y + l * (Q y * Ψ y))) ∧
  ((0 < m₀ ∧ m₀ ≤ 1 ∧ 1 ≤ D ∧ 0 ≤ δ ∧ α * R + δ ≤ R) ∧
    ∀ y, m₀ * Real.exp (-((max (‖y‖ - R) 0 + 1) ^ 2 / 2)) ≤ ρ y) ∧
  (∀ y, ‖y‖ + δ ≤ R → JetLe n (fun y => κ y - ρ y) y e₁ ∧ JetLe n (fun y => Ψ y - ρ y) y e₂ ∧ JetLe n ρ y D ∧
    JetLe n Q y S)

/-- the bound of the residual -/
def residualBound (n : ℕ) (B g α l C₁ m₀ e₁ e₂ S D δ : ℝ) : ℝ :=
  2 ^ n * (e₁ + |l| * (2 ^ n * S * e₂) + B * (g * (C₁ * (e₁ * (Real.exp (1 / 2) / m₀))) +
    g * (C₁ * (C₁ / m₀ + 1)) * Real.exp (-((1 - α ^ 2) / 8 * δ ^ 2)))) *
    (n ! * (n ! * (m₀ * Real.exp (-(1 / 2)))⁻¹ ^ (n + 1)) * D ^ n)

theorem ResidualData.pos {n : ℕ} {α : ℝ} {c κ Ψ ρ Q : V → ℝ} {l C₁ m₀ e₁ e₂ S D R δ : ℝ}
    (h : ResidualData n α c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ) (y : V) : 0 < ρ y :=
  lt_of_lt_of_le (mul_pos h.2.2.1.1.1 (Real.exp_pos _)) (h.2.2.1.2 y)

theorem ResidualData.hasTail {n : ℕ} {A : V →L[ℝ] V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖)
    {c κ Ψ ρ Q : V → ℝ} {l C₁ m₀ e₁ e₂ S D R δ : ℝ} (h : ResidualData n α c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ) :
    HasTail (volume : Measure V) (fun w => w) (truncError A c κ ρ) := by
  have hpos := h.pos
  obtain ⟨⟨hc, hκ, -, hρ, -⟩, ⟨hcC, hκC, -⟩, ⟨⟨hm, -, -, hδ, hR⟩, hlow⟩, hjet⟩ := h
  have hR0 : 0 ≤ R := by nlinarith
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (hcC 0)
  have he₁ : 0 ≤ e₁ := (hjet 0 (by rw [norm_zero]; nlinarith)).1.nonneg
  have hcont : Continuous (truncError A c κ ρ) := by
    have h1 := hκ.continuous
    have h2 := hρ.continuous
    unfold truncError
    refine continuous_const.mul (hc.mul (Continuous.div (by fun_prop) (by fun_prop) fun w => (hpos _).ne'))
  refine hasTail_volume hα0 hα1 hcont.measurable (B := gaussConst V * (C₁ * (C₁ / m₀ + 1))) fun w => ?_
  refine (exists_abs_truncError_le hα1 hA hC₁ hm he₁ hα0 hcC hκC hlow
    (fun y hy => (hjet y (by linarith)).1.abs_le) w).2.trans ?_
  have hg := gaussConst_pos (V := V)
  have h3 : max (α * ‖w‖ - R) 0 ≤ α * ‖w‖ := max_le (by linarith) (by positivity)
  have h4 : 0 ≤ max (α * ‖w‖ - R) 0 := le_max_right _ _
  gcongr

theorem ResidualData.contDiff_num {n : ℕ} {A : V →L[ℝ] V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖) {c κ Ψ ρ Q : V → ℝ} {l C₁ m₀ e₁ e₂ S D R δ : ℝ}
    (h : ResidualData n α c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ) : ContDiff ℝ ∞ (residualNum A c κ ρ Q l) := by
  have ht := h.hasTail hα0 hα1 hA
  have e : residualNum A c κ ρ Q l = fun y => (κ y - ρ y) + l * (Q y * (Ψ y - ρ y)) +
      gconv (volume : Measure V) (fun w => w) (truncError A c κ ρ) y :=
    funext fun y => residualNum_eq h.1.1 h.2.1.1 h.pos ht h.2.1.2.2 y
  rw [e]
  obtain ⟨⟨-, hκ, hΨ, hρ, hQ⟩, -⟩ := h
  exact ((hκ.sub hρ).add (contDiff_const.mul (hQ.mul (hΨ.sub hρ)))).add (contDiff_gconv ht)

/-- the residual estimate for one array -/
theorem exists_residual_jetLe (n : ℕ) {A : V →L[ℝ] V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hA : ∀ w, ‖A w‖ ≤ α * ‖w‖) : ∃ B > 0, ∀ {c κ Ψ ρ Q : V → ℝ} {l C₁ m₀ e₁ e₂ S D R δ : ℝ},
      ResidualData n α c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ → ∀ z, ‖A z‖ + δ ≤ R →
        JetLe n (fun z => factorRatio A c κ ρ z - 1 - l * Q (A z)) z
          (residualBound n B (gaussConst V) α l C₁ m₀ e₁ e₂ S D δ) := by
  have hex : ∀ j : ℕ, _ := fun j => exists_exterior_le (V := V) j hα0 hα1
  choose B hB hb using hex
  refine ⟨∑ j ∈ Finset.range (n + 1), B j, Finset.sum_pos (fun j _ => hB j) ⟨0, by simp⟩, ?_⟩
  intro c κ Ψ ρ Q l C₁ m₀ e₁ e₂ S D R δ h z hz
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
      ((∑ j ∈ Finset.range (n + 1), B j) * (b₁ + b₂ * Real.exp (-((1 - α ^ 2) / 8 * δ ^ 2)))) := by
    intro j hj
    refine (hb j _ hcont.measurable b₁ b₂ R δ (by positivity) (by positivity) hδ (fun w hw => (herr w).1 hw)
      (fun w _ => (herr w).2) (A z) hz).trans ?_
    gcongr
    exact Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_range.2 (by omega))
  have hN : JetLe n (residualNum A c κ ρ Q l) (A z) (e₁ + |l| * (2 ^ n * S * e₂) +
      (∑ j ∈ Finset.range (n + 1), B j) * (b₁ + b₂ * Real.exp (-((1 - α ^ 2) / 8 * δ ^ 2)))) := by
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
    mul_le_one₀ hm1 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by norm_num))
  have hq := (hN.div j3 hnum hρ hpos (by positivity) hm' hmρ hD).comp_clm A le_rfl hAn (by
    simp_rw [div_eq_mul_inv]; exact hnum.mul (contDiff_inv_of_pos hρ hpos))
  have e2 : (fun z => factorRatio A c κ ρ z - 1 - l * Q (A z)) =
      fun z => residualNum A c κ ρ Q l (A z) / ρ (A z) := by
    funext z
    have := (hpos (A z)).ne'
    rw [factorRatio, residualNum]; field_simp
  rw [e2]
  rwa [one_pow, mul_one] at hq

/-- the exponential rate of the residual -/
theorem rate_residualBound {ι : Type*} {L : Filter ι} {a : ι → ℝ} (ha : Tendsto a L (𝓝[>] 0)) (n : ℕ) {B g α C₁ : ℝ}
    (hα : α ^ 2 < 1) {l m₀ e₁ e₂ S D δ : ι → ℝ} {s s₁ s₂ sl sS Δ : ℝ} (hl : Rate L a sl l) (hm : Rate L a 0 fun i => (m₀ i)⁻¹)
    (h1 : Rate L a s₁ e₁) (h2 : Rate L a s₂ e₂) (hS : Rate L a sS S) (hD : Rate L a 0 D)
    (hΔ : 0 ≤ Δ) (hδ : ∀ᶠ i in L, Δ / a i ≤ δ i) (hs1 : s ≤ s₁) (hs2 : s ≤ sl + (sS + s₂))
    (hs3 : s ≤ (1 - α ^ 2) / 8 * Δ ^ 2) :
    Rate L a s fun i => residualBound n B g α (l i) C₁ (m₀ i) (e₁ i) (e₂ i) (S i) (D i) (δ i) := by
  have r1 : Rate L a s e₁ := h1.mono hs1
  have r2 : Rate L a s fun i => |l i| * (2 ^ n * S i * e₂ i) := by
    have h3 : Rate L a sl fun i => |l i| := hl.of_le (.of_forall fun i => by rw [abs_abs])
    exact (h3.mul ((hS.const_mul ha _).mul h2)).mono hs2
  have r3 : Rate L a s fun i => g * (C₁ * (e₁ i * (Real.exp (1 / 2) / m₀ i))) := by
    have h3 := r1.mul (hm.const_mul ha (Real.exp (1 / 2)))
    rw [add_zero] at h3
    exact ((h3.const_mul ha C₁).const_mul ha g)
  have r4 : Rate L a s fun i => Real.exp (-((1 - α ^ 2) / 8 * δ i ^ 2)) := by
    refine ((rate_exp ((1 - α ^ 2) / 8 * Δ ^ 2)).mono hs3).of_le ?_
    filter_upwards [hδ, eventually_pos ha] with i h3 h4
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff, mul_div_assoc,
      ← div_pow]
    have : 0 < 1 - α ^ 2 := by linarith
    gcongr
  have r5 : Rate L a s fun i => g * (C₁ * (C₁ / m₀ i + 1)) * Real.exp (-((1 - α ^ 2) / 8 * δ i ^ 2)) := by
    have h3 := ((((hm.const_mul ha C₁).add (rate_const ha 1) ha).const_mul ha C₁).const_mul ha g).mul r4
    rwa [zero_add] at h3
  have r6 : Rate L a 0 fun i => (n ! * (n ! * (m₀ i * Real.exp (-(1 / 2)))⁻¹ ^ (n + 1)) * D i ^ n : ℝ) := by
    have h3 : Rate L a 0 fun i => (m₀ i * Real.exp (-(1 / 2)))⁻¹ := by
      have := hm.const_mul ha (Real.exp (-(1 / 2)))⁻¹
      refine this.of_le (.of_forall fun i => ?_)
      rw [mul_inv, mul_comm]
    have h4 := (((h3.pow_zero_rate ha (n + 1)).const_mul ha (n !)).const_mul ha (n !)).mul (hD.pow_zero_rate ha n)
    rwa [zero_add] at h4
  have h7 := ((((r1.add r2 ha).add ((r3.add r5 ha).const_mul ha B) ha).const_mul ha (2 ^ n))).mul r6
  rwa [add_zero] at h7
end SGF

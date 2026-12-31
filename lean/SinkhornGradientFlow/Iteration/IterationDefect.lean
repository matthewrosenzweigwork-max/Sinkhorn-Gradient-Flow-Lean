module
public import SinkhornGradientFlow.Defs.Shared
public import SinkhornGradientFlow.Defs.Flow
public import SinkhornGradientFlow.Defs.Particles
public import SinkhornGradientFlow.DefsB.Thms
public import SinkhornGradientFlow.DefsB.Keys
public import SinkhornGradientFlow.DefsB.Rest1
import SinkhornGradientFlow.Iteration.DefectAverage
import SinkhornGradientFlow.Iteration.DefectForm
import SinkhornGradientFlow.Iteration.DivAverage
import SinkhornGradientFlow.Iteration.DivProduct
import SinkhornGradientFlow.Iteration.Speed

/-! Proposition 7.3 of the manuscript (`ng:euler`; statement in lines 9250–9270, proof in lines 9367–9433). -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace
noncomputable section
namespace SGF
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem iteration_defect (d : ℕ) [NeZero d] (ε : Coeff) : ∃ b c₀ C h₀ : ℝ, 0 < b ∧ 0 < c₀ ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧
    ∀ (γ p : PTwo (E d)) (U : E d → ℝ) (e : OrthonormalBasis (Fin d) ℝ (E d)) (β ρ : Fin d → ℝ),
      γ.meas = stdGaussian (E d) → IsMatchedTarget ε p U → IsEigenbasis p e β →
      (∀ i, IsCorrelation ε (β i) (ρ i)) →
      let ψ := relativeScore e β U
      let J : ℝ := ∫ y, ‖ψ y‖ ^ 2 ∂p.meas
      let Q (h : ℝ) : ℕ → PTwo (E d) := iterate ε p (fun _ => h) γ
      let D (h : ℝ) (j : ℕ) : ℝ := defect ε (Q h j) p e ρ ψ
      let Avg (h : ℝ) (n : ℕ) : Prop :=
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (D h j + sinkhornDiv ε (Q h j) p) ≤
          C * (J + 1 / (n * h) + Real.exp (-c₀ / h))
      (∀ h, 0 < h → h ≤ h₀ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Real.exp (b / h) →
        Avg h n ∧ sinkhornDiv ε (Q h n) p ≤ C * (J + 1 / (n * h))) ∧
      (IsProductOfLineOrRadial p → (∀ h, 0 < h → h ≤ h₀ → ∀ n : ℕ, 1 ≤ n → Avg h n) ∧
        limsup (fun h : ℝ => limsup (fun n : ℕ =>
          (((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, D h j : ℝ) : EReal)) atTop) (𝓝[>] 0) ≤ ((ε.1 ^ 2 / 4 * J : ℝ) : EReal)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  -- the constants of the two averages of the divergence, before `δ`
  obtain ⟨a₁, A₁, η₁, ha₁, hA₁, hη₁, -, G⟩ := divergence_average d ε
  obtain ⟨a₂, A₂, η₂, ha₂, hA₂, hη₂, -, P⟩ := divergence_average_product d ε
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hθ₁', K₁⟩ := defect_average_of_divergence d ε hA₁
  obtain ⟨C₂, θ₂, hC₂, hθ₂, -, K₂⟩ := defect_average_of_divergence d ε hA₂
  obtain ⟨c₁, C₃, h₃, hc₁, hC₃, hh₃, hh₃', S⟩ := iteration_descent_speed d ε
  obtain ⟨C₄, h₄, hC₄, hh₄, R⟩ := defect_average_sharp d ε
  -- the choice of `δ`, then of `c₀`, `b` and `h₀`
  set κ := min (min θ₁ θ₂) (min η₁ η₂) with hκ
  have hκ0 : 0 < κ := by positivity
  have hs : √κ ^ 2 = κ := Real.sq_sqrt hκ0.le
  have hδ : 0 < √κ := Real.sqrt_pos.2 hκ0
  have κ1 : √κ ^ 2 ≤ θ₁ := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have κ2 : √κ ^ 2 ≤ θ₂ := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have κ3 : √κ ^ 2 ≤ η₁ := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have κ4 : √κ ^ 2 ≤ η₂ := hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set c₀ := min (a₁ * √κ ^ 2 / 4) (a₂ * √κ ^ 2 / (8 * d)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set b := min c₀ (c₁ / 2) with hb
  have hb0 : 0 < b := by positivity
  set h₀ := min (κ / (d + 1)) h₃ with hh₀
  have hh₀0 : 0 < h₀ := by positivity
  have e1 (h : ℝ) (h0 : 0 < h) (hh : h ≤ h₀) : h ≤ √κ ^ 2 ∧ d * h ≤ √κ ^ 2 ∧ h ≤ h₃ := by
    have := hh.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [hs]
    have := mul_pos hd h0
    exact ⟨by linarith, by linarith, hh.trans (min_le_right _ _)⟩
  have e2 (c h : ℝ) (h0 : 0 < h) (hc : c₀ ≤ c) : Real.exp (-c / h) ≤ Real.exp (-c₀ / h) := by gcongr
  refine ⟨b, c₀, 2 * max C₁ C₂ + C₃, h₀, hb0, hc₀0, by positivity, hh₀0, (min_le_right _ _).trans hh₃',
    fun γ p U e β ρ hγ hU he hρ => ?_⟩
  intro ψ J Q D Avg
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have up (C' : ℝ) (h0 : 0 ≤ C') (hC' : C' ≤ max C₁ C₂) (h c : ℝ) (hh : 0 < h) (hc : c₀ ≤ c) (n : ℕ) (x : ℝ)
      (hx : x ≤ C' * (J + 1 / (n * h) + Real.exp (-c / h))) : x ≤ max C₁ C₂ * (J + 1 / (n * h) + Real.exp (-c₀ / h)) :=
    hx.trans (by have := e2 c h hh hc; gcongr)
  have wk (h : ℝ) (hh : 0 < h) (n : ℕ) (x : ℝ) (hx : x ≤ max C₁ C₂ * (J + 1 / (n * h) + Real.exp (-c₀ / h))) :
      x ≤ (2 * max C₁ C₂ + C₃) * (J + 1 / (n * h) + Real.exp (-c₀ / h)) := by
    have : 0 ≤ max C₁ C₂ := by positivity
    exact hx.trans (by gcongr; linarith)
  refine ⟨fun h h0 hh n hn hnb => ?_, fun hprod => ⟨fun h h0 hh n hn => ?_, ?_⟩⟩
  · obtain ⟨g1, -, g3⟩ := e1 h h0 hh
    have hn' : (n : ℝ) ≤ Real.exp (a₁ * √κ ^ 2 / 2 / h) := by
      refine hnb.trans (Real.exp_le_exp.2 ?_)
      gcongr
      have : b ≤ a₁ * √κ ^ 2 / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have : 0 ≤ a₁ * √κ ^ 2 := by positivity
      linarith
    have av := up C₁ hC₁.le (le_max_left _ _) h _ h0 (min_le_left _ _) n _
      (K₁ γ p U e β ρ hγ hU he hρ h (√κ) h0 hδ κ1 g1 _ n hn (G γ p U hγ hU h (√κ) h0 (g1.trans κ3) hδ κ3 n hn').1)
    refine ⟨wk h h0 n _ av, ?_⟩
    have s1 (j : ℕ) : sinkhornDiv ε (Q h (j + 1)) p - sinkhornDiv ε (Q h j) p ≤ C₃ * h ^ 2 * Real.exp (-c₁ / h) := by
      have := (S γ p U hγ hU h ⟨h0, g3⟩).1 j
      have : 0 ≤ h / 2 * ∫ x, ‖velocity ε (iterate ε p (fun _ => h) γ j) p x‖ ^ 2 ∂(iterate ε p (fun _ => h) γ j).meas :=
        mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
      linarith
    have s2 : (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, sinkhornDiv ε (Q h j) p ≤
        max C₁ C₂ * (J + 1 / (n * h) + Real.exp (-c₀ / h)) := by
      refine le_trans ?_ av
      gcongr with j _
      exact le_add_of_nonneg_left (defect_nonneg ε _ p fun i => (hρ i).1.le)
    have hb1 : 2 * b ≤ c₁ := by have : b ≤ c₁ / 2 := min_le_right _ _
                                linarith
    exact last_le_of_average (S := fun j => sinkhornDiv ε (Q h j) p) (by positivity) hC₃.le h0
      (g3.trans hh₃') (min_le_left _ _) hb1 s1 hn hnb s2 hJ
  · obtain ⟨g1, g2, -⟩ := e1 h h0 hh
    exact wk h h0 n _ (up C₂ hC₂.le (le_max_right _ _) h _ h0 (min_le_right _ _) n _
      (K₂ γ p U e β ρ hγ hU he hρ h (√κ) h0 hδ κ2 g1 _ n hn (P γ p U hγ hU hprod h (√κ) h0 (g1.trans κ4) hδ κ4 g2 n).1))
  · exact limsup_limsup_le (F := fun h n => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, D h j) hh₄
      fun h h0 hh n hn => R γ p U e β ρ hγ hU he hρ hprod h h0 hh n hn

end SGF

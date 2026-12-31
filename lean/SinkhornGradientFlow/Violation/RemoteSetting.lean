module
public import SinkhornGradientFlow.Violation.Setting

/-! # The setting for the distant branch

Manuscript, Appendix B, lines 14654–14698 and 13943–13947, 14997: the assumptions at time `k` for Subsection `sc:remote`. No claim is proved here. -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF
namespace RankData

/-- the increasing branch at time `k`, centred at `x = x_*`, in a form that is preserved by reflection: l. 14092–14157 and (sc:trim). `[a,b]` is the
interval `I`, `[a',b']` its inverse `I_k` on the branch, `x ± 1/L` are `x_±` -/
structure Centre (c C : ℝ) (q ν : PTwo ℝ) (h m L a b a' b' x : ℝ) : Prop where
  half : x - (2 * L)⁻¹ ≤ a' ∧ a' ≤ b' ∧ b' ≤ x + (2 * L)⁻¹
  image : mapT q ν h a' = a ∧ mapT q ν h b' = b
  slope : ∀ z, |z - x| ≤ L⁻¹ → c * L ^ 2 ≤ deriv (mapT q ν h) z ∧ |selfDisp q z| ≤ C
  trim : a - C ≤ mapH q ν h x ∧ mapH q ν h x ≤ b + C
  ends : c * L ≤ mapH q ν h (x + L⁻¹) - b ∧ c * L ≤ a - mapH q ν h (x - L⁻¹)
  right : ∀ y, x + L⁻¹ ≤ y → c * L ≤ condMean unitCoeff q ν y - condMean unitCoeff q ν x
  left : ∀ y, y ≤ x - L⁻¹ → c * L ≤ condMean unitCoeff q ν x - condMean unitCoeff q ν y
  other : q.meas.real {z | z < x - L⁻¹ ∧ a ≤ mapT q ν h z} + q.meas.real {z | x + L⁻¹ < z ∧ mapT q ν h z ≤ b} ≤ C * m * Real.exp (-(c * L ^ 2))

/-- the data of Subsections `sc:twoquant` and `sc:remote`: `m`, `L` the scales, `cs = c_*`, `ss = s_*`, `x = x_*`; `(u_j, v_j)`, `[a_j, b_j]` the ranks and the
intervals of (sc:repeated) -/
structure Cfg where
  (S : RankData) (Γ q₀ ν : PTwo ℝ) (h : ℝ) (k J : ℕ) (m L cs ss x : ℝ) (uj vj aj bj : ℕ → ℝ)

namespace Cfg
variable (w : Cfg)

/-- the law `q = q_k` -/
def q : PTwo ℝ := orbit w.ν w.q₀ w.h w.k
/-- the position `x_k = X_k(s_*)`, which is called `x` in Subsection `sc:remote` -/
def xk : ℝ := w.q.meas.quantile w.ss
/-- `T = T_k` -/
def T (y : ℝ) : ℝ := mapT w.q w.ν w.h y
/-- `t = 𝖢°(y)`, l. 14695 -/
def t (y : ℝ) : ℝ := condMean unitCoeff w.q w.S.P y
/-- `r = Φ_q(y)` -/
def r (y : ℝ) : ℝ := w.q.meas.real (Iic y)
/-- `Φ = Φ_P` -/
def Phi (z : ℝ) : ℝ := w.S.P.meas.real (Iic z)
/-- the density `P(z)` of the rescaled target -/
def dens (z : ℝ) : ℝ := w.S.τ * lineDensity w.S.U (w.S.τ * z)
/-- the range of `y`: all positions for the population, `|y| ≤ R_τ` for the samples, l. 14658 -/
def Range (y : ℝ) : Prop := (w.q₀ = w.Γ ∧ w.ν = w.S.P) ∨ |y| ≤ 1 / w.S.τ ^ 10

/-- the assumptions: (sc:test) up to time `k`, the chain of intervals from the violation at time `k + 1`, `k ≥ J`, `k ≥ J_τ` for the samples, and the increasing
branch at time `k` -/
structure Ok (A c₀ c C R₀ : ℝ) (P₂ : ℕ) (a₀ C₀ : ℝ) : Prop where
  data : Data w.S a₀ C₀ w.Γ w.q₀ w.ν w.h
  test : ∀ j ≤ w.k, w.S.TestHigh R₀ P₂ (orbit w.ν w.q₀ w.h j).meas
  chain : Chain w.S A c₀ (orbit w.ν w.q₀ w.h) w.ν w.h w.k w.J w.m w.L w.cs w.ss w.uj w.vj w.aj w.bj
  enough : w.J ≤ w.k
  late : (w.q₀ = w.Γ ∧ w.ν = w.S.P) ∨ ⌈1 / w.S.τ ^ 2⌉₊ ≤ w.k
  centre : Centre c C w.q w.ν w.h w.m w.L (w.aj (w.k + 1)) (w.bj (w.k + 1)) (w.aj w.k) (w.bj w.k) w.x

/-- the position `y` to the right of the branch, with `t = c_* + ℓ + O(1/L)`, `ℓ ≥ c₁ L` and `𝖲(y) - y ≥ θ ℓ` -/
structure Long (c₁ C₁ θ y l : ℝ) : Prop where
  right : w.x + w.L⁻¹ ≤ y
  range : w.Range y
  large : c₁ * w.L ≤ l
  target : |w.t y - w.cs - l| ≤ C₁ * w.L⁻¹
  self : θ * l ≤ -selfDisp w.q y

/-- the reflected data, l. 14664–14691 -/
def neg (S' : RankData) : Cfg where
  S := S'
  Γ := w.Γ
  q₀ := negLaw w.q₀
  ν := negLaw w.ν
  h := w.h
  k := w.k
  J := w.J
  m := w.m
  L := w.L
  cs := -w.cs
  ss := 1 - w.ss
  x := -w.x
  uj := fun j => 1 - w.vj j
  vj := fun j => 1 - w.uj j
  aj := fun j => -w.bj j
  bj := fun j => -w.aj j

end Cfg

/-- the terminal violation, l. 13943–13947: `u = s_e`, `v = 1 - 4 η_e`, `c_* = a_e`, and the bounds of (sc:terminal-ranks) at time `k + 1` -/
structure Cfg.Terminal (w : Cfg) (bₑ κ₀ : ℝ) (H₁ : ℕ) : Prop where
  rank : w.uj (w.k + 1) = w.S.cut (w.S.n - 1) ∧
    w.vj (w.k + 1) = 1 - 4 * ((1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ)))
  scales : w.m = w.S.mu (w.S.cut (w.S.n - 1)) ∧ w.L = w.S.L (w.S.cut (w.S.n - 1)) ∧ w.cs = w.S.A (w.S.cut (w.S.n - 1))
  width : w.bj (w.k + 1) - w.aj (w.k + 1) ≤ bₑ / w.S.L 1
  high : (orbit w.ν w.q₀ w.h (w.k + 1)).meas.quantile (1 - (1 - w.S.cut (w.S.n - 1)) * w.S.L 1 ^ (-(H₁ : ℤ))) ≤
    w.S.A (w.S.cut (w.S.n - 1)) + bₑ * κ₀ * w.S.L 1

/-- `A₀ = a_e + b_e κ₀ L_e`, l. 14997 -/
def Cfg.top (w : Cfg) (bₑ κ₀ : ℝ) : ℝ := w.S.A (w.S.cut (w.S.n - 1)) + bₑ * κ₀ * w.S.L 1

end RankData
end SGF

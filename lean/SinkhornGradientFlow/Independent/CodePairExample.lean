module

public import SinkhornGradientFlow.Independent.ArrayCodeArray
public import SinkhornGradientFlow.Independent.CodeQuadratureStatement

/-! # The hypotheses of Lemmas `ng:lem:code-moments` to `ng:lem:code-target` can be met: a code pair exists -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set SGF

noncomputable section

namespace SGF

/-- there are a prime `J`, a frame, nodes and two arrays (here equal) forming a code pair -/
theorem exists_isCodePair : ∃ (J e : ℕ) (_ : NeZero J) (v : ZMod J → E (J - 1)) (B η : ℝ) (h : ZMod J → ℝ)
    (S : SiteArray J e), IsCodePair v B η h S S := by
  have B0 : (0 : ℝ) < 1.01 := by norm_num
  obtain ⟨J₀, nodes⟩ := code_quadrature 1.01 B0 120 le_rfl
  obtain ⟨J, hJ, pr⟩ := Nat.exists_infinite_primes J₀
  have : NeZero J := ⟨pr.ne_zero⟩
  obtain ⟨h, inj, mom, ph⟩ := nodes J pr hJ
  obtain ⟨⟨v, hv⟩, arr⟩ := code_array J pr.two_le
  obtain ⟨e, he⟩ := (arr v hv).2.exists
  obtain ⟨c₀, Ck, η₀, _, η00, ex⟩ := he (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨S, code, -⟩ := ex (η₀ / 2) (half_pos η00) (half_lt_self η00)
  exact ⟨J, e, this, v, 1.01, η₀ / 2, h, S, ⟨pr, hv, B0, by norm_num, by norm_num, ⟨inj, mom, ph⟩,
    half_pos η00, code, code⟩⟩

end SGF

module
public import SinkhornGradientFlow.Independent.SimplexGram
public import SinkhornGradientFlow.Independent.CubatureData5

/-! # Lemma 5.7 (`lem:dimfive`, manuscript line 6898): cubature in dimension five -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SGF.Trig

/-- Gram matrix of `v₁/2, v₂/2, v₃/2, ṽ₂/2, ṽ₃/2`: two blocks sharing `v₁`, with orthogonal
planes perpendicular to it -/
noncomputable def gramFive : Matrix (Fin 5) (Fin 5) ℝ :=
  !![3 / 16, -1 / 16, -1 / 16, -1 / 16, -1 / 16;
     -1 / 16, 3 / 16, -1 / 16, 1 / 48, 1 / 48;
     -1 / 16, -1 / 16, 3 / 16, 1 / 48, 1 / 48;
     -1 / 16, 1 / 48, 1 / 48, 3 / 16, -1 / 16;
     -1 / 16, 1 / 48, 1 / 48, -1 / 16, 3 / 16]

/-- axial square plus the two planar forms -/
lemma gramFive_form (x : Fin 5 → ℝ) :
    ∑ i, ∑ j, x i * gramFive i j * x j
      = 3 / 16 * (x 0 - (x 1 + x 2 + x 3 + x 4) / 3) ^ 2
        + (x 1 ^ 2 + x 2 ^ 2 - x 1 * x 2) / 6 + (x 3 ^ 2 + x 4 ^ 2 - x 3 * x 4) / 6 := by
  simp [Fin.sum_univ_five, gramFive]
  ring

lemma gramFive_posDef : gramFive.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [gramFive]
  have e : star x ⬝ᵥ gramFive.mulVec x = ∑ i, ∑ j, x i * gramFive i j * x j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc]
  rw [e, gramFive_form]
  have h12 : 0 ≤ x 1 ^ 2 + x 2 ^ 2 - x 1 * x 2 := by
    nlinarith [sq_nonneg (x 1 - x 2), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h34 : 0 ≤ x 3 ^ 2 + x 4 ^ 2 - x 3 * x 4 := by
    nlinarith [sq_nonneg (x 3 - x 4), sq_nonneg (x 3), sq_nonneg (x 4)]
  by_contra hle
  have ha := sq_nonneg (x 0 - (x 1 + x 2 + x 3 + x 4) / 3)
  have h1 : x 1 ^ 2 + x 2 ^ 2 - x 1 * x 2 = 0 := by linarith
  have h3 : x 3 ^ 2 + x 4 ^ 2 - x 3 * x 4 = 0 := by linarith
  have h0 : (x 0 - (x 1 + x 2 + x 3 + x 4) / 3) ^ 2 = 0 := by linarith
  have x1 : x 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    (by nlinarith [sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]) (sq_nonneg _))
  have x2 : x 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    (by nlinarith [sq_nonneg (x 1 - x 2), sq_nonneg (x 1)]) (sq_nonneg _))
  have x3 : x 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    (by nlinarith [sq_nonneg (x 3 - x 4), sq_nonneg (x 4)]) (sq_nonneg _))
  have x4 : x 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    (by nlinarith [sq_nonneg (x 3 - x 4), sq_nonneg (x 3)]) (sq_nonneg _))
  have x0 : x 0 = 0 := by
    have := pow_eq_zero_iff two_ne_zero |>.1 h0
    rw [x1, x2, x3, x4] at this
    linarith
  apply hx
  funext i
  fin_cases i <;> assumption

/-- a nonzero integer block has planar form at least one -/
lemma one_le_planar {a b : ℤ} (h : ¬(a = 0 ∧ b = 0)) : (1 : ℤ) ≤ a ^ 2 + b ^ 2 - a * b := by
  have h1 : 0 < a ^ 2 + b ^ 2 - a * b := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := fun hb => h ⟨ha, hb⟩
      have := pow_two_pos_of_ne_zero hb
      simpa [ha]
    · have := pow_two_pos_of_ne_zero ha
      nlinarith [sq_nonneg (a - 2 * b)]
  omega

lemma gramFive_gap (z : Fin 5 → ℤ) (hz : z ≠ 0) :
    (3 / 4 : ℝ) ≤ ∑ i, ∑ j, (2 * (z i : ℝ)) * gramFive i j * (2 * z j) := by
  -- one block
  have block : ∀ a b c : ℤ, ¬(a = 0 ∧ b = 0 ∧ c = 0) →
      (3 / 4 : ℝ) ≤ 3 / 4 * ((a : ℝ) - (b + c) / 3) ^ 2 + 2 / 3 * ((b : ℝ) ^ 2 + c ^ 2 - b * c) := by
    intro a b c h
    have hv : (![a, b, c] : Fin 3 → ℤ) ≠ 0 := by
      intro h0
      exact h ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2⟩
    have h3 := simplexGram_gap 3 _ hv
    rw [simplexGram_form] at h3
    simp [Fin.sum_univ_three] at h3
    nlinarith
  rw [show (∑ i, ∑ j, (2 * (z i : ℝ)) * gramFive i j * (2 * z j))
      = ∑ i, ∑ j, (fun k => 2 * (z k : ℝ)) i * gramFive i j * (fun k => 2 * (z k : ℝ)) j from rfl,
    gramFive_form]

  by_cases h34 : z 3 = 0 ∧ z 4 = 0
  · have h := block (z 0) (z 1) (z 2) fun h => hz <| by
      funext i
      fin_cases i
      exacts [h.1, h.2.1, h.2.2, h34.1, h34.2]
    rw [h34.1, h34.2]
    push_cast
    nlinarith
  by_cases h12 : z 1 = 0 ∧ z 2 = 0
  · have h := block (z 0) (z 3) (z 4) fun h => h34 ⟨h.2.1, h.2.2⟩
    rw [h12.1, h12.2]
    push_cast
    nlinarith
  have a : (1 : ℝ) ≤ (z 1 : ℝ) ^ 2 + (z 2 : ℝ) ^ 2 - z 1 * z 2 := by exact_mod_cast one_le_planar h12
  have b : (1 : ℝ) ≤ (z 3 : ℝ) ^ 2 + (z 4 : ℝ) ^ 2 - z 3 * z 4 := by exact_mod_cast one_le_planar h34
  nlinarith [sq_nonneg ((z 0 : ℝ) - (z 1 + z 2 + z 3 + z 4) / 3)]

/-- integer form of `48 · G` -/
def formFive (a : Fin 5 → ℤ) : ℤ :=
  9 * (a 0 - 0) ^ 2 + 9 * (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 + a 4 ^ 2)
    - 6 * (a 0 * (a 1 + a 2 + a 3 + a 4) + a 1 * a 2 + a 3 * a 4)
    + 2 * (a 1 + a 2) * (a 3 + a 4)

lemma gramFive_norm (a : Fin 5 → ℤ) (h : formFive a ≤ 33) :
    ∑ i, ∑ j, (a i : ℝ) * gramFive i j * a j ≤ 11 / 16 := by
  have h' : ((formFive a : ℤ) : ℝ) ≤ 33 := by exact_mod_cast h
  have e : ∑ i, ∑ j, (a i : ℝ) * gramFive i j * a j = ((formFive a : ℤ) : ℝ) / 48 := by
    simp only [formFive, gramFive_form (fun k => (a k : ℝ))]
    push_cast; ring
  rw [e]; linarith

private lemma chk0 : ∀ ε ∈ ((allNodes 5).drop 0).take 4, checkNode 5 cert5 ε = true := by
  decide +kernel

private lemma chk1 : ∀ ε ∈ ((allNodes 5).drop 4).take 4, checkNode 5 cert5 ε = true := by
  decide +kernel

private lemma chk2 : ∀ ε ∈ ((allNodes 5).drop 8).take 4, checkNode 5 cert5 ε = true := by
  decide +kernel

private lemma chk3 : ∀ ε ∈ ((allNodes 5).drop 12).take 4, checkNode 5 cert5 ε = true := by
  decide +kernel

private lemma chk4 : ∀ ε ∈ ((allNodes 5).drop 16).take 4, checkNode 5 cert5 ε = true := by
  decide +kernel

private lemma chk5 : ∀ ε ∈ ((allNodes 5).drop 20).take 4, checkNode 5 cert5 ε = true := by
  decide +kernel

private lemma chk6 : ∀ ε ∈ ((allNodes 5).drop 24).take 4, checkNode 5 cert5 ε = true := by
  decide +kernel

private lemma chk7 : ∀ ε ∈ ((allNodes 5).drop 28).take 4, checkNode 5 cert5 ε = true := by
  decide +kernel

lemma checkFive : ∀ ε ∈ allNodes 5, checkNode 5 cert5 ε = true := by
  have step : ∀ k, (∀ ε ∈ ((allNodes 5).drop k).take 4, checkNode 5 cert5 ε = true) →
      (∀ ε ∈ (allNodes 5).drop (k + 4), checkNode 5 cert5 ε = true) →
      ∀ ε ∈ (allNodes 5).drop k, checkNode 5 cert5 ε = true := by
    intro k h h' ε hε
    rw [← List.take_append_drop 4 ((allNodes 5).drop k), List.mem_append, List.drop_drop] at hε
    exact hε.elim (h ε) (h' ε)
  have hend : ∀ ε ∈ (allNodes 5).drop 32, checkNode 5 cert5 ε = true := by
    rw [List.drop_eq_nil_of_le (by decide)]
    simp
  have := step 0 chk0 <| step 4 chk1 <| step 8 chk2 <| step 12 chk3 <| step 16 chk4 <|
    step 20 chk5 <| step 24 chk6 <| step 28 chk7 hend
  simpa using this

end SGF.Trig

open SGF SGF.Trig in
theorem SGF.cubature_five : LatticeCubature 5 (3 / 4) (11 / 16) False := by
  have hnorm : ∀ R ∈ cert5.rows, formFive (fun i => R.at i) ≤ 33 := by decide +kernel
  exact latticeCubature_of_cert 5 cert5 (by decide) (by decide) (by decide) checkFive
    gramFive_posDef _ _ (fun R hR => gramFive_norm _ (hnorm R hR)) gramFive_gap

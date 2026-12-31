module

public import SinkhornGradientFlow.Independent.TargetMain

/-! # Lemma `ng:lem:code-target` (line 16571): the joint target -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF

open SGF.CodePair SGF.Target

variable {J : ℕ} [NeZero J]

/-- `|D_{ab}| ≤ η² max|h| max|v|²`, in the form of sums -/
lemma abs_codeD_le {e e' : ℕ} {v : ZMod J → E (J - 1)} {η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e}
    {S' : SiteArray J e'} (H : S.IsCode v η) (H' : S'.IsCode v η) (a b : Fin (J - 1)) :
    |codeD v η h S S' a b| ≤ η ^ 2 * ((∑ s, |h s|) * (∑ c, ‖v c‖) ^ 2) := by
  set Mh := ∑ s, |h s| with hMh
  set Mv := ∑ c, ‖v c‖ with hMv
  have Mh0 : 0 ≤ Mh := sum_nonneg fun _ _ => abs_nonneg _
  have Mv0 : 0 ≤ Mv := sum_nonneg fun _ _ => norm_nonneg _
  have coord : ∀ c (a : Fin (J - 1)), |v c a| ≤ Mv := fun c a => by
    have h1 : |v c a| ≤ ‖v c‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (v c) a
    exact h1.trans (single_le_sum (fun c _ => norm_nonneg (v c)) (Finset.mem_univ c))
  have node : ∀ ij, |nodeF h S S' ij| ≤ Mh := fun ij =>
    single_le_sum (f := fun s => |h s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  rw [codeD, abs_mul, abs_of_nonneg (sq_nonneg η)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
  have bound : ∀ i j, |S.a i * S'.a j * (nodeF h S S' (i, j) * v (S.c i) a * v (S'.c j) b)|
      ≤ S.a i * S'.a j * (Mh * Mv ^ 2) := by
    intro i j
    have w : 0 ≤ S.a i * S'.a j := (mul_pos (H.pos i) (H'.pos j)).le
    rw [abs_mul, abs_of_nonneg w]
    refine mul_le_mul_of_nonneg_left ?_ w
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (node _) (coord _ _) (abs_nonneg _) Mh0) (coord _ _) (abs_nonneg _)
      (mul_nonneg Mh0 Mv0)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => bound i j)).trans_eq ?_
  simp only [← sum_mul, ← mul_sum, H.sum_one, H'.sum_one, mul_one, one_mul]

variable {e e' : ℕ}

/-- **Lemma C.7** (`ng:lem:code-target`) -/
theorem code_target (e e' : ℕ) (v : ZMod J → E (J - 1)) (B : ℝ) (h : ZMod J → ℝ) (δ c₀ : ℝ) (Ck : ℕ → ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 0.01) (hc₀ : 0 < c₀) :
    ∃ (C c₁ : ℝ) (Ck' : ℕ → ℝ) (η₀ : ℝ), 0 < c₁ ∧ 0 < η₀ ∧ ∀ η < η₀, ∀ (S : SiteArray J e) (S' : SiteArray J e'),
      IsCodePair v B η h S S' → ∀ θ₀ t₁ : ℝ, 0 < θ₀ → 0 < t₁ → ∀ p₁ r₁ p₂ r₂,
        IsBlockFamily S δ θ₀ t₁ c₀ Ck p₁ r₁ → IsBlockFamily S' δ θ₀ t₁ c₀ Ck p₂ r₂ →
        ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ → t < t₁ →
          ∃ p r, IsJointTarget v B η θ₀ t h S S' (r₁ t) (r₂ t) C c₁ Ck' p r := by
  obtain ⟨lam1, lam10, pd1⟩ := gram_gauss (σ := Fin (J - 1) ⊕ Fin e)
  obtain ⟨lam2, lam20, pd2⟩ := gram_gauss (σ := Fin (J - 1) ⊕ Fin e')
  have derivs : ∀ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ (c : Qx (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e') (Fin (J - 1)) → ℝ)
      (b : ℝ), (∀ q, |c q| ≤ b) → ∀ z, ‖iteratedFDeriv ℝ k (Rf c) z‖ ≤ b * M := fun k => Rf_derivs k
  choose M M0 hM using derivs
  set Mh := ∑ s, |h s| with hMh
  set Mv := ∑ c, ‖v c‖ with hMv
  have Mh0 : 0 ≤ Mh := sum_nonneg fun _ _ => abs_nonneg _
  have G1 : 0 ≤ (c₀ * lam1)⁻¹ := (inv_pos.2 (mul_pos hc₀ lam10)).le
  have G2 : 0 ≤ (c₀ * lam2)⁻¹ := (inv_pos.2 (mul_pos hc₀ lam20)).le
  obtain ⟨Kc, Kc0, hKc⟩ : ∃ Kc : ℝ, 0 ≤ Kc ∧ Kc = |kap B| * (Mh * Mv ^ 2) * (c₀ * lam1)⁻¹ * (c₀ * lam2)⁻¹ :=
    ⟨_, mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg Mh0 (sq_nonneg _))) G1) G2, rfl⟩
  obtain ⟨K, K_nn, hK⟩ : ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧ ∀ k, K k = Kc * M k :=
    ⟨fun k => Kc * M k, fun k => mul_nonneg Kc0 (M0 k), fun _ => rfl⟩
  have T0 : 0 < 2 * K 0 + 200 * K 2 + 400 * K 1 ^ 2 + 1 := by
    have := K_nn 0
    have := K_nn 2
    positivity
  refine ⟨2 * K 0 + 2 * K 1 + 2 * K 2 + 4 * K 1 ^ 2, 1 / 2, fun k => 2 + K k,
    min 1 (2 * K 0 + 200 * K 2 + 400 * K 1 ^ 2 + 1)⁻¹, by norm_num, lt_min one_pos (inv_pos.2 T0), ?_⟩
  intro η ηη S S' H θ₀ t₁ _ t10 p₁ r₁ p₂ r₂ F1 F2
  refine ⟨t₁, t10, fun t t0 _ tt => ?_⟩
  have ht : t ∈ Set.Ioo 0 t₁ := ⟨t0, tt⟩
  have η0 := H.eta_pos
  have η_1 : η ≤ 1 := (ηη.trans_le (min_le_left _ _)).le
  have ηT : η * (2 * K 0 + 200 * K 2 + 400 * K 1 ^ 2 + 1) ≤ 1 := by
    have := (ηη.trans_le (min_le_right _ _)).le
    rwa [← one_div, le_div_iff₀ T0] at this
  have sq_le : η ^ 2 ≤ η := by
    have := mul_le_mul_of_nonneg_left η_1 η0.le
    nlinarith
  have η2 : η ^ 2 ≤ 1 := sq_le.trans η_1
  have K0' : η ^ 2 * K 0 ≤ 1 / 2 := by
    have a := mul_le_mul_of_nonneg_right sq_le (K_nn 0)
    have b : 0 ≤ η * (200 * K 2 + 400 * K 1 ^ 2 + 1) := by
      have := K_nn 2
      exact mul_nonneg η0.le (by positivity)
    nlinarith
  have Ksm : (2 * K 2 + 4 * K 1 ^ 2) * η ^ 2 ≤ 0.01 := by
    have a : (2 * K 2 + 4 * K 1 ^ 2) * η ^ 2 ≤ (2 * K 2 + 4 * K 1 ^ 2) * η := by
      have := K_nn 2
      exact mul_le_mul_of_nonneg_left sq_le (by positivity)
    have b : 0 ≤ η * (2 * K 0 + 1) := by
      have := K_nn 0
      exact mul_nonneg η0.le (by positivity)
    nlinarith
  obtain ⟨ok1, -, -, -⟩ := block_facts F1 hc₀ ht
  obtain ⟨ok2, -, -, -⟩ := block_facts F2 hc₀ ht
  have ev : ∀ (f : ℕ) (a : Fin (J - 1)), Even (∑ s, ex (a24 (J := J) f a) s) := fun f a => by
    rw [deg_a24]; exact ⟨12, rfl⟩
  have du1 := fun a => exists_dual ok1 hc₀ lam10 pd1 (a24 e a) (ev e a)
  have du2 := fun a => exists_dual ok2 hc₀ lam20 pd2 (a24 e' a) (ev e' a)
  choose g1 b1 o1 q1 using du1
  choose g2 b2 o2 q2 using du2
  have D1 : ∀ a, Dual (p₁ t).meas (a24 e a) (g1 a) := fun a => ⟨o1 a, q1 a⟩
  have D2 : ∀ a, Dual (p₂ t).meas (a24 e' a) (g2 a) := fun a => ⟨o2 a, q2 a⟩
  have coef : ∀ q, |cR B (codeD v η h S S') g1 g2 q| ≤ η ^ 2 * Kc := by
    rintro ⟨⟨a, b⟩, α, β⟩
    have d := abs_codeD_le (h := h) H.code H.code' a b
    rw [← hMh, ← hMv] at d
    change |kap B * codeD v η h S S' a b * g1 a α * g2 b β| ≤ _
    rw [abs_mul, abs_mul, abs_mul]
    have d0 : 0 ≤ η ^ 2 * (Mh * Mv ^ 2) := mul_nonneg (sq_nonneg _) (mul_nonneg Mh0 (sq_nonneg _))
    have s1 := mul_le_mul_of_nonneg_left d (abs_nonneg (kap B))
    have s2 := mul_le_mul s1 (b1 a α) (abs_nonneg _) (mul_nonneg (abs_nonneg _) d0)
    have s3 := mul_le_mul s2 (b2 b β) (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) d0) G1)
    refine s3.trans_eq ?_
    rw [hKc]; ring
  have hR : ∀ k z, ‖iteratedFDeriv ℝ k (Rf (cR B (codeD v η h S S') g1 g2)) z‖ ≤ η ^ 2 * K k := fun k z => by
    refine (hM k _ _ coef z).trans_eq ?_
    rw [hK]; ring
  obtain ⟨p, r, T, -⟩ := target_core H F1 F2 hc₀ ht hδ1 D1 D2 η2 K_nn hR K0' Ksm rfl
  exact ⟨p, r, T⟩

end SGF

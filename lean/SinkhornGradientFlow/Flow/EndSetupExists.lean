module
public import SinkhornGradientFlow.Independent.EndSetup
import SinkhornGradientFlow.Flow.EndNodes
import SinkhornGradientFlow.Independent.ArrayCodeArray
import SinkhornGradientFlow.Independent.TargetCond

/-! # The choice of the data before `t`, l. 18338–18358

The prime `J` and the two block dimensions are fixed first; `B`, `η`, `θ₀` and the block tolerance are chosen after the tolerance `ξ`. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Target
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF

section hessian
variable {σ₁ σ₂ : Type} [Fintype σ₁] [Fintype σ₂]

/-- the Hessian of `-log r` when `r` is `C²`-close, on the logarithmic scale, to a product of two block densities and a Gaussian density -/
theorem hessian_joint_close {r₁ : EuclideanSpace ℝ σ₁ → ℝ} {r₂ : EuclideanSpace ℝ σ₂ → ℝ} {B δ b : ℝ} (a1 : ContDiff ℝ 2 r₁) (a2 : ContDiff ℝ 2 r₂)
    (p1 : ∀ x, 0 < r₁ x) (p2 : ∀ x, 0 < r₂ x) (g1 : HessianGE (1 - δ) fun x => -Real.log (r₁ x)) (l1 : HessianLE (1 + δ) fun x => -Real.log (r₁ x))
    (g2 : HessianGE (1 - δ) fun x => -Real.log (r₂ x)) (l2 : HessianLE (1 + δ) fun x => -Real.log (r₂ x)) (B0 : 0 < B) (hB1 : 1 - δ ≤ (B ^ 2)⁻¹) (hB2 : (B ^ 2)⁻¹ ≤ 1 + δ)
    {r : Joint σ₁ σ₂ → ℝ} (cr : ContDiff ℝ 2 r) (pr : ∀ z, 0 < r z)
    (hb : ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (r z / (r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z)))) z‖ ≤ b) :
    HessianGE (1 - δ - b) (fun z => -Real.log (r z)) ∧ HessianLE (1 + δ + b) fun z => -Real.log (r z) := by
  set φ := fun H => -Real.log (gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H) with hφ
  set U1 := fun x => -Real.log (r₁ x) with hU1
  set U2 := fun x => -Real.log (r₂ x) with hU2
  have q : ∀ H, 0 < gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ H := fun H => gaussianPDFReal_pos _ _ _ (var_ne B0)
  set f := fun z : Joint σ₁ σ₂ => Real.log (r z / (r₁ (blockOne z) * r₂ (blockTwo z) * gaussianPDFReal 0 ⟨B ^ 2, sq_nonneg B⟩ (lastCoord z))) with hf
  have s1 : ContDiff ℝ 2 U1 := (a1.log fun x => (p1 x).ne').neg
  have s2 : ContDiff ℝ 2 U2 := (a2.log fun x => (p2 x).ne').neg
  have s3 : ContDiff ℝ 2 φ := (hess_line B B0 0 0).1
  have c1 : ContDiff ℝ 2 (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _)) := s1.comp (ContinuousLinearMap.contDiff _)
  have c2 : ContDiff ℝ 2 (U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _)) := s2.comp (ContinuousLinearMap.contDiff _)
  have c3 : ContDiff ℝ 2 (φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) := s3.comp (ContinuousLinearMap.contDiff _)
  have c12 : ContDiff ℝ 2 (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _) + U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _)) := c1.add c2
  have c123 : ContDiff ℝ 2 (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _) + U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _) + φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) := c12.add c3
  have ef : ∀ z, f z = Real.log (r z) + (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _) + U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _) + φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) z := fun z => by
    simp only [hf, Pi.add_apply, Function.comp_apply, L1_apply, L2_apply, L3_apply, hU1, hU2, hφ]
    rw [Real.log_div (pr z).ne' (mul_pos (mul_pos (p1 _) (p2 _)) (q _)).ne', Real.log_mul (mul_pos (p1 _) (p2 _)).ne' (q _).ne', Real.log_mul (p1 _).ne' (p2 _).ne']
    ring
  have cf : ContDiff ℝ 2 f := by
    rw [show f = _ from funext ef]; exact (cr.log fun z => (pr z).ne').add c123
  have e : (fun z => -Real.log (r z)) = (U1 ∘ (L1 : Joint σ₁ σ₂ →L[ℝ] _) + U2 ∘ (L2 : Joint σ₁ σ₂ →L[ℝ] _) + φ ∘ (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ)) - f := funext fun z => by
    rw [Pi.sub_apply, ef]; ring
  have val (z u : Joint σ₁ σ₂) : iteratedFDeriv ℝ 2 (fun z => -Real.log (r z)) z ![u, u] = iteratedFDeriv ℝ 2 U1 (blockOne z) ![blockOne u, blockOne u] +
      iteratedFDeriv ℝ 2 U2 (blockTwo z) ![blockTwo u, blockTwo u] + lastCoord u ^ 2 / B ^ 2 - iteratedFDeriv ℝ 2 f z ![u, u] := by
    rw [e, iteratedFDeriv_sub_apply c123.contDiffAt cf.contDiffAt, iteratedFDeriv_add_apply c12.contDiffAt c3.contDiffAt,
      iteratedFDeriv_add_apply c1.contDiffAt c2.contDiffAt]
    simp only [add_apply, sub_apply]
    rw [iF2_comp (L1 : Joint σ₁ σ₂ →L[ℝ] EuclideanSpace ℝ σ₁) s1, iF2_comp (L2 : Joint σ₁ σ₂ →L[ℝ] EuclideanSpace ℝ σ₂) s2,
      iF2_comp (L3 : Joint σ₁ σ₂ →L[ℝ] ℝ) s3, (hess_line B B0 _ _).2]
    rfl
  have hf2 (z u : Joint σ₁ σ₂) : |iteratedFDeriv ℝ 2 f z ![u, u]| ≤ b * ‖u‖ ^ 2 := by
    have h1 := (iteratedFDeriv ℝ 2 f z).le_opNorm ![u, u]
    rw [Fin.prod_univ_two, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← sq]
    exact mul_le_mul_of_nonneg_right (hb z) (sq_nonneg _)
  have hl (u : Joint σ₁ σ₂) : (1 - δ) * lastCoord u ^ 2 ≤ lastCoord u ^ 2 / B ^ 2 ∧ lastCoord u ^ 2 / B ^ 2 ≤ (1 + δ) * lastCoord u ^ 2 := by
    rw [div_eq_inv_mul]
    exact ⟨mul_le_mul_of_nonneg_right hB1 (sq_nonneg _), mul_le_mul_of_nonneg_right hB2 (sq_nonneg _)⟩
  constructor
  · intro z u
    rw [val, normSq_split u]
    have := g1 (blockOne z) (blockOne u); have := g2 (blockTwo z) (blockTwo u); have := (hl u).1; have h3 := (abs_le.1 (hf2 z u)).2
    rw [normSq_split u] at h3
    linarith
  · intro z u
    rw [val, normSq_split u]
    have := l1 (blockOne z) (blockOne u); have := l2 (blockTwo z) (blockTwo u); have := (hl u).2; have h3 := (abs_le.1 (hf2 z u)).1
    rw [normSq_split u] at h3
    linarith

end hessian

theorem IsBlockFamily.weaken {J e : ℕ} [NeZero J] {S : SiteArray J e} {δ θ₀ t₁ c₀ t₁' c₀' : ℝ} {Ck Ck' : ℕ → ℝ} {p : ℝ → PTwo (Blk J e)} {r : ℝ → Blk J e → ℝ}
    (h : IsBlockFamily S δ θ₀ t₁ c₀ Ck p r) (ht : t₁' ≤ t₁) (hc : c₀' ≤ c₀) (hC : ∀ k, Ck k ≤ Ck' k) : IsBlockFamily S δ θ₀ t₁' c₀' Ck' p r := by
  have hI : ∀ t ∈ Ioo 0 t₁', t ∈ Ioo 0 t₁ := fun t h => ⟨h.1, h.2.trans_le ht⟩
  exact { smooth := h.smooth.mono (prod_mono (Ico_subset_Ico_right ht) le_rfl)
          density := fun t h1 => h.density t (hI t h1)
          analytic := fun t h1 => h.analytic t (hI t h1)
          pos := fun t h1 => h.pos t (hI t h1)
          even := fun t h1 => h.even t (hI t h1)
          hessian := fun t h1 => h.hessian t (hI t h1)
          covariance := fun t h1 => h.covariance t (hI t h1)
          stationary := fun t h1 => h.stationary t (hI t h1)
          lower := fun t h1 x => hc.trans (h.lower t (hI t h1) x)
          upper := fun t h1 k x => (h.upper t (hI t h1) k x).trans (hC k) }

theorem IsFlat.weaken {J e : ℕ} {S : SiteArray J e} {t₁ t₁' : ℝ} {p : ℝ → PTwo (Blk J e)} (h : IsFlat S t₁ p) (ht : t₁' ≤ t₁) : IsFlat S t₁' p := fun ρ => by
  obtain ⟨K, hK⟩ := h ρ
  exact ⟨K, fun t h1 => hK t ⟨h1.1, h1.2.trans_le ht⟩⟩

namespace EndText

theorem setup_of_dims {J e e' : ℕ} [NeZero J] (hJ : J.Prime) {v : ZMod J → E (J - 1)} (hv : IsCodeFrame J v)
    (nodes : ∀ B : ℝ, 0 < B → ∃ h : ZMod J → ℝ, IsNodes J B h)
    (arr : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (c₀ : ℝ) (Ck : ℕ → ℝ) (η₀ : ℝ), 0 < c₀ ∧ 0 < η₀ ∧
        ∀ η, 0 < η → η < η₀ → ∃ S : SiteArray J e, S.IsCode v η ∧ ∃ θ₁ > 0, ∀ θ₀, 0 < θ₀ → θ₀ < θ₁ →
          ∃ t₁ > 0, ∃ p r, IsBlockFamily S δ θ₀ t₁ c₀ Ck p r ∧ IsFlat S t₁ p)
    (arr' : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ (c₀ : ℝ) (Ck : ℕ → ℝ) (η₀ : ℝ), 0 < c₀ ∧ 0 < η₀ ∧
        ∀ η, 0 < η → η < η₀ → ∃ S : SiteArray J e', S.IsCode v η ∧ ∃ θ₁ > 0, ∀ θ₀, 0 < θ₀ → θ₀ < θ₁ →
          ∃ t₁ > 0, ∃ p r, IsBlockFamily S δ θ₀ t₁ c₀ Ck p r ∧ IsFlat S t₁ p)
    {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ < 0.01) :
    ∃ D : Setup J e e', 1 - ξ / 4 < (D.B ^ 2)⁻¹ ∧ ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
        HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z) := by
  set δ := ξ / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  set B := √(1 + δ) with hB
  have hB0 : 0 < B := by positivity
  have hB2 : B ^ 2 = 1 + δ := Real.sq_sqrt (by positivity)
  have hBi : 1 - δ ≤ (B ^ 2)⁻¹ := by
    rw [hB2, ← one_div, le_div_iff₀ (by positivity)]; nlinarith
  have hBi' : (B ^ 2)⁻¹ ≤ 1 + δ := (inv_le_one_of_one_le₀ (by rw [hB2]; linarith)).trans (by linarith)
  obtain ⟨h, hh⟩ := nodes B hB0
  obtain ⟨c, Ck, η₁, hc, hη₁, H1⟩ := arr δ hδ0 (by linarith)
  obtain ⟨c', Ck', η₂, hc', hη₂, H2⟩ := arr' δ hδ0 (by linarith)
  obtain ⟨C, c₁, Ct, η₃, hc₁, hη₃, H3⟩ := code_target_cond e e' v B h δ (min c c') (fun k => max (Ck k) (Ck' k)) hδ0 (by linarith) (lt_min hc hc')
  -- the size of `η`
  set η := min (min (η₁ / 2) (η₂ / 2)) (min (η₃ / 2) (min 1 (δ / (|C| + 1)))) with hη
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (lt_min one_pos (by positivity)))
  have e1 : η < η₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have e2 : η < η₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have e3 : η < η₃ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have e4 : η ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have e5 : η ≤ δ / (|C| + 1) := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hCη : C * η ^ 2 ≤ δ := by
    rw [le_div_iff₀ (by positivity)] at e5
    have h1 : C * η ^ 2 ≤ |C| * η ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
    have h2 : |C| * η ^ 2 ≤ |C| * η := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg C)
    nlinarith
  obtain ⟨S, s1, θ₁, hθ₁, G1⟩ := H1 η hη0 e1
  obtain ⟨S', s2, θ₂, hθ₂, G2⟩ := H2 η hη0 e2
  set θ₀ := min (θ₁ / 2) (θ₂ / 2) with hθ
  have hθ0 : 0 < θ₀ := lt_min (by linarith) (by linarith)
  obtain ⟨a₁, ha₁, p₁, r₁, F1, fl1⟩ := G1 θ₀ hθ0 ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨a₂, ha₂, p₂, r₂, F2, fl2⟩ := G2 θ₀ hθ0 ((min_le_right _ _).trans_lt (by linarith))
  have F1' := F1.weaken (min_le_left a₁ a₂) (min_le_left c c') fun k => le_max_left (Ck k) (Ck' k)
  have F2' := F2.weaken (min_le_right a₁ a₂) (min_le_right c c') fun k => le_max_right (Ck k) (Ck' k)
  have hpair : IsCodePair v B η h S S' := ⟨hJ, hv, hB0, by rw [hB2]; linarith, by rw [hB2]; linarith, hh, hη0, s1, s2⟩
  obtain ⟨t₀, ht₀, T⟩ := H3 η e3 S S' hpair θ₀ _ hθ0 (lt_min ha₁ ha₂) p₁ r₁ p₂ r₂ F1' F2'
  have hm0 : 0 < min t₀ (min a₁ a₂) := lt_min ht₀ (lt_min ha₁ ha₂)
  have : Nonempty (PTwo (Joint (Fin (J - 1) ⊕ Fin e) (Fin (J - 1) ⊕ Fin e'))) := by
    obtain ⟨p, -⟩ := T _ (half_pos hm0) ((half_lt_self hm0).trans_le (min_le_left _ _)) ((half_lt_self hm0).trans_le (min_le_right _ _))
    exact ⟨p⟩
  choose! p r Hp Hl using fun (t : ℝ) (ht : t ∈ Ioo 0 (min t₀ (min a₁ a₂))) => T t ht.1 (ht.2.trans_le (min_le_left _ _)) (ht.2.trans_le (min_le_right _ _))
  have F1'' := F1'.weaken (min_le_right t₀ (min a₁ a₂)) le_rfl fun _ => le_rfl
  have F2'' := F2'.weaken (min_le_right t₀ (min a₁ a₂)) le_rfl fun _ => le_rfl
  let D : Setup J e e' :=
    { v := v, B := B, η := η, h := h, S := S, S' := S', δ := δ, θ₀ := θ₀, t₁ := min t₀ (min a₁ a₂), c₀ := min c c', Ck := fun k => max (Ck k) (Ck' k)
      p₁ := p₁, r₁ := r₁, p₂ := p₂, r₂ := r₂, C := C, c₁ := c₁, Ck' := Ct, p := p, r := r
      pair := hpair, delta_pos := hδ0, delta_le := by linarith, theta_pos := hθ0, time_pos := hm0, c₀_pos := lt_min hc hc', c₁_pos := hc₁
      block₁ := F1'', block₂ := F2'', flat₁ := fl1.weaken ((min_le_right _ _).trans (min_le_left _ _)), flat₂ := fl2.weaken ((min_le_right _ _).trans (min_le_right _ _))
      target := Hp, low := Hl }
  refine ⟨D, ?_, fun t ht => ?_⟩
  · change 1 - ξ / 4 < (B ^ 2)⁻¹
    linarith
  · have h1 := Hp t ht
    obtain ⟨g1, l1⟩ := F1''.hessian t ht
    obtain ⟨g2, l2⟩ := F2''.hessian t ht
    obtain ⟨k1, k2⟩ := hessian_joint_close (F1''.analytic t ht).contDiff (F2''.analytic t ht).contDiff (F1''.pos t ht) (F2''.pos t ht) g1 l1 g2 l2 hB0 hBi hBi'
      h1.analytic.contDiff h1.pos (h1.log_ratio 2 le_rfl)
    exact ⟨fun z u => (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (k1 z u), fun z u => (k2 z u).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

/-- **l. 18338–18358**: the choice of the dimension, of `B`, `η`, `θ₀` and of the block tolerances. The threshold for
the dimension does not depend on `ξ` -/
theorem exists_setup : ∀ᶠ d : ℕ in atTop, ∀ ξ : ℝ, 0 < ξ → ξ < 0.01 →
    ∃ (J e e' : ℕ) (_ : NeZero J) (D : Setup J e e'), J - 1 + e + (J - 1 + e') + 1 = d ∧ 2 ≤ J - 1 + e ∧
      1 - ξ / 4 < (D.B ^ 2)⁻¹ ∧
      ∀ t ∈ Ioo 0 D.t₁, HessianGE (1 - ξ / 2) (fun z => -Real.log (D.r t z)) ∧
        HessianLE (1 + ξ / 2) fun z => -Real.log (D.r t z) := by
  obtain ⟨J₀, hJ₀⟩ := exists_nodes
  obtain ⟨J, hJ1, hJ⟩ := Nat.exists_infinite_primes (max J₀ 3)
  have hJn : NeZero J := ⟨hJ.ne_zero⟩
  obtain ⟨⟨v, hv⟩, H⟩ := code_array J hJ.two_le
  obtain ⟨e₀, he₀⟩ := eventually_atTop.1 (H v hv).2
  have hJ3 : 3 ≤ J := (le_max_right _ _).trans hJ1
  filter_upwards [eventually_ge_atTop (2 * (J - 1) + 2 * e₀ + 1)] with d hd ξ hξ hξ1
  obtain ⟨D, h1, h2⟩ := setup_of_dims (e := e₀) (e' := d - 1 - 2 * (J - 1) - e₀) hJ hv (fun B hB => hJ₀ J hJ ((le_max_left _ _).trans hJ1) B hB) (he₀ e₀ le_rfl)
    (he₀ _ (by omega)) hξ hξ1
  exact ⟨J, _, _, hJn, D, by omega, by omega, h1, h2⟩

end EndText
end SGF

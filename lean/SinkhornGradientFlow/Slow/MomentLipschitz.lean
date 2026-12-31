module

public import SinkhornGradientFlow.Slow.Defs
import SinkhornGradientFlow.Slow.Basis
import SinkhornGradientFlow.Slow.Gram
import SinkhornGradientFlow.Slow.GramSolve
import SinkhornGradientFlow.Slow.PowerMoments
import SinkhornGradientFlow.Slow.HessBounds

/-! # Proposition C.11: Lipschitz bounds of the moments of a scalar position in the mean square distance (l. 18143–18158)

The constants depend on the data and on a bound of the `L^400` norm only. -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- differences of `E[c(ij) H^k]` -/
theorem Space.site_power_diff (Λ : D.Space) {H H' : Λ.Ω → ℝ} (hH : MemLp H 400 Λ.P) (hH' : MemLp H' 400 Λ.P) {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm H 400 Λ.P ≤ ENNReal.ofReal K) (h' : eLpNorm H' 400 Λ.P ≤ ENNReal.ofReal K) {c : (Fin D.S.n × Fin D.S'.n) → ℝ} {C : ℝ} (hc : ∀ ij, |c ij| ≤ C) {k : ℕ} (hk : k ≤ 200) :
    |∫ w, c (Λ.lab w).1 * H w ^ k ∂Λ.P - ∫ w, c (Λ.lab w).1 * H' w ^ k ∂Λ.P| ≤ C * (k * (2 * (1 + K) ^ k)) * √(∫ w, (H w - H' w) ^ 2 ∂Λ.P) := by
  have := D.nonempty_sites
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hc (Classical.arbitrary _))
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp
  have lm := Λ.law.aemeasurable
  set A : Λ.Ω → ℝ := fun w => c (lm.mk _ w).1 with hA
  have mA : Measurable A := (measurable_of_countable c).comp (measurable_fst.comp lm.measurable_mk)
  have e : ∫ w, c (Λ.lab w).1 * H w ^ k ∂Λ.P - ∫ w, c (Λ.lab w).1 * H' w ^ k ∂Λ.P = ∫ w, A w * (H w ^ k - H' w ^ k) ∂Λ.P := by
    rw [← integral_sub (Λ.integrable_site_pow hH c (hk.trans (by norm_num))) (Λ.integrable_site_pow hH' c (hk.trans (by norm_num)))]
    refine integral_congr_ae ?_
    filter_upwards [lm.ae_eq_mk] with w hw
    simp only [hA, ← hw]; ring
  have hle : ((2 * k : ℕ) : ℝ≥0∞) ≤ 400 := by exact_mod_cast (by omega : 2 * k ≤ 400)
  rw [e]
  refine (power_moments k0 mA (fun w => hc _) (hH.mono_exponent hle) (hH'.mono_exponent hle)).trans ?_
  have K1 : 1 ≤ 1 + K := le_add_of_nonneg_right hK
  have key : ∀ {f : Λ.Ω → ℝ}, MemLp f 400 Λ.P → eLpNorm f 400 Λ.P ≤ ENNReal.ofReal K → √(∫ w, |f w| ^ (2 * k - 2) ∂Λ.P) ≤ (1 + K) ^ k := fun hf hn => by
    refine Real.sqrt_le_iff.2 ⟨pow_nonneg (zero_le_one.trans K1) _, (integral_abs_pow_le hf hK hn (by omega)).trans ?_⟩
    rw [← pow_mul]
    exact (pow_le_pow_left₀ hK (le_add_of_nonneg_left zero_le_one) _).trans (pow_le_pow_right₀ K1 (by omega))
  have s0 := Real.sqrt_nonneg (∫ w, (H w - H' w) ^ 2 ∂Λ.P)
  calc _ ≤ k * C * √(∫ w, (H w - H' w) ^ 2 ∂Λ.P) * ((1 + K) ^ k + (1 + K) ^ k) :=
        mul_le_mul_of_nonneg_left (add_le_add (key hH h) (key hH' h')) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) C0) s0)
    _ = _ := by ring

/-- the entries `E[r_α(H) r_β(H)]` and the moments of order at most 49 are Lipschitz -/
theorem exists_moment_lipschitz (D : Data J e e') {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : D.Space) (H H' : Λ.Ω → ℝ), MemLp H 400 Λ.P → MemLp H' 400 Λ.P →
    eLpNorm H 400 Λ.P ≤ ENNReal.ofReal K → eLpNorm H' 400 Λ.P ≤ ENNReal.ofReal K →
    (∀ α β : Ix J e e', Finsupp.degree α ≤ 49 → Finsupp.degree β ≤ 49 → |∫ w, Λ.col H α w * Λ.col H β w ∂Λ.P - ∫ w, Λ.col H' α w * Λ.col H' β w ∂Λ.P| ≤ C * √(∫ w, (H w - H' w) ^ 2 ∂Λ.P)) ∧
    ∀ α : Ix J e e', Finsupp.degree α ≤ 49 → |Λ.dAt H α - Λ.dAt H' α| ≤ C * √(∫ w, (H w - H' w) ^ 2 ∂Λ.P) := by
  obtain ⟨C₁, h1, hC₁⟩ := exists_site_bound D
  have h0 : 0 ≤ C₁ := zero_le_one.trans h1
  obtain ⟨G, hG, pw⟩ : ∃ G : ℝ, 0 ≤ G ∧ ∀ k : ℕ, k ≤ 96 → (k : ℝ) * (2 * (1 + K) ^ k) ≤ G := by
    have h3 : 1 ≤ 1 + K := le_add_of_nonneg_right hK
    refine ⟨96 * (2 * (1 + K) ^ 96), by positivity, fun k hk => ?_⟩
    exact mul_le_mul (by exact_mod_cast hk) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 hk) zero_le_two) (by positivity) (by norm_num)
  have h11 : C₁ ≤ C₁ * C₁ := le_mul_of_one_le_left h0 h1
  refine ⟨C₁ * C₁ * G, mul_nonneg (mul_nonneg h0 h0) hG, fun Λ H H' hH hH' n n' => ⟨fun α β hα hβ => ?_, fun α hα => ?_⟩⟩
  · simp only [Λ.col_mul_col]
    have a1 := hPart_le α
    have a2 := hPart_le β
    refine (Λ.site_power_diff hH hH' hK n n' (c := fun ij => hPart α * D.siteVal (zPart α) ij * (hPart β * D.siteVal (zPart β) ij)) (C := C₁ * C₁) (fun ij => ?_)
      (k := hPart α - 1 + (hPart β - 1)) (by omega)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pw _ (by omega)) (mul_nonneg h0 h0)) (Real.sqrt_nonneg _))
    rw [abs_mul]; exact mul_le_mul (hC₁ α hα ij).2 (hC₁ β hβ ij).2 (abs_nonneg _) h0
  · have a1 := hPart_le α
    rw [Space.dAt, Space.dAt, sub_sub_sub_cancel_right]
    simp only [Λ.monomialAt_pos]
    refine (Λ.site_power_diff hH hH' hK n n' (c := fun ij => D.siteVal (zPart α) ij) (C := C₁) (fun ij => (hC₁ α hα ij).1) (k := hPart α) (by omega)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul h11 (pw _ (by omega)) (by positivity) (mul_nonneg h0 h0)) (Real.sqrt_nonneg _))

variable (Λ : D.Space) (s : D.Selection)

/-- `C(H)^* U(H)` through the moments -/
theorem Space.colAdj_U {H : Λ.Ω → ℝ} (hH : MemLp H 400 Λ.P) (γ : s.idxR) : Λ.colAdj s H (Λ.U H) γ =
    ∑ α ∈ orders J e e' 49 49, (2 * D.dF α - Λ.dAt H α) / fact α * ∫ w, Λ.col H γ w * Λ.col H α w ∂Λ.P := by
  have h1 : ∀ α ∈ orders J e e' 49 49, Integrable (fun w => (2 * D.dF α - Λ.dAt H α) / fact α * (Λ.col H γ w * Λ.col H α w)) Λ.P := fun α hα =>
    (Λ.integrable_col_mul_col hH (degree_of_idxR s γ) (mem_orders.1 hα).2).const_mul _
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ h1]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change Λ.col H γ w * Λ.U H w = _
  rw [Space.U, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [NeZero J] in
theorem abs_mul_sub_mul_le {a a' b b' A B da db : ℝ} (ha : |a| ≤ A) (hb' : |b'| ≤ B) (hda : |a - a'| ≤ da) (hdb : |b - b'| ≤ db) : |a * b - a' * b'| ≤ A * db + da * B := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hdb (abs_nonneg _) ((abs_nonneg _).trans ha)) (mul_le_mul hda hb' (abs_nonneg _) ((abs_nonneg _).trans hda))

omit [NeZero J] in
theorem abs_div_fact_le (α : Ix J e e') (x : ℝ) : |x / fact α| ≤ |x| := by
  have f : 1 ≤ fact α := by
    rw [fact, Finsupp.prod]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (α i).factorial_ne_zero)
  rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos f)]
  exact div_le_self (abs_nonneg _) f

/-- `C(H)^* U(H)` is bounded and Lipschitz -/
theorem exists_rhs_lipschitz (D : Data J e e') {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : D.Space) (s : D.Selection) (H H' : Λ.Ω → ℝ), MemLp H 400 Λ.P → MemLp H' 400 Λ.P →
    eLpNorm H 400 Λ.P ≤ ENNReal.ofReal K → eLpNorm H' 400 Λ.P ≤ ENNReal.ofReal K →
    ∀ γ, |Λ.colAdj s H (Λ.U H) γ| ≤ C ∧ |Λ.colAdj s H (Λ.U H) γ - Λ.colAdj s H' (Λ.U H') γ| ≤ C * √(∫ w, (H w - H' w) ^ 2 ∂Λ.P) := by
  obtain ⟨C₁, C10, h1⟩ := exists_moment_bound D hK
  obtain ⟨C₂, C20, h2⟩ := exists_moment_lipschitz D hK
  obtain ⟨F, hF⟩ : ∃ F : ℝ, ∀ α ∈ orders J e e' 49 49, |2 * D.dF α| + |rawMoment D.star α| ≤ F :=
    ⟨∑ α ∈ orders J e e' 49 49, (|2 * D.dF α| + |rawMoment D.star α|), fun α hα => Finset.single_le_sum (f := fun α => |2 * D.dF α| + |rawMoment D.star α|) (fun _ _ => by positivity) hα⟩
  set n : ℝ := ((orders J e e' 49 49).card : ℝ) with hn
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set A := |F| + C₁ with hA
  have A0 : 0 ≤ A := add_nonneg (abs_nonneg _) C10
  refine ⟨n * (A * C₁) + n * (A * C₂ + C₂ * C₁), by positivity, fun Λ s H H' hH hH' k k' γ => ?_⟩
  set d := √(∫ w, (H w - H' w) ^ 2 ∂Λ.P) with hd
  have d0 : 0 ≤ d := Real.sqrt_nonneg _
  have b1 := h1 Λ H hH k
  have b1' := h1 Λ H' hH' k'
  have b2 := h2 Λ H H' hH hH' k k'
  have dγ := degree_of_idxR s γ
  have cf : ∀ α ∈ orders J e e' 49 49, |(2 * D.dF α - Λ.dAt H α) / fact α| ≤ A := fun α hα => by
    refine (abs_div_fact_le α _).trans ?_
    have e := (b1.2 α (mem_orders.1 hα).2).2
    rw [Space.dAt]
    have t1 := abs_sub (2 * D.dF α) (∫ w, monomialAt α (Λ.pos H w) ∂Λ.P - rawMoment D.star α)
    have t2 := abs_sub (∫ w, monomialAt α (Λ.pos H w) ∂Λ.P) (rawMoment D.star α)
    have t3 := hF α hα
    have t4 := le_abs_self F
    linarith
  have dc : ∀ α ∈ orders J e e' 49 49, |(2 * D.dF α - Λ.dAt H α) / fact α - (2 * D.dF α - Λ.dAt H' α) / fact α| ≤ C₂ * d := fun α hα => by
    rw [← sub_div, sub_sub_sub_cancel_left]
    refine (abs_div_fact_le α _).trans ?_
    rw [abs_sub_comm]
    exact b2.2 α (mem_orders.1 hα).2
  rw [Λ.colAdj_U s hH, Λ.colAdj_U s hH']
  constructor
  · refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (A * C₁) fun α hα => ?_)) ?_
    · rw [abs_mul]; exact mul_le_mul (cf α hα) (b1.1 _ _ dγ (mem_orders.1 hα).2) (abs_nonneg _) A0
    · rw [nsmul_eq_mul]; exact le_add_of_nonneg_right (by positivity)
  · rw [← Finset.sum_sub_distrib]
    refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (A * (C₂ * d) + C₂ * d * C₁) fun α hα => ?_)) ?_
    · exact abs_mul_sub_mul_le (cf α hα) (b1'.1 _ _ dγ (mem_orders.1 hα).2) (dc α hα) (b2.1 _ _ dγ (mem_orders.1 hα).2)
    · rw [nsmul_eq_mul]
      calc _ = n * (A * C₂ + C₂ * C₁) * d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) d0

end SGF.SlowText.Data

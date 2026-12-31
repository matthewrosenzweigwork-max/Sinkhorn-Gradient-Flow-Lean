module

public import SinkhornGradientFlow.Slow.Moments
public import SinkhornGradientFlow.Slow.GradedMain

/-! # Proposition C.11: the energy against `a` and `|Dδ|`, (ng:eq:rough), and the high entries, (ng:eq:high) (l. 17798–17814) -/

public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace SGF.SlowText.Data

variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- the part of the energy from `J₀` is comparable to `t^31 a²` -/
theorem kin_bounds (s : D.Selection) (cs Ccut : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    c * (t ^ 31 * Z.a ^ 2) ≤ Z.kin ∧ Z.kin ≤ C * (t ^ 31 * Z.a ^ 2) := by
  obtain ⟨r₀, c, C, t₀, r0, c0, C0, t0, h⟩ := J0_quadratic (D := D)
  obtain ⟨t₂, t20, h2⟩ : ∃ t₂ : ℝ, 0 < t₂ ∧ ∀ t ∈ Ioo 0 t₂, t ^ (17 / 4 : ℝ) ≤ r₀ := by
    have l : Tendsto (fun t : ℝ => t ^ (17 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const (0 : ℝ) (17 / 4) (.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t₂, h0, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (l.eventually_le_const r0)
    exact ⟨t₂, h0, fun t ht => h1 ht⟩
  refine ⟨c, C, min t₀ t₂, c0, C0, lt_min t0 t20, fun t ht ht₁ Λ Z => ?_⟩
  have pt : ∀ᵐ w ∂Λ.P, c * t ^ 31 * ‖Z.zeta w‖ ^ 2 ≤ D.J0 Z.ε t (Z.X w) - D.J0 Z.ε t (D.at' (Λ.lab w).1 0) ∧
      D.J0 Z.ε t (Z.X w) - D.J0 Z.ε t (D.at' (Λ.lab w).1 0) ≤ C * t ^ 31 * ‖Z.zeta w‖ ^ 2 := Z.block.mono fun w hw =>
    h t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ ht₁ Z.ε Z.coeff _ _ (hw.trans (h2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩))
  have i1 : Integrable (fun w => D.J0 Z.ε t (Z.X w) - D.J0 Z.ε t (D.at' (Λ.lab w).1 0)) Λ.P :=
    (Z.integrable_comp (D.contDiff_J0 ⟨ht.1, ht₁⟩ Z.ε).continuous).sub (integrable_site Λ _)
  have i2 : Integrable (fun w => ‖Z.zeta w‖ ^ 2) Λ.P := by
    refine Integrable.of_bound (Z.aemeas_zeta.norm.pow_const 2).aestronglyMeasurable ((t ^ (17 / 4 : ℝ)) ^ 2) (Z.block.mono fun w hw => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [Z.a_sq, State.kin, ← mul_assoc, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono_ae (i2.const_mul _) i1 (pt.mono fun w hw => hw.1), integral_mono_ae i1 (i2.const_mul _) (pt.mono fun w hw => hw.2)⟩

/-- a graded matrix applied to a vector, on rows of degree at least `m` -/
theorem graded_apply_sq {C t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {K : Ix J e e' → Ix J e e' → ℝ} {I I' : Finset (Ix J e e')} {m : ℕ}
    (hm : ∀ γ ∈ I', m ≤ Finsupp.degree γ) (h1 : ∀ γ ∈ I, 1 ≤ Finsupp.degree γ) (hK : ∀ γ ∈ I', ∀ γ' ∈ I, |K γ γ'| ≤ C * t ^ (max (Finsupp.degree γ) (Finsupp.degree γ') - 1)) (δ : Ix J e e' → ℝ) :
    ∑ γ ∈ I', (∑ γ' ∈ I, K γ γ' * δ γ') ^ 2 ≤ (I'.card * (I.card * C ^ 2)) * (t ^ (m - 1) * wsq t I δ) := by
  have h : ∀ γ ∈ I', (∑ γ' ∈ I, K γ γ' * δ γ') ^ 2 ≤ I.card * C ^ 2 * (t ^ (m - 1) * wsq t I δ) := fun γ hγ => by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [wsq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun γ' hγ' => ?_
    have a1 := hm γ hγ
    have a2 := h1 γ' hγ'
    have h2 : K γ γ' ^ 2 ≤ C ^ 2 * t ^ (2 * (max (Finsupp.degree γ) (Finsupp.degree γ') - 1)) := by
      rw [mul_comm 2, pow_mul, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK γ hγ γ' hγ') 2
    have h3 : t ^ (2 * (max (Finsupp.degree γ) (Finsupp.degree γ') - 1)) ≤ t ^ (m - 1) * t ^ (Finsupp.degree γ' - 1) := by
      rw [← pow_add]
      refine pow_le_pow_of_le_one t0 t1 ?_
      have := le_max_left (Finsupp.degree γ) (Finsupp.degree γ')
      have := le_max_right (Finsupp.degree γ) (Finsupp.degree γ')
      omega
    calc _ = K γ γ' ^ 2 * δ γ' ^ 2 := by ring
      _ ≤ C ^ 2 * (t ^ (m - 1) * t ^ (Finsupp.degree γ' - 1)) * δ γ' ^ 2 := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (sq_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

variable (s : D.Selection) {cs : ℝ} (hcs : IsGramBound s cs)

include hcs

/-- the averaged Hessian at the moments of a state -/
theorem state_hess (Ccut : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    ∃ K : Ix J e e' → Ix J e e' → ℝ, IsGraded s C t K ∧ (∀ b, c * wsq t (orders J e e' 1 48) b ≤ qf (orders J e e' 1 48) K b ∧ qf (orders J e e' 1 48) K b ≤ C * wsq t (orders J e e' 1 48) b) ∧
      (∀ γ ∈ orders J e e' 1 48, Z.lam γ = ∑ γ' ∈ orders J e e' 1 48, K γ γ' * Z.del γ') ∧
      c * Z.dn (orders J e e' 1 48) ^ 2 ≤ D.calB t (Λ.dRaw Z.X) ∧ D.calB t (Λ.dRaw Z.X) ≤ C * Z.dn (orders J e e' 1 48) ^ 2 := by
  obtain ⟨M, t₁, t10, hM⟩ := state_moments s hcs Ccut
  obtain ⟨c, C, t₂, c0, t20, h⟩ := graded s M
  refine ⟨c, max C 0, min (min t₁ t₂) 1, c0, le_max_right _ _, lt_min (lt_min t10 t20) one_pos, fun t ht ht₁ Λ Z => ?_⟩
  have h1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have t0 := ht.1.le
  have m := (hM t ⟨ht.1, h1⟩ ht₁ Λ Z).1
  obtain ⟨g1, g2⟩ := h t ⟨ht.1, h2⟩ ht₁ (Λ.dRaw Z.X) fun α hα => m α (mem_orders.2 ⟨(mem_orders.1 hα).1, (mem_orders.1 hα).2.trans (by norm_num)⟩)
  obtain ⟨g3, g4⟩ := g1 _ (.inr rfl)
  obtain ⟨g5, g6, g7⟩ := g2 Z.del Z.dRaw_eq
  have le : C ≤ max C 0 := le_max_left _ _
  refine ⟨fun γ γ' => ∫ r in (0 : ℝ)..1, s.K t (r • Λ.dRaw Z.X) γ γ', fun γ hγ γ' hγ' => ?_, fun b => ⟨(g3 b).1, (g3 b).2.trans (mul_le_mul_of_nonneg_right le (wsq_nonneg t0 _ b))⟩, g5, ?_, ?_⟩
  · obtain ⟨a1, a2, a3⟩ := g4 γ hγ γ' hγ'
    exact ⟨a1, a2.trans (mul_le_mul_of_nonneg_right le (pow_nonneg t0 _)), fun hd => (a3 hd).trans (mul_le_mul_of_nonneg_right le (pow_nonneg t0 _))⟩
  · rw [Z.dn_sq t0]; exact g6
  · rw [Z.dn_sq t0]; exact g7.trans (mul_le_mul_of_nonneg_right le (wsq_nonneg t0 _ _))

/-- **l. 17798–17807, (ng:eq:rough)**, and the comparison of the energy with `a` and `|Dδ|` used there and at l. 17961 -/
theorem rough (Ccut K₀ : ℝ) : ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ →
    ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
      c * (t ^ 31 * Z.a ^ 2 + Z.dn (orders J e e' 1 48) ^ 2) ≤ t ^ 48 * (Z.en - Z.Q) ∧
      t ^ 48 * (Z.en - Z.Q) ≤ C * (t ^ 31 * Z.a ^ 2 + Z.dn (orders J e e' 1 48) ^ 2) ∧
      (Z.en ≤ K₀ → Z.a ≤ C * t ^ (17 / 2 : ℝ) ∧ Z.dn (orders J e e' 1 48) ≤ C * t ^ 24 ∧
        ∀ γ ∈ orders J e e' 1 48, |Z.del γ| ≤ C * t ^ (1 / 2 : ℝ)) := by
  obtain ⟨c₁, C₁, t₁, c₁0, C₁0, t10, hk⟩ := kin_bounds s cs Ccut
  obtain ⟨c₂, C₂, t₂, c₂0, C₂0, t20, hb⟩ := state_hess s hcs Ccut
  obtain ⟨M, t₃, t30, hM⟩ := state_moments s hcs Ccut
  set c := min c₁ c₂ with hc
  have c0 : 0 < c := lt_min c₁0 c₂0
  set K := (|K₀| + |M|) / c with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨c, max (max C₁ C₂) √K, min (min t₁ t₂) (min t₃ 1), c0, lt_min (lt_min t10 t20) (lt_min t30 one_pos), fun t ht ht₁ Λ Z => ?_⟩
  have h1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have t0 := ht.1.le
  obtain ⟨k1, k2⟩ := hk t ⟨ht.1, h1⟩ ht₁ Λ Z
  obtain ⟨-, -, -, -, b1, b2⟩ := hb t ⟨ht.1, h2⟩ ht₁ Λ Z
  have q := (hM t ⟨ht.1, h3⟩ ht₁ Λ Z).2
  have a0 : 0 ≤ t ^ 31 * Z.a ^ 2 := mul_nonneg (pow_nonneg t0 _) (sq_nonneg _)
  have d0 : 0 ≤ Z.dn (orders J e e' 1 48) ^ 2 := sq_nonneg _
  have eq := Z.en_eq ht.1
  have low : c * (t ^ 31 * Z.a ^ 2 + Z.dn (orders J e e' 1 48) ^ 2) ≤ t ^ 48 * (Z.en - Z.Q) := by
    rw [eq, mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) a0).trans k1) ((mul_le_mul_of_nonneg_right (min_le_right _ _) d0).trans b1)
  refine ⟨low, ?_, fun hen => ?_⟩
  · rw [eq, mul_add]
    exact add_le_add (k2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) a0))
      (b2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) d0))
  have key : t ^ 31 * Z.a ^ 2 + Z.dn (orders J e e' 1 48) ^ 2 ≤ K * t ^ 48 := by
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ c0, mul_comm _ c]
    refine low.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg t0 _)
    have := neg_abs_le Z.Q
    have := le_abs_self K₀
    have := le_abs_self M
    linarith
  have hC : √K ≤ max (max C₁ C₂) √K := le_max_right _ _
  refine ⟨?_, ?_, fun γ hγ => ?_⟩
  · have h5 : Z.a ^ 2 ≤ K * t ^ 17 := by
      have p := pow_pos ht.1 31
      refine le_of_mul_le_mul_left ?_ p
      calc _ ≤ K * t ^ 48 := by linarith
        _ = _ := by ring
    exact (le_abs_self _).trans ((le_of_sq_le_mul t0 K0 (by norm_num) h5).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg t0 _)))
  · have h5 : Z.dn (orders J e e' 1 48) ^ 2 ≤ K * t ^ 48 := by linarith
    have h6 := le_of_sq_le_mul (a := 24) t0 K0 (by norm_num) h5
    rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h6
    exact (le_abs_self _).trans (h6.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg t0 _)))
  · have h5 : t ^ (Finsupp.degree γ - 1) * Z.del γ ^ 2 ≤ K * t ^ 48 := by
      have := Finset.single_le_sum (f := fun γ => t ^ (Finsupp.degree γ - 1) * Z.del γ ^ 2) (fun γ _ => mul_nonneg (pow_nonneg t0 _) (sq_nonneg _)) hγ
      change _ ≤ wsq t (orders J e e' 1 48) Z.del at this
      rw [← Z.dn_sq t0] at this
      linarith
    have h6 : Z.del γ ^ 2 ≤ K * t ^ 1 := by
      have p := pow_pos ht.1 47
      have hd := (mem_orders.1 hγ).2
      refine le_of_mul_le_mul_left ?_ p
      calc t ^ 47 * Z.del γ ^ 2 ≤ t ^ (Finsupp.degree γ - 1) * Z.del γ ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 h4.le (by omega)) (sq_nonneg _)
        _ ≤ K * t ^ 48 := h5
        _ = _ := by ring
    exact (le_of_sq_le_mul t0 K0 (by norm_num) h6).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg t0 _))

/-- **l. 17808–17814, (ng:eq:high)** -/
theorem high (Ccut K₀ : ℝ) : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioo 0 t₀, t < D.t₁ → ∀ (Λ : D.Space) (Z : State s cs Ccut t Λ),
    Z.en ≤ K₀ → Z.ln s.idxA1 ≤ C * t ^ (23 / 2 : ℝ) * Z.dn (orders J e e' 1 48) ∧
      Z.ln s.idxA1 ≤ C * t ^ (71 / 2 : ℝ) := by
  obtain ⟨_, C, t₁, _, C0, t10, hb⟩ := state_hess s hcs Ccut
  obtain ⟨_, C', t₂, _, t20, hr⟩ := rough s hcs Ccut K₀
  set N : ℝ := s.idxA1.card * ((orders J e e' 1 48).card * C ^ 2) with hN
  have N0 : 0 ≤ N := by positivity
  refine ⟨√N + √N * |C'|, min (min t₁ t₂) 1, lt_min (lt_min t10 t20) one_pos, fun t ht ht₁ Λ Z hen => ?_⟩
  have h1 := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := ht.2.trans_le (min_le_right _ _)
  have t0 := ht.1.le
  obtain ⟨K, g, -, hl, -, -⟩ := hb t ⟨ht.1, h1⟩ ht₁ Λ Z
  have hd := ((hr t ⟨ht.1, h2⟩ ht₁ Λ Z).2.2 hen).2.1
  have mem : ∀ γ ∈ s.idxA1, γ ∈ orders J e e' 1 48 := fun γ hγ => (s.mem_idxA.1 (s.mem_idxA1.1 hγ).1).1
  have b := graded_apply_sq (m := 24) t0 h3.le (I := orders J e e' 1 48) (I' := s.idxA1) (K := K) (fun γ hγ => (s.mem_idxA1.1 hγ).2) (fun γ hγ => (mem_orders.1 hγ).1)
    (fun γ hγ γ' hγ' => (g γ (mem γ hγ) γ' hγ').2.1) Z.del
  have el : ∑ γ ∈ s.idxA1, (∑ γ' ∈ orders J e e' 1 48, K γ γ' * Z.del γ') ^ 2 = Z.ln s.idxA1 ^ 2 := by
    rw [Z.ln_sq]
    exact Finset.sum_congr rfl fun γ hγ => by rw [hl γ (mem γ hγ)]
  rw [el, ← Z.dn_sq t0] at b
  have h4 : Z.ln s.idxA1 ≤ √N * t ^ (23 / 2 : ℝ) * Z.dn (orders J e e' 1 48) := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg t0 _)) (Z.dn_nonneg _)))
    rw [mul_pow, mul_pow, Real.sq_sqrt N0, rpow_sq t0 (n := 23) (by norm_num), mul_assoc]
    exact b
  have p := Real.rpow_nonneg t0 (23 / 2)
  have S0 := Real.sqrt_nonneg N
  refine ⟨h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) p) (Z.dn_nonneg _)), ?_⟩
  have h5 : Z.dn (orders J e e' 1 48) ≤ |C'| * t ^ 24 := hd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg t0 _))
  have e : t ^ (71 / 2 : ℝ) = t ^ (23 / 2 : ℝ) * t ^ 24 := by
    rw [← Real.rpow_natCast t 24, ← Real.rpow_add ht.1]; norm_num
  calc _ ≤ √N * t ^ (23 / 2 : ℝ) * (|C'| * t ^ 24) := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ = √N * |C'| * t ^ (71 / 2 : ℝ) := by rw [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left S0) (Real.rpow_nonneg t0 _)

end SGF.SlowText.Data

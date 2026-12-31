module
public import SinkhornGradientFlow.Flow.DenseTargets
public import SinkhornGradientFlow.Dense.Perturb
public import SinkhornGradientFlow.Scaling.LogCutoff
import SinkhornGradientFlow.Generic.LogRatio
import SinkhornGradientFlow.Flow.AverageLimit
import SinkhornGradientFlow.Flow.SeparatedApproxScale

/-! # Four claims of the proof of Theorem 2.14 in the form of the text, l. 10331–10399 -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF SGF.Dense SGF.Scaling
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace SGF.SingleText

section general
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **l. 10331–10337**: the error of the logarithmic cutoff for a function of class `C²`, with `g = Q - U_τ` -/
theorem cutoff_error_two {g : V → ℝ} (hg : ContDiff ℝ 2 g) {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ K) :
    ∃ C ≥ 0, ∀ R, Real.exp 1 ≤ R → ∀ x v : V,
      |iteratedFDeriv ℝ 2 (fun y => logCutoff R y * g y) x ![v, v] - logCutoff R x * iteratedFDeriv ℝ 2 g x ![v, v]| ≤
        C / Real.log R * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hgr⟩ := growth_of_hessian hg hK h
  obtain ⟨C1, hC1, h1⟩ := exists_logCutoff_bound (V := V) (k := 1) le_rfl
  obtain ⟨C2, hC2, h2⟩ := exists_logCutoff_bound (V := V) (k := 2) (by norm_num)
  refine ⟨2 * (C1 * (2 * C)) + C2 * (2 * C), by positivity, fun R hR x v => ?_⟩
  have hR1 : 1 < R := (Real.one_lt_exp_iff.2 one_pos).trans_le hR
  have hL : 0 < Real.log R := Real.log_pos hR1
  have cχ : ContDiff ℝ ∞ (logCutoff R : V → ℝ) := contDiff_logCutoff hR1
  have cχ2 : ContDiff ℝ 2 (logCutoff R : V → ℝ) := cχ.of_le (by simp)
  set c := logCutoff R x with hc
  have e0 : (fun y => logCutoff R y * g y) = fun y => (logCutoff R y - c) * g y + c * g y := by funext y; ring
  have e1 : iteratedFDeriv ℝ 2 (fun y => logCutoff R y * g y) x = iteratedFDeriv ℝ 2 (fun y => (logCutoff R y - c) * g y) x + c • iteratedFDeriv ℝ 2 g x := by
    rw [e0]
    have h3 : ContDiffAt ℝ 2 (fun y => (logCutoff R y - c) * g y) x := ((cχ2.sub contDiff_const).mul hg).contDiffAt
    have h4 : ContDiffAt ℝ 2 (fun y => c * g y) x := (contDiff_const.mul hg).contDiffAt
    refine (iteratedFDeriv_add_apply (f := fun y => (logCutoff R y - c) * g y) (g := fun y => c * g y) (i := 2) h3 h4).trans ?_
    congr 1
    exact iteratedFDeriv_const_smul_apply (a := c) (f := g) (i := 2) hg.contDiffAt
  rw [e1, add_apply, smul_apply, smul_eq_mul, add_sub_cancel_right]
  have h3 : ‖iteratedFDeriv ℝ 2 (fun y => (logCutoff R y - c) * g y) x‖ ≤ (2 * (C1 * (2 * C)) + C2 * (2 * C)) / Real.log R := by
    refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := 2) (cχ2.sub contDiff_const) hg x (n := 2) (by norm_num)).trans ?_
    have hd : ∀ k, 1 ≤ k → iteratedFDeriv ℝ k (fun y => logCutoff R y - c) x = iteratedFDeriv ℝ k (logCutoff R) x := fun k hk => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, show fderiv ℝ (fun y => logCutoff R y - c) = fderiv ℝ (logCutoff R) from funext fun y => fderiv_sub_const c]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hd 1 le_rfl, hd 2 (by norm_num)]
    simp only [norm_iteratedFDeriv_zero, ← hc, sub_self, norm_zero, mul_zero, zero_mul, zero_add, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_ofNat]
    obtain ⟨a1, b1⟩ := h1 R hR x
    obtain ⟨a2, b2⟩ := h2 R hR x
    obtain ⟨g1, g0⟩ := hgr x
    rw [pow_one] at a1
    rw [norm_iteratedFDeriv_zero] at g0
    set X1 := ‖iteratedFDeriv ℝ 1 (logCutoff R) x‖
    set X2 := ‖iteratedFDeriv ℝ 2 (logCutoff R) x‖
    have n1 : 0 ≤ X1 := norm_nonneg _
    have n2 : 0 ≤ X2 := norm_nonneg _
    have p1 : X1 * ‖iteratedFDeriv ℝ 1 g x‖ ≤ C1 / Real.log R * (2 * C) := by
      calc _ ≤ X1 * (C * (1 + ‖x‖)) := by gcongr
        _ = C * (X1 + X1 * ‖x‖) := by ring
        _ ≤ C * (C1 / Real.log R + C1 / Real.log R) := by gcongr
        _ = _ := by ring
    have p2 : X2 * ‖g x‖ ≤ C2 / Real.log R * (2 * C) := by
      calc _ ≤ X2 * (C * (1 + ‖x‖ ^ 2)) := by gcongr
        _ = C * (X2 + X2 * ‖x‖ ^ 2) := by ring
        _ ≤ C * (C2 / Real.log R + C2 / Real.log R) := by gcongr
        _ = _ := by ring
    have e7 : ‖iteratedFDeriv ℝ (2 - 2) g x‖ = ‖g x‖ := norm_iteratedFDeriv_zero
    rw [e7]
    calc _ = 2 * (X1 * ‖iteratedFDeriv ℝ 1 g x‖) + X2 * ‖g x‖ := by ring
      _ ≤ 2 * (C1 / Real.log R * (2 * C)) + C2 / Real.log R * (2 * C) := by gcongr
      _ = _ := by ring
  exact abs_iteratedFDeriv_two_le h3 v

/-- **l. 10345–10354**: `(H_{αε} v)(α·) → v` in every `C_b^l` as `α → 1` and `ε → 0` -/
theorem average_tendsto {ι : Type} {l : Filter ι} {v : V → ℝ} (hv : ContDiff ℝ ∞ v) {C : ℕ → ℝ}
    (hC : ∀ j x, ‖iteratedFDeriv ℝ j v x‖ ≤ C j) {K : ℝ} (hK : ∀ x, ‖x‖ * ‖fderiv ℝ v x‖ ≤ K) {a s : ι → ℝ}
    (ha : Tendsto a l (𝓝 1)) (hs : Tendsto s l (𝓝 0)) (ha1 : ∀ᶠ i in l, 0 < a i ∧ a i ≤ 1) :
    SmallJets l fun i x => heat (s i) v (a i • x) - v x := by
  have hM : ∀ x, |v x| ≤ C 0 := fun x => by simpa [norm_iteratedFDeriv_zero] using hC 0 x
  have hD : ∀ x, ‖fderiv ℝ v x‖ ≤ C 1 := fun x => by rw [← norm_iteratedFDeriv_one]; exact hC 1 x
  have h1 : ∀ᶠ i in l, |a i| ≤ 1 := ha1.mono fun i h => abs_le.2 ⟨by linarith [h.1], h.2⟩
  have h2 : ∀ᶠ i in l, ContDiff ℝ ∞ (fun x => heat (s i) v (a i • x)) := h1.mono fun i h => (jets_heat hv hC _ _ h).1
  have b1 : BddJets l fun i x => heat (s i) v (a i • x) := .of_forall fun j => ⟨C j, h1.mono fun i h => (jets_heat hv hC _ _ h).2 j⟩
  have b2 : BddJets l fun _ : ι => v := .const v fun j => ⟨C j, hC j⟩
  refine SmallJets.of_bdd (b1.sub b2 h2 (.of_forall fun _ => hv)) (h2.mono fun i h => h.sub hv) fun δ hδ => ?_
  set K' := max (C 1) K with hK'
  have t1 : Tendsto (fun i => K' * √(s i) * ∫ z : V, ‖z‖ ∂stdGaussian V + K' * (1 - a i) / a i) l (𝓝 0) := by
    have h3 : Tendsto (fun i => √(s i)) l (𝓝 0) := by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hs
    have h4 := ((h3.const_mul K').mul_const (∫ z : V, ‖z‖ ∂stdGaussian V)).add (((ha.const_sub 1).const_mul K').div ha one_ne_zero)
    simpa using h4
  filter_upwards [t1.eventually (Iic_mem_nhds hδ), ha1] with i h3 h4 x
  exact (abs_heat_sub_le hv (fun x => (hD x).trans (le_max_left _ _)) (fun x => (hK x).trans (le_max_right _ _)) hM (s := s i) h4.1 h4.2 x).trans h3

end general

variable {d : ℕ}

/-- the potentials with the bound `r j ≤ inf_t W₁(q_t, p')` for infinitely many `j`, on a relative neighborhood of the target
and a ball of initial laws, l. 10363–10384 -/
def lowerPots (K : ℕ∞) (m L : ℝ) (ε : ℕ → Coeff) (r : ℕ → ℝ) : Set (NormPot (E d) K m L) :=
  {U | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, ∃ B 𝒰 : Set (PTwo (E d)), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
    ∀ p' ∈ 𝒰 ∩ targetClass 2 m L, ∀ q, IsFlow (fun _ => ε j) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t → r j ≤ W1 (q t) p'}

theorem isOpen_lowerBound (ε : Coeff) (m L r : ℝ) : IsOpen {p : PTwo (E d) | ∃ B 𝒰 : Set (PTwo (E d)), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
    ∀ p' ∈ 𝒰 ∩ targetClass 2 m L, ∀ q, IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t → r ≤ W1 (q t) p'} :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨B, 𝒰, h1, h2, h3, h4⟩ => ⟨𝒰, fun _ hp' => ⟨B, 𝒰, h1, h2, hp', h4⟩, h2, h3⟩

theorem lowerBound_of_isSeparated {ε : Coeff} {m L r : ℝ} {p : PTwo (E d)} (h : IsSeparated ε m L r p) : ∃ B 𝒰 : Set (PTwo (E d)), IsGoodBall B ∧ IsOpen 𝒰 ∧ p ∈ 𝒰 ∧
    ∀ p' ∈ 𝒰 ∩ targetClass 2 m L, ∀ q, IsFlow (fun _ => ε) p' q → q 0 ∈ B → ∀ t : ℝ, 0 ≤ t → r ≤ W1 (q t) p' := by
  obtain ⟨B, 𝒰, φ, h1, h2, h3, -, -, h6⟩ := h
  exact ⟨B, 𝒰, h1, h2, h3, fun p' hp' q hq hq0 t ht => (h6 p' hp' q hq hq0 t ht).1.trans (h6 p' hp' q hq hq0 t ht).2⟩

/-- the `G_δ` part of `NormPot.dense_gdelta`, without a density hypothesis -/
theorem _root_.SGF.NormPot.gdelta {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {m L : ℝ} {K : ℕ∞}
    (hK : 2 ≤ K) (hm : 0 < m) {G : ℕ → Set (PTwo V)} (hG : ∀ j, IsOpen (G j)) :
    IsGδ {U : NormPot V K m L | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, p ∈ G j} := by
  choose law hlaw using fun U : NormPot V K m L => U.exists_law hK hm
  have hc := NormPot.continuous_law hK hm hlaw
  let O : ℕ → Set (NormPot V K m L) := fun N => ⋃ j, ⋃ (_ : N ≤ j), law ⁻¹' G j
  have hO : ∀ N, IsOpen (O N) := fun N => isOpen_iUnion fun j => isOpen_iUnion fun _ => (hG j).preimage hc
  have e : {U : NormPot V K m L | ∃ p, HasPotential p U.1 ∧ ∀ N : ℕ, ∃ j ≥ N, p ∈ G j} = ⋂ N, O N := by
    ext U
    simp only [mem_ofPred_eq, mem_iInter, O, mem_iUnion, mem_preimage, exists_prop]
    refine ⟨?_, fun h => ⟨law U, hlaw U, h⟩⟩
    rintro ⟨p, hp, h⟩
    rwa [(hlaw U).unique hp]
  rw [e]
  exact .iInter_of_isOpen hO

/-- the larger sets are dense because the smaller ones are, and `G_δ` by the same argument -/
theorem lowerPots_of_separated {K : ℕ∞} (hK : 2 ≤ K) {m L : ℝ} (hm : 0 < m) {ε : ℕ → Coeff} {r : ℕ → ℝ} (h : Dense (separatedPots (d := d) K m L ε r)) :
    IsGδ (lowerPots (d := d) K m L ε r) ∧ Dense (lowerPots (d := d) K m L ε r) := by
  refine ⟨NormPot.gdelta hK hm fun j => isOpen_lowerBound (ε j) m L (r j), h.mono ?_⟩
  rintro U ⟨p, hp, hU⟩
  exact ⟨p, hp, fun N => (hU N).imp fun j hj => ⟨hj.1, lowerBound_of_isSeparated hj.2⟩⟩

/-- **l. 10373–10388 and 10390–10399**: the sets of the source, defined by the bound for `W₁` alone, are dense `G_δ` sets -/
theorem dense_lowerPots (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) : ∃ c₀ > 0, ∀ m L : ℝ, 0 < m → L / m = Λ → ∀ ε : ℕ → Coeff,
    Tendsto (fun j => (ε j).1) atTop (𝓝 0) →
    (∀ k : ℕ, 2 ≤ k → IsGδ (lowerPots (d := d) k m L ε fun j => c₀ / √k * sharpRate m (ε j).1) ∧
      Dense (lowerPots (d := d) k m L ε fun j => c₀ / √k * sharpRate m (ε j).1)) ∧
    ∀ om : ℝ → ℝ, Tendsto om (𝓝[>] 0) (𝓝 0) → IsGδ (lowerPots (d := d) ⊤ m L ε fun j => om (ε j).1 * sharpRate m (ε j).1) ∧
      Dense (lowerPots (d := d) ⊤ m L ε fun j => om (ε j).1 * sharpRate m (ε j).1) := by
  obtain ⟨c₀, hc₀, H⟩ := dense_separatedPots hd hΛ
  refine ⟨c₀, hc₀, fun m L hm hL ε hε => ⟨fun k hk => ?_, fun om hom => ?_⟩⟩
  · exact lowerPots_of_separated (by exact_mod_cast hk) hm ((H m L hm hL ε hε).1 k hk).2
  · exact lowerPots_of_separated le_top hm ((H m L hm hL ε hε).2 om hom).2

end SGF.SingleText

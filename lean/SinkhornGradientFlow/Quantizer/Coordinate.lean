module
public import SinkhornGradientFlow.Quantizer.MovingCuts

/-! # The rank coordinate

Manuscript, lines 12577–12611 and 12776–12800: the homeomorphism `g : [0,1] → [0,n]` with `g(Φ(x_j)) = j + θ` along the
moving cuts. This is the first assertion of Proposition B.2. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- the inverse of an increasing homeomorphism of `[0,1]` onto an interval, extended by constants -/
theorem exists_extended_inverse {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1)) (hs : StrictMonoOn φ (Icc 0 1)) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Monotone ψ ∧ (∀ θ ∈ Icc (0 : ℝ) 1, ψ (φ θ) = θ) ∧ (∀ s ≤ φ 0, ψ s = 0) ∧ (∀ s, φ 1 ≤ s → ψ s = 1) ∧
      StrictMonoOn ψ (Icc (φ 0) (φ 1)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hle : φ 0 ≤ φ 1 := hs.monotoneOn h01 h11 zero_le_one
  let F : Icc (0 : ℝ) 1 → Icc (φ 0) (φ 1) := fun x => ⟨φ x, hs.monotoneOn h01 x.2 x.2.1, hs.monotoneOn x.2 h11 x.2.2⟩
  have hF : StrictMono F := fun x y h => hs x.2 y.2 h
  have hFs : Function.Surjective F := fun y => by
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one hc y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let e := hF.orderIsoOfSurjective F hFs
  have he (x : Icc (0 : ℝ) 1) : e.symm (F x) = x := e.symm_apply_apply x
  have eq (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : IccExtend hle (fun x => (e.symm x : ℝ)) (φ θ) = θ := by
    rw [IccExtend_of_mem hle _ (F ⟨θ, hθ⟩).2]
    exact congrArg Subtype.val (he ⟨θ, hθ⟩)
  have hmono : StrictMono fun x : Icc (φ 0) (φ 1) => (e.symm x : ℝ) := fun x y h => e.symm.strictMono h
  refine ⟨IccExtend hle fun x => (e.symm x : ℝ), (continuous_subtype_val.comp e.symm.continuous).Icc_extend', ?_, eq, fun s h => ?_, fun s h => ?_, ?_⟩
  · exact hmono.monotone.IccExtend hle
  · rw [IccExtend_of_le_left hle _ h, ← IccExtend_of_le_left hle (fun x => (e.symm x : ℝ)) le_rfl]; exact eq 0 h01
  · rw [IccExtend_of_right_le hle _ h, ← IccExtend_of_right_le hle (fun x => (e.symm x : ℝ)) le_rfl]; exact eq 1 h11
  · exact hmono.strictMonoOn_IccExtend hle

/-- `n` increasing homeomorphisms onto consecutive intervals give one coordinate -/
theorem exists_glued_coordinate {n : ℕ} (hn : 1 ≤ n) {φ : ℕ → ℝ → ℝ} (hc : ∀ j < n, ContinuousOn (φ j) (Icc 0 1))
    (hs : ∀ j < n, StrictMonoOn (φ j) (Icc 0 1)) (h0 : φ 0 0 = 0) (h1 : φ (n - 1) 1 = 1) (hg : ∀ j, j + 1 < n → φ j 1 = φ (j + 1) 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ StrictMonoOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = n ∧
      ∀ j < n, ∀ θ ∈ Icc (0 : ℝ) 1, g (φ j θ) = j + θ := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ex (j : ℕ) : ∃ ψ : ℝ → ℝ, j < n → Continuous ψ ∧ Monotone ψ ∧ (∀ θ ∈ Icc (0 : ℝ) 1, ψ (φ j θ) = θ) ∧ (∀ s ≤ φ j 0, ψ s = 0) ∧
      (∀ s, φ j 1 ≤ s → ψ s = 1) ∧ StrictMonoOn ψ (Icc (φ j 0) (φ j 1)) := by
    by_cases h : j < n
    · obtain ⟨ψ, hψ⟩ := exists_extended_inverse (hc j h) (hs j h); exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ψ hψ using ex
  -- the cuts are ordered
  have hlt (j : ℕ) (hj : j < n) : φ j 0 < φ j 1 := hs j hj h01 h11 one_pos
  have ord (i j : ℕ) (hij : i < j) (hj : j < n) : φ i 1 ≤ φ j 0 := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
      · exact (ih h (by omega)).trans ((hlt j (by omega)).le.trans (hg j hj).le)
      · exact (hg i hj).le
  have val (j : ℕ) (hj : j < n) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : ∑ i ∈ Finset.range n, ψ i (φ j θ) = j + θ := by
    have l1 : φ j 0 ≤ φ j θ := (hs j hj).monotoneOn h01 hθ hθ.1
    have l2 : φ j θ ≤ φ j 1 := (hs j hj).monotoneOn hθ h11 hθ.2
    have e (i : ℕ) (hi : i ∈ Finset.range n) : ψ i (φ j θ) = if i < j then 1 else if i = j then θ else 0 := by
      rw [Finset.mem_range] at hi
      rcases lt_trichotomy i j with h | rfl | h
      · rw [ite_eq_left h]; exact (hψ i hi).2.2.2.2.1 _ ((ord i j h hj).trans l1)
      · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]; exact (hψ i hi).2.2.1 θ hθ
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact (hψ i hi).2.2.2.1 _ (l2.trans (ord j i h hi))
    rw [Finset.sum_congr rfl e, ← Finset.sum_range_add_sum_Ico _ hj.le, Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun i hi => ite_eq_left (Finset.mem_range.1 hi)), Finset.sum_eq_single_of_mem j (Finset.mem_Ico.2 ⟨le_rfl, hj⟩)
      (fun i hi hne => by rw [ite_eq_right (by have := (Finset.mem_Ico.1 hi).1; omega), ite_eq_right hne])]
    simp
  refine ⟨fun s => ∑ i ∈ Finset.range n, ψ i s, ?_, fun s hs' t ht hst => ?_, ?_, ?_, val⟩
  · exact (continuous_finsetSum _ fun i hi => (hψ i (Finset.mem_range.1 hi)).1).continuousOn
  · -- the cell which contains `s`
    have hex : ∃ j, j < n ∧ s < φ j 1 := ⟨n - 1, by omega, by rw [h1]; exact hst.trans_le ht.2⟩
    classical
    obtain ⟨hj, hsj⟩ := Nat.find_spec hex
    set j := Nat.find hex with hjdef
    have hsj0 : φ j 0 ≤ s := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, h0]; exact hs'.1
      · have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this
        have h2 := this (by omega)
        rwa [hg (j - 1) (by omega), Nat.sub_add_cancel h] at h2
    refine Finset.sum_lt_sum (fun i hi => (hψ i (Finset.mem_range.1 hi)).2.1 hst.le) ⟨j, Finset.mem_range.2 hj, ?_⟩
    obtain ⟨-, m1, -, -, -, m2⟩ := hψ j hj
    exact (m2 ⟨hsj0, hsj.le⟩ ⟨hsj0.trans (le_min hst.le hsj.le), min_le_right _ _⟩ (lt_min hst hsj)).trans_le (m1 (min_le_left _ _))
  · have := val 0 (by omega) 0 h01
    rw [h0] at this; simpa using this
  · have := val (n - 1) (by omega) 1 h11
    rw [h1] at this
    simp only [this]
    rw [Nat.cast_sub hn]; simp

variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U) (hU : StrictConvexOn ℝ univ U)
include hp hU

/-- the family of the moving cuts, for `θ ∈ [0,1]` -/
theorem HasPotential.exists_moving_cuts {N : ℕ} (hN : 2 ≤ N) {z : ℕ → EReal} (hz : IsLloyd p.meas ⊥ ⊤ (N + 1) z) :
    ∃ ξ : ℝ → ℕ → EReal, (∀ j ≤ N, ξ 0 j = z j ∧ ξ 1 j = z (j + 1) ∧ ContinuousOn (fun θ => rankOf p.meas (ξ θ j)) (Icc 0 1) ∧
        StrictMonoOn (fun θ => rankOf p.meas (ξ θ j)) (Icc 0 1)) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, IsLloyd p.meas (ξ θ 0) (ξ θ N) N (ξ θ) ∧ rankOf p.meas (ξ θ 0) = θ * rankOf p.meas (z 1)) ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ a b : ℝ, ξ θ 0 = a ∧ ξ θ N = b ∧ (a : EReal) < z 1 ∧ z N < b ∧ residMin p.meas N a b = 0 := by
  have e1 := hz.coe_toReal one_pos (by omega)
  have e2 := hz.coe_toReal (by omega : 0 < N) (by omega)
  obtain ⟨α, β, a0, b0, a1, b1, ac, bc, aS, bS, hα, hR⟩ := hp.exists_exterior hU hN hz e1.symm e2.symm
  have h12 := hp.cuts_lt hU hN hz e1.symm e2.symm
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hab (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) : α θ < β θ := by
    have k1 : α θ ≤ z 1 := a1 ▸ aS.monotoneOn hθ h11 hθ.2
    have k2 : z N ≤ β θ := b0 ▸ bS.monotoneOn h01 hθ hθ.1
    refine k1.trans_lt (lt_of_lt_of_le ?_ k2)
    rw [← e1, ← e2]; exact EReal.coe_lt_coe_iff.2 h12
  have hL (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) := hp.optCuts_lloyd (hab θ hθ) (by omega : 1 ≤ N)
  refine ⟨fun θ => optCuts p.meas N (α θ) (β θ), fun j hj => ⟨?_, ?_, ?_, ?_⟩, fun θ hθ => ⟨?_, ?_⟩, fun θ hθ => ?_⟩
  · simp only [a0, b0]
    exact hp.optCuts_eq hU (by rw [← e2]; exact EReal.bot_lt_coe _) (by omega) hz.init hj
  · simp only [a1, b1]
    exact hp.optCuts_eq hU (by rw [← e1]; exact EReal.coe_lt_top _) (by omega) hz.tail hj
  · intro θ hθ
    refine (hp.continuous_rankOf.tendsto _).comp (hp.tendsto_cuts hU (ac θ hθ) (bc θ hθ) (hab θ hθ) (by omega : 1 ≤ N) ?_
      (hp.optCuts_optimal (hab θ hθ).le (by omega)) j hj)
    exact eventually_mem_nhdsWithin.mono fun θ' hθ' => hp.optCuts_optimal (hab θ' hθ').le (by omega)
  · intro θ hθ θ' hθ' hlt
    refine hp.strictMono_rankOf ?_
    have k1 := aS hθ hθ' hlt
    have k2 := bS hθ hθ' hlt
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp only [(hL θ hθ).1, (hL θ' hθ').1]; exact k1
    rcases hj.eq_or_lt with rfl | hj
    · simp only [(hL θ hθ).2.1, (hL θ' hθ').2.1]; exact k2
    exact hp.lloyd_lt hU (hL θ hθ) (hL θ' hθ') k1.le k2.le (.inl k1) h0 hj
  · have := hL θ hθ
    simp only [this.1, this.2.1]; exact this
  · simp only [(hL θ hθ).1]; exact hα θ hθ
  · obtain ⟨a, b, ea, eb, ha, hb, h0⟩ := hR θ hθ
    have := hL θ (Ioo_subset_Icc_self hθ)
    refine ⟨a, b, by simp only [this.1]; exact ea, by simp only [this.2.1]; exact eb, ?_, ?_, h0⟩
    · rw [← e1]; exact EReal.coe_lt_coe_iff.2 ha
    · rw [← e2]; exact EReal.coe_lt_coe_iff.2 hb

/-- the residual inequalities of the definition of `g` in terms of `min(𝓡₁, -𝓡₂)` -/
theorem HasPotential.residualsHold_iff {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b) {x : ℕ → EReal} (hx : IsOptimalPartition p.meas a b N x) :
    ResidualsHold p.meas (N + 1) a b x ↔ 0 ≤ residMin p.meas N a b := by
  have hab' := EReal.coe_lt_coe_iff.2 hab
  have l := hp.optimal_isLloyd hab' hx
  have k1 := hp.optCuts_eq hU hab' (by omega : 1 ≤ N) l (by omega : 1 ≤ N)
  have k2 := hp.optCuts_eq hU hab' (by omega : 1 ≤ N) l (by omega : N - 1 ≤ N)
  rw [ResidualsHold, residMin, le_min_iff, neg_nonneg, resid1, resid2, k1, k2]
  simp only [show N + 1 - 1 = N by omega, show N + 1 - 2 = N - 1 by omega]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- the least admissible second endpoint is the zero of `min(𝓡₁, -𝓡₂)` -/
theorem HasPotential.residMin_eq_zero_of_least {N : ℕ} (hN : 2 ≤ N) {z : ℕ → EReal} (hz : IsLloyd p.meas ⊥ ⊤ (N + 1) z) {a b : ℝ} {x : ℕ → EReal}
    (ha : (a : EReal) < z 1) (hb : z N ≤ b) (hx : ResidualsHold p.meas (N + 1) a b x)
    (hm : ∀ b' x', z N ≤ (b' : ℝ) → ResidualsHold p.meas (N + 1) a b' x' → b ≤ b') : z N < b ∧ residMin p.meas N a b = 0 := by
  have e1 := (hz.coe_toReal one_pos (by omega)).symm
  have e2 := (hz.coe_toReal (by omega : 0 < N) (by omega)).symm
  have h12 := hp.cuts_lt hU hN hz e1 e2
  rw [e1, EReal.coe_lt_coe_iff] at ha
  rw [e2, EReal.coe_le_coe_iff] at hb
  obtain ⟨b₀, h1, h2⟩ := hp.exists_residMin_right hU hN hz e1 e2 ha
  have h3 : 0 ≤ residMin p.meas N a b := (hp.residualsHold_iff hU hN (show a < b by linarith) hx.1).1 hx
  have h4 : b ≤ b₀ := hm b₀ (optCuts p.meas N a b₀) (by rw [e2]; exact EReal.coe_le_coe_iff.2 h1.le)
    ((hp.residualsHold_iff hU hN (show a < b₀ by linarith) (hp.optCuts_optimal (EReal.coe_le_coe_iff.2 (by linarith)) (by omega))).2 h2.ge)
  have h5 : b = b₀ := by
    rcases h4.eq_or_lt with h | h
    · exact h
    · have := hp.residMin_mono hU hN (show a < b by linarith) h; linarith
  rw [e2, EReal.coe_lt_coe_iff, h5]
  exact ⟨h1, h2⟩

/-- the zero of `min(𝓡₁, -𝓡₂)` is the least admissible second endpoint -/
theorem HasPotential.least_of_residMin_eq_zero {N : ℕ} (hN : 2 ≤ N) {z : ℕ → EReal} (hz : IsLloyd p.meas ⊥ ⊤ (N + 1) z) {a b : ℝ} {x : ℕ → EReal}
    (ha : (a : EReal) < z 1) (hb : z N < b) (hx : IsOptimalPartition p.meas a b N x) (h0 : residMin p.meas N a b = 0) :
    ResidualsHold p.meas (N + 1) a b x ∧ ∀ b' x', z N ≤ (b' : ℝ) → ResidualsHold p.meas (N + 1) a b' x' → b ≤ b' := by
  have e1 := (hz.coe_toReal one_pos (by omega)).symm
  have e2 := (hz.coe_toReal (by omega : 0 < N) (by omega)).symm
  have h12 := hp.cuts_lt hU hN hz e1 e2
  rw [e1, EReal.coe_lt_coe_iff] at ha
  rw [e2, EReal.coe_lt_coe_iff] at hb
  refine ⟨(hp.residualsHold_iff hU hN (show a < b by linarith) hx).2 h0.ge, fun b' x' hb' hx' => ?_⟩
  rw [e2, EReal.coe_le_coe_iff] at hb'
  have h3 := (hp.residualsHold_iff hU hN (show a < b' by linarith) hx'.1).1 hx'
  by_contra hn
  have := hp.residMin_mono hU hN (show a < b' by linarith) (not_le.1 hn)
  linarith

/-- **the coordinate `g` exists** for every target with a strictly convex potential -/
theorem HasPotential.exists_isRankCoordinate {n : ℕ} (hn : 3 ≤ n) : ∃ z g, IsRankCoordinate p.meas n z g := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hN : 2 ≤ N := by omega
  obtain ⟨z, hz⟩ := hp.exists_isOptimalPartition (bot_lt_top (α := EReal)).le (N := N + 1) (by omega)
  have hl := hp.optimal_isLloyd bot_lt_top hz
  obtain ⟨ξ, h1, h2, h3⟩ := hp.exists_moving_cuts hU hN hl
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := exists_glued_coordinate (n := N + 1) (by omega) (φ := fun j θ => rankOf p.meas (ξ θ j))
    (fun j hj => (h1 j (by omega)).2.2.1) (fun j hj => (h1 j (by omega)).2.2.2)
    (by simp only [(h1 0 (by omega)).1, hl.1, rankOf_bot])
    (by simp only [show N + 1 - 1 = N by omega, (h1 N le_rfl).2.1, hl.2.1, rankOf_top])
    (fun j hj => by simp only [(h1 j (by omega)).2.1, (h1 (j + 1) (by omega)).1])
  refine ⟨z, g, hz, g1, g2, g3, g4, fun a b x ha hb hx hm j hj => ?_⟩
  simp only [show N + 1 - 1 = N by omega] at hb hm hj
  obtain ⟨hb', h0⟩ := hp.residMin_eq_zero_of_least hU hN hl ha hb hx hm
  have r0 : 0 < rankOf p.meas (z 1) := by rw [← rankOf_bot p.meas]; exact hp.strictMono_rankOf (bot_le.trans_lt ha)
  set θ := rankOf p.meas a / rankOf p.meas (z 1) with hθ
  have hθ1 : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by rw [← rankOf_bot p.meas]; exact hp.strictMono_rankOf (EReal.bot_lt_coe a)) r0, (div_lt_one r0).2 (hp.strictMono_rankOf ha)⟩
  obtain ⟨a', b', ea, eb, ha', hbz, h0'⟩ := h3 θ hθ1
  have hξ := h2 θ (Ioo_subset_Icc_self hθ1)
  have eaa : a' = a := by
    have := hξ.2
    rw [ea, hθ, div_mul_cancel₀ _ r0.ne'] at this
    exact EReal.coe_injective (hp.strictMono_rankOf.injective this)
  subst eaa
  have e1 := (hl.coe_toReal one_pos (by omega)).symm
  have e2 := (hl.coe_toReal (by omega : 0 < N) (by omega)).symm
  have ebb : b' = b := hp.residMin_zero_unique hU hN hl e1 e2 (EReal.coe_lt_coe_iff.1 (e1 ▸ ha)) (EReal.coe_lt_coe_iff.1 (e2 ▸ hb'))
    (EReal.coe_lt_coe_iff.1 (e2 ▸ hbz)) h0' h0
  subst ebb
  have h12 := hp.cuts_lt hU hN hl e1 e2
  have hab : a' < b' := ((EReal.coe_lt_coe_iff.1 (e1 ▸ ha)).trans h12).trans (EReal.coe_lt_coe_iff.1 (e2 ▸ hb'))
  have hxl := hp.optimal_isLloyd (EReal.coe_lt_coe_iff.2 hab) hx.1
  have hξ1 := hξ.1
  rw [ea, eb] at hξ1
  have k := g5 j (by omega) θ (Ioo_subset_Icc_self hθ1)
  simp only [hp.lloyd_unique hU hξ1 hxl j hj] at k
  rw [hθ, rankOf_coe] at k
  exact k

end SGF

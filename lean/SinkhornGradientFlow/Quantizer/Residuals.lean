module
public import SinkhornGradientFlow.Quantizer.LimitCuts

/-! # The two residuals

Manuscript, lines 12717–12750: monotonicity, continuity and limits of the residuals for the optimal partition between two
exterior cuts. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal
noncomputable section
namespace SGF

/-- a choice of the optimal partition of `[a,b]` into `N` cells -/
def optCuts (p : Measure ℝ) (N : ℕ) (a b : EReal) : ℕ → EReal :=
  open scoped Classical in if h : ∃ x, IsOptimalPartition p a b N x then h.choose else fun _ => a

/-- `𝓡₁(a,b)` -/
@[expose] def resid1 (p : Measure ℝ) (N : ℕ) (a : ℝ) (b : EReal) : ℝ := cellMean p ⊥ a + cellMean p a (optCuts p N a b 1) - 2 * a

/-- `𝓡₂(a,b)` -/
@[expose] def resid2 (p : Measure ℝ) (N : ℕ) (a : EReal) (b : ℝ) : ℝ := cellMean p (optCuts p N a b (N - 1)) b + cellMean p b ⊤ - 2 * b

theorem IsLloyd.tail {p : Measure ℝ} {a b : EReal} {N : ℕ} {x : ℕ → EReal} (h : IsLloyd p a b (N + 1) x) : IsLloyd p (x 1) b N fun j => x (j + 1) :=
  ⟨rfl, h.2.1, fun j hj => h.2.2.1 (j + 1) (by omega), fun j hj => h.2.2.2 (j + 1) (by omega)⟩

theorem IsLloyd.init {p : Measure ℝ} {a b : EReal} {N : ℕ} {x : ℕ → EReal} (h : IsLloyd p a b (N + 1) x) : IsLloyd p a (x N) N x :=
  ⟨h.1, rfl, fun j hj => h.2.2.1 j (by omega), fun j hj => h.2.2.2 j (by omega)⟩

variable {p : PTwo ℝ} {U : ℝ → ℝ} (hp : HasPotential p U) (hU : StrictConvexOn ℝ univ U) {N : ℕ}
include hp

theorem HasPotential.optCuts_optimal {a b : EReal} (hab : a ≤ b) (hN : 1 ≤ N) : IsOptimalPartition p.meas a b N (optCuts p.meas N a b) := by
  have h := hp.exists_isOptimalPartition hab hN
  rw [optCuts, dif_pos h]
  exact h.choose_spec

theorem HasPotential.optCuts_lloyd {a b : EReal} (hab : a < b) (hN : 1 ≤ N) : IsLloyd p.meas a b N (optCuts p.meas N a b) :=
  hp.optimal_isLloyd hab (hp.optCuts_optimal hab.le hN)

include hU

theorem HasPotential.optCuts_eq {a b : EReal} (hab : a < b) (hN : 1 ≤ N) {x : ℕ → EReal} (hx : IsLloyd p.meas a b N x) {j : ℕ} (hj : j ≤ N) :
    optCuts p.meas N a b j = x j := hp.lloyd_unique hU (hp.optCuts_lloyd hab hN) hx j hj

theorem HasPotential.resid1_anti (hN : 2 ≤ N) {a a' : ℝ} {b : EReal} (h : a < a') (hb : (a' : EReal) < b) :
    resid1 p.meas N a' b < resid1 p.meas N a b := by
  set t := a' - a with ht
  have ht0 : 0 < t := sub_pos.2 h
  have e : (a' : EReal) = a + t := by rw [← EReal.coe_add]; congr 1; rw [ht]; ring
  have hab : (a : EReal) < b := (EReal.coe_lt_coe_iff.2 h).trans hb
  have l := hp.optCuts_lloyd hab (by omega : 1 ≤ N)
  have l' := hp.optCuts_lloyd hb (by omega : 1 ≤ N)
  have hbt : b ≤ b + t := by
    calc b = b + (0 : ℝ) := by simp
      _ ≤ _ := add_le_add_right (EReal.coe_le_coe_iff.2 ht0.le) b
  have k := hp.lloyd_le_add hU l' l ht0.le e.le hbt 1 (by omega)
  have l1 : (a : EReal) < optCuts p.meas N a b 1 := by have := l.2.2.1 0 (by omega); rwa [l.1] at this
  have l1' : (a' : EReal) < optCuts p.meas N a' b 1 := by have := l'.2.2.1 0 (by omega); rwa [l'.1] at this
  have m1 := hp.cellMean_add_lt hU (EReal.bot_lt_coe a) ht0
  have m2 := hp.cellMean_add_lt hU l1 ht0
  rw [EReal.bot_add, ← e] at m1
  rw [← e] at m2
  have m3 := hp.cellMean_mono l1' (l1'.trans_le k) le_rfl k
  simp only [resid1]
  linarith

theorem HasPotential.resid1_mono (hN : 2 ≤ N) {a : ℝ} {b b' : EReal} (hb : (a : EReal) < b) (h : b < b') :
    resid1 p.meas N a b < resid1 p.meas N a b' := by
  have l := hp.optCuts_lloyd hb (by omega : 1 ≤ N)
  have l' := hp.optCuts_lloyd (hb.trans h) (by omega : 1 ≤ N)
  have l1 : (a : EReal) < optCuts p.meas N a b 1 := by have := l.2.2.1 0 (by omega); rwa [l.1] at this
  have := hp.cellMean_lt_right l1 (hp.lloyd_lt hU l l' le_rfl h.le (.inr h) one_pos hN)
  simp only [resid1]; linarith

theorem HasPotential.resid2_mono (hN : 2 ≤ N) {a a' : EReal} {b : ℝ} (h : a < a') (hb : a' < b) :
    resid2 p.meas N a b < resid2 p.meas N a' b := by
  have l := hp.optCuts_lloyd (h.trans hb) (by omega : 1 ≤ N)
  have l' := hp.optCuts_lloyd hb (by omega : 1 ≤ N)
  have l1' : optCuts p.meas N a' b (N - 1) < b := by
    have := l'.2.2.1 (N - 1) (by omega); rwa [Nat.sub_add_cancel (by omega), l'.2.1] at this
  have := hp.cellMean_lt_left (hp.lloyd_lt hU l l' h.le le_rfl (.inl h) (by omega : 0 < N - 1) (by omega)) l1'
  simp only [resid2]; linarith

theorem HasPotential.resid2_anti (hN : 2 ≤ N) {a : EReal} {b b' : ℝ} (hb : a < b) (h : b < b') :
    resid2 p.meas N a b' < resid2 p.meas N a b := by
  set t := b' - b with ht
  have ht0 : 0 < t := sub_pos.2 h
  have e : (b' : EReal) = b + t := by rw [← EReal.coe_add]; congr 1; rw [ht]; ring
  have hab : a < (b' : EReal) := hb.trans (EReal.coe_lt_coe_iff.2 h)
  have l := hp.optCuts_lloyd hb (by omega : 1 ≤ N)
  have l' := hp.optCuts_lloyd hab (by omega : 1 ≤ N)
  have hat : a ≤ a + t := by
    calc a = a + (0 : ℝ) := by simp
      _ ≤ _ := add_le_add_right (EReal.coe_le_coe_iff.2 ht0.le) a
  have k := hp.lloyd_le_add hU l' l ht0.le hat e.le (N - 1) (by omega)
  have l1 : optCuts p.meas N a b (N - 1) < b := by
    have := l.2.2.1 (N - 1) (by omega); rwa [Nat.sub_add_cancel (by omega), l.2.1] at this
  have l1' : optCuts p.meas N a b' (N - 1) < b' := by
    have := l'.2.2.1 (N - 1) (by omega); rwa [Nat.sub_add_cancel (by omega), l'.2.1] at this
  have m1 := hp.cellMean_add_lt hU (EReal.coe_lt_top b) ht0
  have m2 := hp.cellMean_add_lt hU l1 ht0
  rw [EReal.top_add_coe, ← e] at m1
  have hlt := EReal.add_lt_add_right_coe l1 t
  rw [← e] at m2 hlt
  have m3 := hp.cellMean_mono l1' hlt k le_rfl
  simp only [resid2]
  linarith

theorem HasPotential.tendsto_resid1 (hN : 2 ≤ N) {ι : Type*} {l : Filter ι} {u : ι → ℝ} {v : ι → EReal} {a : ℝ} {b : EReal}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hab : (a : EReal) < b) :
    Tendsto (fun i => resid1 p.meas N (u i) (v i)) l (𝓝 (resid1 p.meas N a b)) := by
  have hu' : Tendsto (fun i => (u i : EReal)) l (𝓝 (a : EReal)) := (continuous_coe_real_ereal.tendsto a).comp hu
  have hlt : ∀ᶠ i in l, (u i : EReal) < v i := by
    obtain ⟨c, h1, h2⟩ := exists_between hab
    filter_upwards [hu'.eventually (gt_mem_nhds h1), hv.eventually (lt_mem_nhds h2)] with i k1 k2 using k1.trans k2
  have k := hp.tendsto_cuts hU hu' hv hab (by omega : 1 ≤ N) (hlt.mono fun i hi => hp.optCuts_optimal hi.le (by omega))
    (hp.optCuts_optimal hab.le (by omega)) 1 (by omega)
  have l0 := hp.optCuts_lloyd hab (by omega : 1 ≤ N)
  have l1 : (a : EReal) < optCuts p.meas N a b 1 := by have := l0.2.2.1 0 (by omega); rwa [l0.1] at this
  have op : IsOpen {x : EReal × EReal | x.1 < x.2} := isOpen_lt continuous_fst continuous_snd
  have c1 := (hp.continuousOn_cellMean.continuousAt (op.mem_nhds (show ((⊥ : EReal), (a : EReal)) ∈ {x : EReal × EReal | x.1 < x.2} from EReal.bot_lt_coe a))).tendsto.comp
    ((tendsto_const_nhds (x := (⊥ : EReal))).prodMk_nhds hu')
  have c2 := (hp.continuousOn_cellMean.continuousAt (op.mem_nhds (show ((a : EReal), _) ∈ {x : EReal × EReal | x.1 < x.2} from l1))).tendsto.comp
    (hu'.prodMk_nhds k)
  exact (c1.add c2).sub (hu.const_mul 2)

theorem HasPotential.tendsto_resid2 (hN : 2 ≤ N) {ι : Type*} {l : Filter ι} {u : ι → EReal} {v : ι → ℝ} {a : EReal} {b : ℝ}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (hab : a < (b : EReal)) :
    Tendsto (fun i => resid2 p.meas N (u i) (v i)) l (𝓝 (resid2 p.meas N a b)) := by
  have hv' : Tendsto (fun i => (v i : EReal)) l (𝓝 (b : EReal)) := (continuous_coe_real_ereal.tendsto b).comp hv
  have hlt : ∀ᶠ i in l, u i < (v i : EReal) := by
    obtain ⟨c, h1, h2⟩ := exists_between hab
    filter_upwards [hu.eventually (gt_mem_nhds h1), hv'.eventually (lt_mem_nhds h2)] with i k1 k2 using k1.trans k2
  have k := hp.tendsto_cuts hU hu hv' hab (by omega : 1 ≤ N) (hlt.mono fun i hi => hp.optCuts_optimal hi.le (by omega))
    (hp.optCuts_optimal hab.le (by omega)) (N - 1) (by omega)
  have l0 := hp.optCuts_lloyd hab (by omega : 1 ≤ N)
  have l1 : optCuts p.meas N a b (N - 1) < b := by
    have := l0.2.2.1 (N - 1) (by omega); rwa [Nat.sub_add_cancel (by omega), l0.2.1] at this
  have op : IsOpen {x : EReal × EReal | x.1 < x.2} := isOpen_lt continuous_fst continuous_snd
  have c1 := (hp.continuousOn_cellMean.continuousAt (op.mem_nhds (show ((b : EReal), (⊤ : EReal)) ∈ {x : EReal × EReal | x.1 < x.2} from EReal.coe_lt_top b))).tendsto.comp
    (hv'.prodMk_nhds (tendsto_const_nhds (x := (⊤ : EReal))))
  have c2 := (hp.continuousOn_cellMean.continuousAt (op.mem_nhds (show (_, (b : EReal)) ∈ {x : EReal × EReal | x.1 < x.2} from l1))).tendsto.comp
    (k.prodMk_nhds hv')
  exact (c2.add c1).sub (hv.const_mul 2)

/-- `𝓡₂(a,b) → -∞` as `b → ∞`, with an explicit bound -/
theorem HasPotential.resid2_le (hN : 2 ≤ N) (a : ℝ) : ∃ c : ℝ, ∀ b : ℝ, a < b → 0 < b → resid2 p.meas N a b ≤ c - b := by
  refine ⟨cellMean p.meas (optCuts p.meas N a ⊤ (N - 1)) ⊤ + cellMean p.meas (0 : ℝ) ⊤, fun b hab hb => ?_⟩
  have hab' : (a : EReal) < b := EReal.coe_lt_coe_iff.2 hab
  have l := hp.optCuts_lloyd hab' (by omega : 1 ≤ N)
  have l' := hp.optCuts_lloyd (EReal.coe_lt_top a) (by omega : 1 ≤ N)
  have l1 : optCuts p.meas N a b (N - 1) < b := by
    have := l.2.2.1 (N - 1) (by omega); rwa [Nat.sub_add_cancel (by omega), l.2.1] at this
  have l1' : optCuts p.meas N a ⊤ (N - 1) < ⊤ := by
    have := l'.2.2.1 (N - 1) (by omega); rwa [Nat.sub_add_cancel (by omega), l'.2.1] at this
  have k1 := hp.cellMean_mono l1 l1' (hp.lloyd_mono hU l l' le_rfl le_top (N - 1) (by omega)) le_top
  have k2 := hp.cellMean_add_lt hU (EReal.coe_lt_top (0 : ℝ)) hb
  rw [EReal.top_add_coe, ← EReal.coe_add, zero_add] at k2
  simp only [resid2]; linarith

/-- `𝓡₁(a,b) → ∞` as `a → -∞`, with an explicit bound -/
theorem HasPotential.le_resid1 (hN : 2 ≤ N) (b : ℝ) : ∃ c : ℝ, ∀ a : ℝ, a < b → a < 0 → c - a ≤ resid1 p.meas N a b := by
  refine ⟨cellMean p.meas ⊥ (optCuts p.meas N ⊥ b 1) + cellMean p.meas ⊥ (0 : ℝ), fun a hab ha => ?_⟩
  have hab' : (a : EReal) < b := EReal.coe_lt_coe_iff.2 hab
  have l := hp.optCuts_lloyd hab' (by omega : 1 ≤ N)
  have l' := hp.optCuts_lloyd (EReal.bot_lt_coe b) (by omega : 1 ≤ N)
  have l1 : (a : EReal) < optCuts p.meas N a b 1 := by have := l.2.2.1 0 (by omega); rwa [l.1] at this
  have l1' : ⊥ < optCuts p.meas N ⊥ b 1 := by have := l'.2.2.1 0 (by omega); rwa [l'.1] at this
  have k1 := hp.cellMean_mono l1' l1 bot_le (hp.lloyd_mono hU l' l bot_le le_rfl 1 (by omega))
  have k2 := hp.cellMean_add_lt hU (EReal.bot_lt_coe a) (neg_pos.2 ha)
  rw [EReal.bot_add, ← EReal.coe_add, add_neg_cancel] at k2
  simp only [resid1]; linarith

end SGF

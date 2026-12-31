module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sign.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Finite coverings by germs of analytic maps

Preparation for the Lojasiewicz gradient inequality used at l. 8270 of the manuscript. A set `S` of
analytic maps fixing the origin covers if, for every choice of a neighbourhood of `0` for each map,
the images under finitely many of them already form a neighbourhood of `0`. Such families can be
composed. The examples needed are local homeomorphisms, products with the identity, power
substitutions, and the blow-up of `{x i = 0, t = 0}`.
-/

@[expose] public section

open Filter Topology Set

namespace SGF.Lojasiewicz

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `S` consists of analytic maps fixing `0`, and finitely many images of arbitrary neighbourhoods
of `0` form a neighbourhood of `0`. -/
def Covers (S : Set (F → E)) : Prop :=
  (∀ φ ∈ S, AnalyticAt ℝ φ 0 ∧ φ 0 = 0) ∧
    ∀ U : (F → E) → Set F, (∀ φ ∈ S, U φ ∈ 𝓝 0) →
      ∃ T : Set (F → E), T.Finite ∧ T ⊆ S ∧ ⋃ φ ∈ T, φ '' U φ ∈ 𝓝 (0 : E)

/-- `f` acquires the property `M` after composition with the maps of a covering family. -/
def Unif (M : (F → ℝ) → Prop) (f : E → ℝ) : Prop :=
  ∃ S : Set (F → E), Covers S ∧ ∀ φ ∈ S, M (f ∘ φ)

theorem Covers.trans_unif {M : (G → ℝ) → Prop} {S : Set (F → E)} (hS : Covers S) {f : E → ℝ}
    (h : ∀ φ ∈ S, Unif M (f ∘ φ)) : Unif M f := by
  choose! R hR hM using h
  refine ⟨{χ | ∃ φ ∈ S, ∃ ψ ∈ R φ, χ = φ ∘ ψ}, ⟨?_, fun U hU => ?_⟩, ?_⟩
  · rintro _ ⟨φ, hφ, ψ, hψ, rfl⟩
    obtain ⟨h1, h2⟩ := hS.1 φ hφ
    obtain ⟨h3, h4⟩ := (hR φ hφ).1 ψ hψ
    exact ⟨h1.comp_of_eq h3 h4, by simp [h2, h4]⟩
  · have h1 : ∀ φ ∈ S, ∃ T : Set (G → F), T.Finite ∧ T ⊆ R φ ∧
        ⋃ ψ ∈ T, ψ '' U (φ ∘ ψ) ∈ 𝓝 (0 : F) := fun φ hφ =>
      (hR φ hφ).2 (fun ψ => U (φ ∘ ψ)) fun ψ hψ => hU _ ⟨φ, hφ, ψ, hψ, rfl⟩
    choose! T hTf hTs hTn using h1
    obtain ⟨T', hf, hs, hn⟩ := hS.2 (fun φ => ⋃ ψ ∈ T φ, ψ '' U (φ ∘ ψ)) hTn
    refine ⟨⋃ φ ∈ T', (fun ψ => φ ∘ ψ) '' T φ,
      hf.biUnion fun φ hφ => (hTf φ (hs hφ)).image _, ?_, mem_of_superset hn ?_⟩
    · simp only [iUnion_subset_iff]
      rintro φ hφ _ ⟨ψ, hψ, rfl⟩
      exact ⟨φ, hs hφ, ψ, hTs φ (hs hφ) hψ, rfl⟩
    · simp only [iUnion_subset_iff]
      rintro φ hφ _ ⟨y, hy, rfl⟩
      simp only [mem_iUnion] at hy
      obtain ⟨ψ, hψ, z, hz, rfl⟩ := hy
      simp only [mem_iUnion]
      exact ⟨φ ∘ ψ, ⟨φ, hφ, ψ, hψ, rfl⟩, z, hz, rfl⟩
  · rintro _ ⟨φ, hφ, ψ, hψ, rfl⟩
    exact hM φ hφ ψ hψ

theorem Unif.congr {M : (F → ℝ) → Prop} (hM : ∀ f g : F → ℝ, f =ᶠ[𝓝 0] g → M f → M g)
    {f g : E → ℝ} (hfg : f =ᶠ[𝓝 0] g) (h : Unif M f) : Unif M g := by
  obtain ⟨S, hS, h⟩ := h
  refine ⟨S, hS, fun φ hφ => hM _ _ ?_ (h φ hφ)⟩
  obtain ⟨h1, h2⟩ := hS.1 φ hφ
  have h3 : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [h2] using h1.continuousAt.tendsto
  exact h3.eventually hfg

/-- A single map with a continuous right inverse near `0` covers. -/
theorem covers_singleton {φ : F → E} (hφ : AnalyticAt ℝ φ 0) (hφ0 : φ 0 = 0) {ψ : E → F}
    (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0 = 0) (h : ∀ᶠ x in 𝓝 0, φ (ψ x) = x) :
    Covers ({φ} : Set (F → E)) := by
  refine ⟨by rintro _ rfl; exact ⟨hφ, hφ0⟩, fun U hU => ⟨{φ}, finite_singleton _, subset_rfl, ?_⟩⟩
  have h1 : ψ ⁻¹' U φ ∈ 𝓝 (0 : E) := hψ.preimage_mem_nhds (by rw [hψ0]; exact hU φ rfl)
  filter_upwards [h1, h] with x hx hx'
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
  exact ⟨ψ x, hx, hx'⟩

theorem covers_id : Covers ({id} : Set (E → E)) :=
  covers_singleton analyticAt_id rfl continuousAt_id rfl (.of_forall fun _ => rfl)

theorem covers_equiv (e : F ≃L[ℝ] E) : Covers ({⇑e} : Set (F → E)) :=
  covers_singleton (e.analyticAt 0) (map_zero e) e.symm.continuous.continuousAt (map_zero _)
    (.of_forall e.apply_symm_apply)

/-- Product with the identity of a further variable. -/
theorem Covers.prodMap {S : Set (F → E)} (hS : Covers S) :
    Covers ((fun φ => Prod.map φ (id : G → G)) '' S) := by
  refine ⟨?_, fun U hU => ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨h1, h2⟩ := hS.1 φ hφ
    refine ⟨?_, by simp [Prod.map, h2]⟩
    exact (h1.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  · have h1 : ∀ φ ∈ S, ∃ A ∈ 𝓝 (0 : F), ∃ B ∈ 𝓝 (0 : G), A ×ˢ B ⊆ U (Prod.map φ id) := by
      intro φ hφ
      have := hU _ ⟨φ, hφ, rfl⟩
      rwa [← Prod.mk_zero_zero, mem_nhds_prod_iff] at this
    choose! A hA B hB hAB using h1
    obtain ⟨T, hf, hs, hn⟩ := hS.2 A hA
    refine ⟨(fun φ => Prod.map φ (id : G → G)) '' T, hf.image _, image_mono hs, ?_⟩
    have hBn : ⋂ φ ∈ T, B φ ∈ 𝓝 (0 : G) := (biInter_mem hf).2 fun φ hφ => hB φ (hs hφ)
    rw [← Prod.mk_zero_zero]
    refine mem_of_superset (prod_mem_nhds hn hBn) ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    simp only [mem_iUnion, mem_iInter] at hx ht
    obtain ⟨φ, hφ, y, hy, rfl⟩ := hx
    simp only [mem_iUnion]
    exact ⟨Prod.map φ id, ⟨φ, hφ, rfl⟩, (y, t), hAB φ (hs hφ) ⟨hy, ht φ hφ⟩, rfl⟩

section Pi

variable {ι : Type*} [Fintype ι]

theorem analyticAt_apply (i : ι) (x : ι → ℝ) : AnalyticAt ℝ (fun x : ι → ℝ => x i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x

/-- The power substitution `x i = s i * y i ^ k`. -/
def powMap (k : ℕ) (s : ι → SignType) (y : ι → ℝ) : ι → ℝ := fun i => (s i : ℝ) * y i ^ k

theorem covers_powMap {k : ℕ} (hk : k ≠ 0) :
    Covers {φ : (ι → ℝ) → ι → ℝ | ∃ s : ι → SignType, (∀ i, s i ≠ 0) ∧ φ = powMap k s} := by
  refine ⟨?_, fun U hU => ⟨_, ?_, subset_rfl, ?_⟩⟩
  · rintro _ ⟨s, -, rfl⟩
    refine ⟨analyticAt_pi_iff.2 fun i => ?_, ?_⟩
    · exact analyticAt_const.mul ((analyticAt_apply i 0).pow k)
    · funext i; simp [powMap, hk]
  · refine (Set.finite_range (powMap (ι := ι) k)).subset ?_
    rintro _ ⟨s, -, rfl⟩
    exact ⟨s, rfl⟩
  · set V : Set (ι → ℝ) := ⋂ s : {s : ι → SignType // ∀ i, s i ≠ 0}, U (powMap k s) with hV
    have hVn : V ∈ 𝓝 0 := iInter_mem.2 fun s => hU _ ⟨s, s.2, rfl⟩
    set ψ : (ι → ℝ) → ι → ℝ := fun x i => |x i| ^ (k : ℝ)⁻¹ with hψ
    have hψc : Continuous ψ := continuous_pi fun i =>
      ((continuous_apply i).abs).rpow_const fun _ => Or.inr (by positivity)
    have hψ0 : ψ 0 = 0 := by funext i; simp [hψ, hk]
    filter_upwards [hψc.continuousAt.preimage_mem_nhds (by rw [hψ0]; exact hVn)] with x hx
    set s : ι → SignType := fun i => if 0 ≤ x i then 1 else -1 with hs
    have hs0 : ∀ i, s i ≠ 0 := fun i => by by_cases h : 0 ≤ x i <;> simp [hs, h]
    simp only [mem_iUnion]
    refine ⟨powMap k s, ⟨s, hs0, rfl⟩, ψ x, mem_iInter.1 hx ⟨s, hs0⟩, ?_⟩
    funext i
    simp only [powMap, hψ]
    rw [Real.rpow_inv_natCast_pow (abs_nonneg _) hk]
    by_cases h : 0 ≤ x i
    · simp [hs, h, abs_of_nonneg h]
    · simp [hs, h, abs_of_neg (not_le.1 h)]

variable [DecidableEq ι]

/-- First chart of the blow-up, centred at the ratio `a`: `t = x i * (a + s)`. -/
def blowA (i : ι) (a : ℝ) (p : (ι → ℝ) × ℝ) : (ι → ℝ) × ℝ := (p.1, p.1 i * (a + p.2))

/-- Second chart of the blow-up: `x i = t * s`. -/
def blowB (i : ι) (p : (ι → ℝ) × ℝ) : (ι → ℝ) × ℝ :=
  (Function.update p.1 i (p.1 i * p.2), p.1 i)

omit [DecidableEq ι] in
theorem analyticAt_blowA (i : ι) (a : ℝ) (p) : AnalyticAt ℝ (blowA i a) p :=
  analyticAt_fst.prod (((analyticAt_apply i _).comp analyticAt_fst).mul
    (analyticAt_const.add analyticAt_snd))

theorem analyticAt_blowB (i : ι) (p) : AnalyticAt ℝ (blowB i) p := by
  have h1 : AnalyticAt ℝ (fun p : (ι → ℝ) × ℝ => p.1 i) p :=
    (analyticAt_apply i _).comp analyticAt_fst
  refine AnalyticAt.prod (analyticAt_pi_iff.2 fun j => ?_) h1
  by_cases hj : j = i
  · subst hj
    exact (h1.mul analyticAt_snd).congr (.of_forall fun q => by simp)
  · exact ((analyticAt_apply j _).comp (analyticAt_fst (p := p))).congr
      (.of_forall fun q => by simp [hj])

theorem covers_blow (i : ι) :
    Covers (insert (blowB i) (range (blowA i)) : Set ((ι → ℝ) × ℝ → (ι → ℝ) × ℝ)) := by
  refine ⟨?_, fun U hU => ?_⟩
  · rintro _ (rfl | ⟨a, rfl⟩)
    · refine ⟨analyticAt_blowB i 0, Prod.ext ?_ (by simp [blowB])⟩
      simp [blowB]
    · exact ⟨analyticAt_blowA i a 0, by simp [blowA]⟩
  · obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.1 (hU (blowB i) (mem_insert _ _))
    have h1 : ∀ a : ℝ, ∃ r > 0, Metric.ball 0 r ⊆ U (blowA i a) := fun a =>
      Metric.mem_nhds_iff.1 (hU _ (mem_insert_of_mem _ ⟨a, rfl⟩))
    choose r hr hA using h1
    obtain ⟨K, -, hK⟩ := (isCompact_Icc (a := -(2 / δ)) (b := 2 / δ)).elim_nhds_subcover
      (fun a => Metric.ball a (r a)) fun a _ => Metric.ball_mem_nhds a (hr a)
    refine ⟨insert (blowB i) (blowA i '' K), (K.finite_toSet.image _).insert _,
      insert_subset_insert (image_subset_range _ _), ?_⟩
    have h2 : ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 0, ‖p‖ < δ ∧ ∀ a ∈ K, ‖p‖ < r a := by
      have h3 : ∀ c > 0, ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 0, ‖p‖ < c := fun c hc => by
        filter_upwards [Metric.ball_mem_nhds 0 hc] with p hp
        simpa using hp
      exact (h3 δ hδ).and ((Finset.eventually_all K).2 fun a _ => h3 _ (hr a))
    filter_upwards [h2] with p hp
    obtain ⟨x, t⟩ := p
    simp only [mem_iUnion]
    have hxn : ‖x‖ ≤ ‖(x, t)‖ := norm_fst_le (x, t)
    have htn : ‖t‖ ≤ ‖(x, t)‖ := norm_snd_le (x, t)
    by_cases hc : |x i| < δ / 2 * |t|
    · have ht : t ≠ 0 := by rintro rfl; simp at hc; linarith [abs_nonneg (x i)]
      refine ⟨blowB i, mem_insert _ _, (Function.update x i t, x i / t), hB ?_, ?_⟩
      · rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff]
        constructor
        · rw [pi_norm_lt_iff hδ]
          intro j
          by_cases hj : j = i
          · subst hj; simpa using htn.trans_lt hp.1
          · simpa [hj] using ((norm_le_pi_norm x j).trans hxn).trans_lt hp.1
        · rw [Real.norm_eq_abs, abs_div, div_lt_iff₀ (abs_pos.2 ht)]
          nlinarith [abs_pos.2 ht]
      · refine Prod.ext ?_ (by simp [blowB])
        simp only [blowB, Function.update_self, Function.update_idem]
        rw [mul_div_cancel₀ _ ht, Function.update_eq_self]
    · push Not at hc
      obtain ⟨z, hz, hzt⟩ : ∃ z ∈ Icc (-(2 / δ)) (2 / δ), t = x i * z := by
        by_cases h0 : x i = 0
        · refine ⟨0, ⟨by linarith [div_pos two_pos hδ], by positivity⟩, ?_⟩
          rw [h0, abs_zero] at hc
          have : |t| ≤ 0 := by
            by_contra h; push Not at h; nlinarith [mul_pos (half_pos hδ) h]
          rw [h0, abs_nonpos_iff.1 this, zero_mul]
        · refine ⟨t / x i, abs_le.1 ?_, by field_simp⟩
          rw [abs_div, div_le_div_iff₀ (abs_pos.2 h0) hδ]
          linarith
      obtain ⟨a, ha, haz⟩ := mem_iUnion₂.1 (hK hz)
      refine ⟨blowA i a, mem_insert_of_mem _ ⟨a, ha, rfl⟩, (x, z - a), hA a ?_, ?_⟩
      · rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff]
        exact ⟨hxn.trans_lt (hp.2 a ha), by simpa [Real.dist_eq] using haz⟩
      · simp [blowA, hzt]

end Pi

end SGF.Lojasiewicz

module

public import SinkhornGradientFlow.Independent.ArrayGauss
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Data.ZMod.Basic

/-! # Lemma `ng:lem:code-array` (line 15969): the scalar quadrature

Three laws on five symbols whose even cumulants of each order `4, …, 32` take both signs give a
finite sum of independent letters with the moments of the standard Gaussian up to order `32`. -/

@[expose] public section

open Finset PowerSeries
open scoped Nat NNReal

noncomputable section

namespace SGF.CodeArr

/-- the three lists -/
def fv : Fin 3 → Fin 5 → ℤ := ![![5, 0, 0, 0, 0], ![5, 5, 0, 0, 0], ![5, -5, 0, 0, 0]]

/-- their moments -/
def mz (i : Fin 3) (n : ℕ) : ℤ :=
  if n = 0 then 1 else ![5 ^ (n - 1), 2 * 5 ^ (n - 1), (1 + (-1) ^ n) * 5 ^ (n - 1)] i

lemma sum_fv (i : Fin 3) (n : ℕ) : ∑ x, fv i x ^ n = 5 * mz i n := by
  rcases n with _ | n
  · simp [mz]
  · simp only [mz, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Fin.sum_univ_five]
    fin_cases i <;> simp [fv, pow_succ] <;> (try rw [neg_pow (5 : ℤ)]) <;> ring

def chooseF (n k : ℕ) : ℕ := n ! / (k ! * (n - k)!)

/-- the table `k_0, …, k_n` of cumulants -/
def ctab (i : Fin 3) : ℕ → List ℤ
  | 0 => [0]
  | n + 1 => ctab i n ++ [mz i (n + 1) - ((List.range n).map fun j =>
      (chooseF n j : ℤ) * (ctab i n).getD (j + 1) 0 * mz i (n - j)).sum]

/-- the `n`-th cumulant -/
def cum (i : Fin 3) (n : ℕ) : ℤ := (ctab i n).getD n 0

lemma length_ctab (i : Fin 3) (n : ℕ) : (ctab i n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ctab, List.length_append, ih]; rfl

lemma getD_ctab (i : Fin 3) {j n : ℕ} (h : j ≤ n) : (ctab i n).getD j 0 = cum i j := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with h' | h'
    · rw [ctab, List.getD_append _ _ _ _ (by rw [length_ctab]; exact h'), ih (by omega)]
    · rw [show j = n + 1 by omega]; rfl

/-- `m_{n+1} = Σ_{j=0}^{n} C(n,j) k_{j+1} m_{n-j}` -/
lemma mz_rec (i : Fin 3) (n : ℕ) :
    mz i (n + 1) = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * cum i (j + 1) * mz i (n - j) := by
  have e : cum i (n + 1) = mz i (n + 1) - ∑ j ∈ range n, (n.choose j : ℤ) * cum i (j + 1) * mz i (n - j) := by
    have l : ∀ (F : ℕ → ℤ) (m : ℕ), ((List.range m).map F).sum = ∑ j ∈ range m, F j := by
      intro F m
      induction m with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
    rw [cum, ctab, List.getD_append_right _ _ _ _ (by rw [length_ctab]), length_ctab, Nat.sub_self,
      List.getD_cons_zero, l]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    have hj' := mem_range.1 hj
    rw [getD_ctab i (by omega : j + 1 ≤ n), chooseF, ← Nat.choose_eq_factorial_div_factorial hj'.le]
  rw [sum_range_succ, Nat.choose_self, Nat.sub_self, e]
  simp [mz]

lemma cum_signs : ∀ t : Fin 15, (∃ i, 0 < cum i (2 * ((t : ℕ) + 2))) ∧ ∃ i, cum i (2 * ((t : ℕ) + 2)) < 0 := by
  decide

lemma cum_one_two (i : Fin 3) : cum i 1 = mz i 1 ∧ cum i 2 = mz i 2 - mz i 1 ^ 2 := by
  revert i; decide

lemma var_pos (i : Fin 3) : 0 < cum i 2 := by revert i; decide

/-- the vector of even cumulants of `a X_i` -/
def cvec (p : ℚ × Fin 3) : Fin 15 → ℝ :=
  fun t => (p.1 : ℝ) ^ (2 * ((t : ℕ) + 2)) * (cum p.2 (2 * ((t : ℕ) + 2)) : ℝ)

def cgen : Set (Fin 15 → ℝ) := cvec '' {p | 0 < p.1}

/-- no nonzero functional is nonnegative on all the cumulant vectors -/
lemma no_functional (F : (Fin 15 → ℝ) →ₗ[ℝ] ℝ) (h : ∀ v ∈ cgen, 0 ≤ F v) : F = 0 := by
  classical
  by_contra hF
  set c : Fin 15 → ℝ := fun t => F (Pi.single t 1) with hc
  have rep : ∀ v, F v = ∑ t, v t * c t := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [hc, map_sum]
  have ne : (univ.filter fun t => c t ≠ 0).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e
    refine hF (LinearMap.ext fun v => ?_)
    rw [rep]
    refine sum_eq_zero fun t _ => ?_
    have : c t = 0 := by
      by_contra ht
      exact notMem_empty t (e ▸ mem_filter.2 ⟨mem_univ _, ht⟩)
    rw [this, mul_zero]
  set t0 := (univ.filter fun t => c t ≠ 0).min' ne with ht0
  have c0 : c t0 ≠ 0 := (mem_filter.1 (min'_mem _ ne)).2
  have low : ∀ t < t0, c t = 0 := fun t ht => by
    by_contra h'
    exact absurd (min'_le _ t (mem_filter.2 ⟨mem_univ _, h'⟩)) (not_le.2 (ht0 ▸ ht))
  obtain ⟨i, hi⟩ : ∃ i, c t0 * (cum i (2 * ((t0 : ℕ) + 2)) : ℝ) < 0 := by
    rcases lt_or_gt_of_ne c0 with hc0 | hc0
    · obtain ⟨i, hi⟩ := (cum_signs t0).1
      exact ⟨i, mul_neg_of_neg_of_pos hc0 (by exact_mod_cast hi)⟩
    · obtain ⟨i, hi⟩ := (cum_signs t0).2
      exact ⟨i, mul_neg_of_pos_of_neg hc0 (by exact_mod_cast hi)⟩
  set g : ℝ → ℝ := fun a => ∑ t : Fin 15, a ^ (2 * ((t : ℕ) - (t0 : ℕ))) * (cum i (2 * ((t : ℕ) + 2)) : ℝ) * c t with hg
  have g0 : g 0 = c t0 * (cum i (2 * ((t0 : ℕ) + 2)) : ℝ) := by
    change ∑ t : Fin 15, (0 : ℝ) ^ (2 * ((t : ℕ) - (t0 : ℕ))) * (cum i (2 * ((t : ℕ) + 2)) : ℝ) * c t = _
    rw [sum_eq_single t0]
    · rw [Nat.sub_self, mul_zero, pow_zero, one_mul, mul_comm]
    · intro t _ ht
      rcases lt_or_gt_of_ne ht with h' | h'
      · rw [low t h', mul_zero]
      · have : 2 * ((t : ℕ) - (t0 : ℕ)) ≠ 0 := by
          have : (t0 : ℕ) < t := h'
          omega
        rw [zero_pow this, zero_mul, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  have gc : Continuous g := continuous_finsetSum _ fun t _ =>
    ((continuous_id.pow _).mul continuous_const).mul continuous_const
  have lim : Filter.Tendsto (fun n : ℕ => g ((1 : ℝ) / (n + 1))) Filter.atTop (nhds (g 0)) :=
    (gc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (g0 ▸ hi)).exists
  set a : ℚ := 1 / (n + 1) with ha
  have a0 : 0 < a := by positivity
  have ac : (a : ℝ) = 1 / (n + 1) := by rw [ha]; push_cast; ring
  have val : F (cvec (a, i)) = (a : ℝ) ^ (2 * ((t0 : ℕ) + 2)) * g a := by
    rw [rep, hg, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rcases lt_or_ge t t0 with h' | h'
    · rw [low t h']; ring
    · have e : 2 * ((t : ℕ) + 2) = 2 * ((t0 : ℕ) + 2) + 2 * ((t : ℕ) - (t0 : ℕ)) := by
        have : (t0 : ℕ) ≤ t := h'
        omega
      change (a : ℝ) ^ (2 * ((t : ℕ) + 2)) * (cum i (2 * ((t : ℕ) + 2)) : ℝ) * c t = _
      nth_rewrite 1 [e]
      rw [pow_add]; ring
  have := h _ ⟨(a, i), a0, rfl⟩
  rw [val, ac] at this
  exact absurd this (not_le.2 (mul_neg_of_pos_of_neg (by positivity) hn))

/-- the cone generated by the cumulant vectors is everything -/
lemma cone_top : Submodule.span ℝ≥0 cgen = ⊤ := by
  set C : Submodule ℝ≥0 (Fin 15 → ℝ) := Submodule.span ℝ≥0 cgen with hC
  by_contra hne
  have gen : cgen ⊆ C := Submodule.subset_span
  have conv : Convex ℝ (C : Set (Fin 15 → ℝ)) := by
    intro x hx y hy a b ha hb _
    exact C.add_mem (C.smul_mem ⟨a, ha⟩ hx) (C.smul_mem ⟨b, hb⟩ hy)
  have span : Submodule.span ℝ cgen = ⊤ := by
    by_contra h
    obtain ⟨F, F0, hF⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h) inferInstance
    refine F0 (no_functional F fun v hv => le_of_eq ?_)
    have : F v ∈ (Submodule.span ℝ cgen).map F := Submodule.mem_map_of_mem (Submodule.subset_span hv)
    rw [hF, Submodule.mem_bot] at this
    exact this.symm
  have int : (interior (C : Set (Fin 15 → ℝ))).Nonempty := by
    have z0 : (0 : Fin 15 → ℝ) ∈ (C : Set (Fin 15 → ℝ)) := C.zero_mem
    rw [conv.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, z0⟩]
    refine top_le_iff.1 (span ▸ Submodule.span_le.2 fun v hv => ?_)
    have := vsub_mem_vectorSpan ℝ (gen hv : v ∈ (C : Set (Fin 15 → ℝ))) z0
    rwa [vsub_eq_sub, sub_zero] at this
  have z : (0 : Fin 15 → ℝ) ∉ interior (C : Set (Fin 15 → ℝ)) := by
    intro h0
    refine hne (top_le_iff.1 fun x _ => ?_)
    have nb := mem_interior_iff_mem_nhds.1 h0
    have t : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1)) • x) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
      rwa [zero_smul] at this
    obtain ⟨n, hn⟩ := (t.eventually_mem nb).exists
    have : x = (((n : ℝ≥0) + 1)) • (((1 : ℝ) / (n + 1)) • x) := by
      rw [NNReal.smul_def, smul_smul]
      have : (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) * (1 / (n + 1)) = 1 := by
        push_cast; field_simp
      rw [this, one_smul]
    rw [this]
    exact C.smul_mem _ hn
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point conv.interior isOpen_interior z
  simp only [map_zero] at hf
  have le : ∀ v ∈ C, f v ≤ 0 := by
    intro v hv
    have : v ∈ closure (interior (C : Set (Fin 15 → ℝ))) := by
      rw [conv.closure_interior_eq_closure_of_nonempty_interior int]
      exact subset_closure hv
    exact closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const) this
  have := no_functional (-(f : (Fin 15 → ℝ) →ₗ[ℝ] ℝ)) fun v hv => by
    simpa using le v (gen hv)
  obtain ⟨p, hp⟩ := int
  have h1 := hf p hp
  have h2 := LinearMap.congr_fun this p
  simp at h2
  rw [h2] at h1
  exact lt_irrefl _ h1

/-- a positive relation with integer coefficients among cumulant vectors -/
theorem exists_relation : ∃ (N : ℕ) (p : Fin N → ℚ × Fin 3) (m : Fin N → ℕ), 0 < N ∧
    (∀ l, 0 < (p l).1) ∧ (∀ l, 0 < m l) ∧ ∀ t, ∑ l, (m l : ℝ) * cvec (p l) t = 0 := by
  classical
  -- a convex relation
  have start : ∃ (N : ℕ) (p : Fin N → ℚ × Fin 3) (w : Fin N → ℝ), (∀ l, 0 < (p l).1) ∧ (∀ l, 0 ≤ w l) ∧
      ∑ l, w l = 1 ∧ ∀ t, ∑ l, w l * cvec (p l) t = 0 := by
    set p0 : ℚ × Fin 3 := (1, 0) with hp0
    have mem : -cvec p0 ∈ Submodule.span ℝ≥0 cgen := by rw [cone_top]; trivial
    obtain ⟨n, f, g, e⟩ := Submodule.mem_span_set'.1 mem
    choose q hq eq using fun l => (g l).2
    set W : ℝ := 1 + ∑ l, (f l : ℝ) with hW
    have W0 : 0 < W := by
      have : (0 : ℝ) ≤ ∑ l, (f l : ℝ) := sum_nonneg fun l _ => (f l).2
      rw [hW]; linarith
    refine ⟨n + 1, Fin.cons p0 q, fun l => (Fin.cons (1 : ℝ) (fun l => (f l : ℝ)) : Fin (n + 1) → ℝ) l / W,
      Fin.cases (by simp [hp0]) (fun l => by simpa using hq l),
      Fin.cases (by simp [W0.le]) (fun l => by simpa using div_nonneg (f l).2 W0.le), ?_, fun t => ?_⟩
    · rw [← sum_div, Fin.sum_cons, ← hW, div_self W0.ne']
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have h := congrFun e t
      rw [Finset.sum_apply, Pi.neg_apply] at h
      have h' : ∑ l, (f l : ℝ) * cvec (q l) t = -cvec p0 t := by
        rw [← h]
        exact sum_congr rfl fun l _ => by rw [eq l]; rfl
      rw [sum_congr rfl fun l _ => div_mul_eq_mul_div (f l : ℝ) W (cvec (q l) t), ← sum_div, h']
      ring
  obtain ⟨N, p, w, pp, w0, w1, wr⟩ := start
  -- minimal support
  let P : ℕ → Prop := fun k => ∃ s : Finset (Fin N), s.card = k ∧ ∃ w : Fin N → ℝ, (∀ l ∈ s, 0 ≤ w l) ∧
    ∑ l ∈ s, w l = 1 ∧ ∀ t, ∑ l ∈ s, w l * cvec (p l) t = 0
  have ex : ∃ k, P k := ⟨_, univ, rfl, w, fun l _ => w0 l, w1, wr⟩
  obtain ⟨s, sc, u, u0, u1, ur⟩ := Nat.find_spec ex
  have mini : ∀ (s' : Finset (Fin N)) (u' : Fin N → ℝ), (∀ l ∈ s', 0 ≤ u' l) → ∑ l ∈ s', u' l = 1 →
      (∀ t, ∑ l ∈ s', u' l * cvec (p l) t = 0) → s.card ≤ s'.card := fun s' u' a b c => by
    rw [sc]; exact Nat.find_min' ex ⟨s', rfl, u', a, b, c⟩
  have drop : ∀ (l0 : Fin N), l0 ∈ s → ∀ u' : Fin N → ℝ, (∀ l ∈ s, 0 ≤ u' l) → ∑ l ∈ s, u' l = 1 →
      (∀ t, ∑ l ∈ s, u' l * cvec (p l) t = 0) → u' l0 ≠ 0 := by
    intro l0 hl0 u' a b c h0
    have := mini (s.erase l0) u' (fun l hl => a l (mem_of_mem_erase hl))
      (by rw [sum_erase _ h0]; exact b)
      (fun t => by rw [sum_erase _ (by rw [h0, zero_mul])]; exact c t)
    exact absurd this (not_le.2 (card_erase_lt_of_mem hl0))
  have upos : ∀ l ∈ s, 0 < u l := fun l hl => lt_of_le_of_ne (u0 l hl) (drop l hl u u0 u1 ur).symm
  -- the columns are independent
  have indep : ∀ b : Fin N → ℝ, ∑ l ∈ s, b l = 0 → (∀ t, ∑ l ∈ s, b l * cvec (p l) t = 0) →
      ∀ l ∈ s, b l = 0 := by
    intro b b0 br l hl
    by_contra hb
    have pos : (s.filter fun l => 0 < b l).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro e
      have np : ∀ l ∈ s, b l ≤ 0 := fun l hl => by
        by_contra h
        exact notMem_empty l (e ▸ mem_filter.2 ⟨hl, not_le.1 h⟩)
      exact hb ((sum_eq_zero_iff_of_nonpos np).1 b0 l hl)
    obtain ⟨l0, hl0, mn⟩ := exists_min_image _ (fun l => u l / b l) pos
    have hs0 := (mem_filter.1 hl0).1
    have b00 := (mem_filter.1 hl0).2
    set τ := u l0 / b l0 with hτ
    have τ0 : 0 ≤ τ := div_nonneg (u0 l0 hs0) b00.le
    refine drop l0 hs0 (fun l => u l - τ * b l) (fun l hl => ?_) ?_ (fun t => ?_) ?_
    · rcases le_or_gt (b l) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos τ0 h
        linarith [u0 l hl]
      · have := mn l (mem_filter.2 ⟨hl, h⟩)
        rw [le_div_iff₀ h] at this
        linarith
    · rw [sum_sub_distrib, ← mul_sum, b0, mul_zero, sub_zero, u1]
    · rw [sum_congr rfl fun l _ => by rw [sub_mul, mul_assoc], sum_sub_distrib, ← mul_sum, br, ur,
        mul_zero, sub_zero]
    · rw [hτ, div_mul_cancel₀ _ b00.ne', sub_self]
  -- rationality
  set Mq : Matrix (Unit ⊕ Fin 15) s ℚ := Matrix.of fun r l =>
    Sum.elim (fun _ => 1) (fun t : Fin 15 => (p l).1 ^ (2 * ((t : ℕ) + 2)) * (cum (p l).2 (2 * ((t : ℕ) + 2)) : ℚ)) r
    with hMq
  have castM : ∀ x : s → ℝ, ((Mq.map (Rat.cast : ℚ → ℝ)).mulVec x) = Sum.elim (fun _ => ∑ l, x l)
      (fun t => ∑ l, x l * cvec (p l) t) := by
    intro x
    funext r
    rcases r with _ | t
    · simp [Matrix.mulVec, dotProduct, hMq]
    · refine sum_congr rfl fun l _ => ?_
      simp only [Matrix.map_apply, hMq, Matrix.of_apply, Sum.elim_inr, cvec]
      push_cast; ring
  have inj : Function.Injective Mq.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    set y : Fin N → ℝ := fun l => if h : l ∈ s then (x ⟨l, h⟩ : ℝ) else 0 with hy
    have ys : ∀ F : Fin N → ℝ, ∑ l ∈ s, y l * F l = ∑ l : s, (x l : ℝ) * F l := fun F => by
      rw [← sum_coe_sort]
      exact sum_congr rfl fun l _ => by simp [hy]
    have cast0 : (Mq.map (Rat.cast : ℚ → ℝ)).mulVec (fun l => (x l : ℝ)) = 0 := by
      funext r
      have h := congrArg (Rat.cast : ℚ → ℝ) (congrFun hx r)
      simpa [Matrix.mulVec, dotProduct] using h
    rw [castM] at cast0
    have z := indep y (by
        have := ys fun _ => 1
        simp only [mul_one] at this
        rw [this]; exact congrFun cast0 (.inl ()))
      (fun t => by rw [ys]; exact congrFun cast0 (.inr t))
    funext l
    have := z l l.2
    simpa [hy] using this
  obtain ⟨Lq, hL⟩ := Mq.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  set eq : Unit ⊕ Fin 15 → ℚ := Sum.elim (fun _ => 1) 0 with heq
  set q : s → ℚ := Lq eq with hq
  have qu : ∀ l : s, (q l : ℝ) = u l := by
    set Lm : Matrix s (Unit ⊕ Fin 15) ℚ := LinearMap.toMatrix' Lq with hLm
    have LM : Lm * Mq = 1 := by
      have := congrArg LinearMap.toMatrix' hL
      rwa [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
        LinearMap.toMatrix'_id] at this
    have LMr : Lm.map (Rat.cast : ℚ → ℝ) * Mq.map (Rat.cast : ℚ → ℝ) = 1 := by
      have := congrArg (fun M => M.map (Rat.castHom ℝ)) LM
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))] at this
      exact this
    have Mu : (Mq.map (Rat.cast : ℚ → ℝ)).mulVec (fun l : s => u l) = fun r => (eq r : ℝ) := by
      rw [castM]
      funext r
      rcases r with _ | t
      · simp only [Sum.elim_inl, heq, Rat.cast_one]
        rw [← u1, ← sum_coe_sort s]
      · simp only [Sum.elim_inr, heq, Pi.zero_apply, Rat.cast_zero]
        rw [← ur t, ← sum_coe_sort s]
    have h := congrArg (fun v => (Lm.map (Rat.cast : ℚ → ℝ)).mulVec v) Mu
    simp only [Matrix.mulVec_mulVec, LMr, Matrix.one_mulVec] at h
    intro l
    rw [congrFun h l, hq, ← LinearMap.toMatrix'_mulVec Lq eq]
    simp [Matrix.mulVec, dotProduct, hLm]
  have qpos : ∀ l : s, 0 < q l := fun l => by
    have := upos l l.2
    rw [← qu] at this
    exact_mod_cast this
  set Den : ℕ := ∏ l, (q l).den with hDen
  have D0 : 0 < Den := prod_pos fun l _ => (q l).den_pos
  have intq : ∀ l : s, ∃ k : ℕ, 0 < k ∧ (k : ℚ) = Den * q l := by
    intro l
    obtain ⟨c, hc⟩ : (q l).den ∣ Den := dvd_prod_of_mem _ (mem_univ l)
    have c0 : 0 < c := pos_of_mul_pos_right (hc ▸ D0) (Nat.zero_le _)
    have n0 : 0 < (q l).num := Rat.num_pos.2 (qpos l)
    refine ⟨c * (q l).num.toNat, mul_pos c0 (by omega), ?_⟩
    have e : (((q l).num.toNat : ℕ) : ℚ) = (q l).num := by
      have : (((q l).num.toNat : ℕ) : ℤ) = (q l).num := Int.toNat_of_nonneg n0.le
      exact_mod_cast this
    rw [Nat.cast_mul, e, hc, Nat.cast_mul]
    have := Rat.mul_den_eq_num (q l)
    rw [← this]; ring
  choose k k0 kq using intq
  set es := s.equivFin with hes
  have sne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at u1
      exact absurd u1 zero_ne_one
    · exact h
  refine ⟨s.card, fun l => p (es.symm l), fun l => k (es.symm l), card_pos.2 sne, fun l => pp _,
    fun l => k0 _, fun t => ?_⟩
  rw [es.symm.sum_comp fun l : s => (k l : ℝ) * cvec (p l) t]
  have : ∀ l : s, (k l : ℝ) * cvec (p l) t = Den * (u l * cvec (p l) t) := fun l => by
    have h : (k l : ℝ) = Den * (q l : ℝ) := by exact_mod_cast kq l
    rw [h, qu]; ring
  rw [sum_congr rfl fun l _ => this l, ← mul_sum, sum_coe_sort s fun l => u l * cvec (p l) t, ur, mul_zero]

end SGF.CodeArr

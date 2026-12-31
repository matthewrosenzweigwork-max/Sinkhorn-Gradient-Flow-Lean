module
public import SinkhornGradientFlow.Independent.TorusInterpolation

/-! # Lemma 5.10 (`lem:interpolation`, manuscript line 7258): interpolation at `O(d^k)` nodes -/

public section
open MeasureTheory Filter Topology Set Real Matrix
open scoped RealInnerProductSpace
namespace SGF.Interp
open SGF.Trig SGF.Nine

lemma lf_admissible {d n : ℕ} (κ : freqs d n) :
    lf n κ ∈ frequencies (standardPeriods d) ∧ ‖lf n κ‖ ^ 2 ≤ (n : ℝ) := by
  refine ⟨ivec_mem_frequencies _, ?_⟩
  rw [lf, norm_sq_ivec]
  exact_mod_cast (Finset.mem_filter.1 κ.2).2

/-- a prime block length for large `d`, with enough sites -/
lemma exists_block_length (k : ℕ) (L₀ : ℝ) (hL : 0 < L₀) : ∀ᶠ d : ℕ in atTop,
    ∃ r : ℕ, r.Prime ∧ (k + 4) * r ≤ d ∧ k + 4 ≤ r ∧ L₀ * (d : ℝ) ^ k ≤ (r : ℝ) ^ (k + 1) := by
  have h1 : ∀ᶠ d : ℕ in atTop, L₀ * (3 * (k + 4) : ℝ) ^ (k + 1) ≤ d :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, eventually_ge_atTop (3 * (k + 4) * (k + 4))] with d hd hd'
  set m := d / (3 * (k + 4)) with hm
  have hB : 0 < 3 * (k + 4) := by omega
  have hmk : k + 4 ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le hB]
    linarith
  obtain ⟨r, hr, hmr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have h3 : 3 * (k + 4) * m ≤ d := Nat.mul_div_le _ _
  have h4 : d < 3 * (k + 4) * (m + 1) := Nat.lt_mul_div_succ _ hB
  refine ⟨r, hr, ?_, by omega, ?_⟩
  · have := Nat.mul_le_mul_left (k + 4) hr2
    nlinarith
  have h5 : d ≤ 3 * (k + 4) * r := le_of_lt (lt_of_lt_of_le h4 (Nat.mul_le_mul_left _ hmr))
  have h6 : (d : ℝ) ≤ 3 * (k + 4) * r := by exact_mod_cast h5
  have h7 : (d : ℝ) ^ (k + 1) ≤ (3 * (k + 4) : ℝ) ^ (k + 1) * (r : ℝ) ^ (k + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h6 _
  have h8 : L₀ * (d : ℝ) ^ k * (3 * (k + 4) : ℝ) ^ (k + 1)
      ≤ (r : ℝ) ^ (k + 1) * (3 * (k + 4) : ℝ) ^ (k + 1) := by
    calc L₀ * (d : ℝ) ^ k * (3 * (k + 4) : ℝ) ^ (k + 1)
        = (L₀ * (3 * (k + 4) : ℝ) ^ (k + 1)) * (d : ℝ) ^ k := by ring
      _ ≤ d * (d : ℝ) ^ k := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = (d : ℝ) ^ (k + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := by rw [mul_comm ((r : ℝ) ^ (k + 1))]; exact h7
  exact le_of_mul_le_mul_right h8 (by positivity)

end SGF.Interp

open SGF SGF.Trig SGF.Nine SGF.Interp in
theorem SGF.torus_interpolation (k : ℕ) (hk : 1 ≤ k) (L₀ : ℝ) (hL : 0 < L₀) : ∀ᶠ d : ℕ in atTop,
    ∀ (N : ℕ) (w : Fin N → E d), (N : ℝ) ≤ L₀ * (d : ℝ) ^ k → ∃ (C : ℝ) (J : ℕ), 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (w' : Fin N → E d) (P : E d → ℝ),
        IsTrigPoly (standardPeriods d) (k + 3) (C * t⁻¹ ^ J) P ∧
        ∀ i, ‖w' i - w i‖ ≤ C * t ∧ P (w' i) = 0 ∧ gradient P (w' i) = 0 ∧
          ∀ u v : E d, iteratedFDeriv ℝ 2 P (w' i) ![u, v] = -⟪u, v⟫ := by
  filter_upwards [exists_block_length k L₀ hL] with d hd N w hN
  obtain ⟨r, hr, hBr, hrk, hsites⟩ := hd
  have : Fact r.Prime := ⟨hr⟩
  have hcard : Fintype.card (Fin N) ≤ Fintype.card (Site k r) := by
    have h : (N : ℝ) ≤ (r : ℝ) ^ (k + 1) := hN.trans hsites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast h
  obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le hcard
  set w1 : Fin N → E d := fun i => site hBr (σ i) with hw1
  set nodes : ℝ → Fin N → E d := fun s i => w i + s • (w1 i - w i) with hnodes
  set e := Fintype.equivFin (freqs d (k + 3) × Fin 2) with he
  set M : ℝ → Matrix (Fin N × JT d) (freqs d (k + 3) × Fin 2) ℝ :=
    fun s => LinearMap.toMatrix' (jetMap (nodes s)) with hM
  have hMv : ∀ s x, M s *ᵥ x = jetMap (nodes s) x := fun s x => by
    rw [hM, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hMa : ∀ i j x, AnalyticAt ℝ (fun s => M s i j) x := by
    intro i j x
    simp only [hM, LinearMap.toMatrix'_apply]
    exact analytic_jetMap w (fun i => w1 i - w i) i _ x
  have hsurj : ∀ b : Fin N × JT d → ℝ, ∃ x, M 1 *ᵥ x = b := by
    intro b
    have h1 : nodes 1 = fun i => site hBr (σ i) := by
      funext i; simp [hnodes, hw1]
    obtain ⟨x, hx⟩ := jet_surjective hBr hrk σ σ.injective b
    exact ⟨x, by rw [hMv, h1, hx]⟩
  set b : Fin N × JT d → ℝ := fun i => match i.2 with
    | .inr (.inr q) => if q.1.1 = q.1.2 then -1 else 0
    | _ => 0 with hb
  obtain ⟨C, J, hC, hsol⟩ := exists_solution_bound M hMa hsurj b
  set C' := max C (∑ i, ‖w1 i - w i‖ + 1) with hC'
  have hC'0 : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', J, hC'0, ?_⟩
  filter_upwards [hsol, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  obtain ⟨x, hx, hxb⟩ := ht
  set p := pc x with hp
  have hjet : ∀ i τ, jp p (nodes t i) τ = b (i, τ) := by
    intro i τ
    rw [hMv] at hx
    exact congrFun hx (i, τ)
  refine ⟨nodes t, tpoly (lf (k + 3)) p, ?_, fun i => ⟨?_, hjet i (.inl ()), ?_, fun u v => ?_⟩⟩
  · refine isTrigPoly_tpoly (standardPeriods d) _ _ _ _ (fun κ => ?_) ?_
    · have h := lf_admissible κ
      push_cast at h
      exact h
    have e1 : ∑ κ, (|(p κ).1| + |(p κ).2|) = ∑ q, |x q| := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun κ _ => by rw [Fin.sum_univ_two]; rfl
    rw [e1]
    exact hxb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (inv_nonneg.2 ht0.le) _))
  · have h : nodes t i - w i = t • (w1 i - w i) := by simp [hnodes]
    rw [h, norm_smul, Real.norm_of_nonneg ht0.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ ht0.le
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.single_le_sum (f := fun i => ‖w1 i - w i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  · have h : fderiv ℝ (tpoly (lf (k + 3)) p) (nodes t i) = 0 := by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun a => ?_)
      have h := hjet i (.inr (.inl a))
      simp only [jp] at h
      rw [← congrFun (pd_tpoly a p) (nodes t i)] at h
      simpa [pd, hb] using h
    rw [gradient, h, map_zero]
  · set P := tpoly (lf (k + 3)) p with hP
    set H := fderiv ℝ (fderiv ℝ P) (nodes t i) with hH
    have hHd : DifferentiableAt ℝ (fderiv ℝ P) (nodes t i) :=
      (((contDiff_tpoly (lf (k + 3)) p (n := 2)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero) _
    have entry : ∀ a a' : Fin d, H (EuclideanSpace.single a 1) (EuclideanSpace.single a' 1)
        = tpoly (lf (k + 3)) (dp a (dp a' p)) (nodes t i) := by
      intro a a'
      have h1 : pd (pd P a') a (nodes t i)
          = H (EuclideanSpace.single a 1) (EuclideanSpace.single a' 1) := by
        rw [pd]
        have : pd P a' = fun y => (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a' (1 : ℝ)))
            (fderiv ℝ P y) := rfl
        rw [this, fderiv_fun_comp _ (ContinuousLinearMap.differentiableAt _) hHd,
          ContinuousLinearMap.fderiv]
        rfl
      rw [← h1, hP, pd_tpoly, pd_tpoly]
    have comm : ∀ a a' : Fin d, dp a (dp a' p) = dp (k := k) a' (dp a p) := by
      intro a a'
      funext κ
      exact Prod.ext (by simp [dp]; ring) (by simp [dp]; ring)
    have val : ∀ a a' : Fin d, tpoly (lf (k + 3)) (dp a (dp a' p)) (nodes t i)
        = if a = a' then -1 else 0 := by
      have le : ∀ a a' : Fin d, a ≤ a' → tpoly (lf (k + 3)) (dp a (dp a' p)) (nodes t i)
          = if a = a' then -1 else 0 := by
        intro a a' h
        have := hjet i (.inr (.inr ⟨(a, a'), h⟩))
        simpa [jp, hb] using this
      intro a a'
      rcases le_total a a' with h | h
      · exact le a a' h
      · rw [comm, le a' a h]
        simp only [eq_comm]
    have hHm : H = -(innerSL ℝ : E d →L[ℝ] E d →L[ℝ] ℝ) := by
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun a => ?_)
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun a' => ?_)
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        ContinuousLinearMap.coe_coe, neg_apply, innerSL_apply_apply]
      rw [entry, val, innerSL_apply_apply, EuclideanSpace.inner_single_left, PiLp.single_apply]
      split_ifs <;> simp
    rw [iteratedFDeriv_two_apply]
    show H u v = -⟪u, v⟫
    rw [hHm, neg_apply, neg_apply, innerSL_apply_apply]

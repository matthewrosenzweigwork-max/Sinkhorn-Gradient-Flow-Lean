module

public import SinkhornGradientFlow.Independent.StartCutG
public import SinkhornGradientFlow.Independent.StartMehler

/-! # The bounded analytic input `m̃_T` (lines 17230 to 17256) -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat

noncomputable section

namespace SGF.StartText

variable {ι : Type} [Fintype ι]

lemma abs_eval_le_of_natDegree (P : ℝ[X]) {n : ℕ} (h : P.natDegree ≤ n) (x : ℝ) :
    |P.eval x| ≤ (∑ i ∈ Finset.range (n + 1), |P.coeff i|) * (1 + |x|) ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have a : (1 : ℝ) ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
    (pow_le_pow_right₀ a (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))

/-- one constant for the even Hermite polynomials up to degree `2N` and their first two derivatives -/
lemma exists_hermite_bound (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ Finset.Icc 1 N, ∀ x : ℝ,
    let Q : ℝ[X] := (hermite (2 * j)).map (algebraMap ℤ ℝ)
    |Q.eval x| ≤ C * (1 + |x|) ^ (2 * N) ∧ |(derivative Q).eval x| ≤ C * (1 + |x|) ^ (2 * N) ∧
      |(derivative (derivative Q)).eval x| ≤ C * (1 + |x|) ^ (2 * N) := by
  set S : ℝ[X] → ℝ := fun P => ∑ i ∈ Finset.range (2 * N + 1), |P.coeff i| with hS
  have S0 : ∀ P, 0 ≤ S P := fun P => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Q : ℕ → ℝ[X] := fun j => (hermite (2 * j)).map (algebraMap ℤ ℝ) with hQ
  set T : ℕ → ℝ := fun j => S (Q j) + S (derivative (Q j)) + S (derivative (derivative (Q j))) with hT
  have T0 : ∀ j, 0 ≤ T j := fun j => add_nonneg (add_nonneg (S0 _) (S0 _)) (S0 _)
  refine ⟨∑ j ∈ Finset.Icc 1 N, T j, Finset.sum_nonneg fun j _ => T0 j, fun j hj x => ?_⟩
  intro R
  have d0 : (Q j).natDegree ≤ 2 * N := by
    rw [hQ]
    dsimp only
    rw [(hermite_monic _).natDegree_map, natDegree_hermite]
    have := (Finset.mem_Icc.1 hj).2
    omega
  have d1 : (derivative (Q j)).natDegree ≤ 2 * N := (natDegree_derivative_le _).trans (by omega)
  have d2 : (derivative (derivative (Q j))).natDegree ≤ 2 * N := (natDegree_derivative_le _).trans (by omega)
  have le : ∀ P : ℝ[X], P.natDegree ≤ 2 * N → S P ≤ T j → |P.eval x| ≤ (∑ i ∈ Finset.Icc 1 N, T i) * (1 + |x|) ^ (2 * N) :=
    fun P d h => (abs_eval_le_of_natDegree P d x).trans (mul_le_mul_of_nonneg_right
      (h.trans (Finset.single_le_sum (fun i _ => T0 i) hj)) (by positivity))
  have a := S0 (Q j)
  have b := S0 (derivative (Q j))
  have c := S0 (derivative (derivative (Q j)))
  have Tj : T j = S (Q j) + S (derivative (Q j)) + S (derivative (derivative (Q j))) := rfl
  exact ⟨le _ d0 (by linarith), le _ d1 (by linarith), le _ d2 (by linarith)⟩

/-- the finite Gaussian integral behind the tail estimate -/
lemma integrable_tail_weight (N : ℕ) :
    Integrable (fun u : ℝ => (4 + Real.exp (u ^ 2 / 4)) * (1 + |u|) ^ (4 * N)) (gaussianReal 0 1) := by
  have w : Integrable (fun u : ℝ => Real.exp (3 * u ^ 2 / 8)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have i := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul ((√(2 * Real.pi))⁻¹)
    refine i.congr (.of_forall fun x => ?_)
    unfold gaussianPDF
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), pdf01_eq, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  refine (w.const_mul (5 * Real.exp (32 * (N : ℝ) ^ 2))).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have a : 4 + Real.exp (u ^ 2 / 4) ≤ 5 * Real.exp (u ^ 2 / 4) := by
    have : 1 ≤ Real.exp (u ^ 2 / 4) := Real.one_le_exp (by positivity)
    linarith
  have b : (1 + |u|) ^ (4 * N) ≤ Real.exp (u ^ 2 / 8 + 32 * (N : ℝ) ^ 2) := by
    have h := Real.add_one_le_exp |u|
    rw [add_comm] at h
    refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have sq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    rw [sq]
    nlinarith [sq_nonneg (|u| - 16 * N)]
  refine (mul_le_mul a b (by positivity) (by positivity)).trans (le_of_eq ?_)
  have e : Real.exp (u ^ 2 / 4) * Real.exp (u ^ 2 / 8 + 32 * (N : ℝ) ^ 2)
      = Real.exp (32 * (N : ℝ) ^ 2) * Real.exp (3 * u ^ 2 / 8) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc, e, ← mul_assoc]

lemma hermSum_neg' (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) (u : ℝ) : hermSum N a (-u) = hermSum N a u := by
  rw [hermSum_eq, hermSum_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [He_neg_even]

lemma integrable_hermSum' (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) : Integrable (hermSum N a) (gaussianReal 0 1) := by
  have e : hermSum N a = fun u => ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • a j := funext (hermSum_eq N a)
  rw [e]
  exact integrable_finsetSum _ fun j _ => (integrable_He (2 * j)).smul_const _

lemma integral_hermSum' (N : ℕ) (a : ℕ → EuclideanSpace ℝ ι) : ∫ u, hermSum N a u ∂gaussianReal 0 1 = 0 := by
  have e : hermSum N a = fun u => ∑ j ∈ Finset.Icc 1 N, He (2 * j) u • a j := funext (hermSum_eq N a)
  rw [e, integral_finsetSum _ fun j _ => (integrable_He (2 * j)).smul_const _]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [integral_smul_const, integral_He (by have := (Finset.mem_Icc.1 hj).1; omega), zero_smul]

/-- the sup bounds of the cut polynomial and its first two derivatives -/
lemma cut_sup_bounds (N : ℕ) {R η : ℝ} (R0 : 0 ≤ R) (η0 : 0 ≤ η) (P0 P1 P2 : ℝ → EuclideanSpace ℝ ι)
    (b0 : ∀ x, ‖P0 x‖ ≤ η * (1 + |x|) ^ (2 * N)) (b1 : ∀ x, ‖P1 x‖ ≤ η * (1 + |x|) ^ (2 * N))
    (b2 : ∀ x, ‖P2 x‖ ≤ η * (1 + |x|) ^ (2 * N)) (d0 : ∀ x, HasDerivAt P0 (P1 x) x) (d1 : ∀ x, HasDerivAt P1 (P2 x) x) :
    ∃ F1 F2 : ℝ → EuclideanSpace ℝ ι, (∀ x, HasDerivAt (fun u => cutG R u • P0 u) (F1 x) x) ∧
      (∀ x, HasDerivAt F1 (F2 x) x) ∧ ∀ x,
      ‖cutG R x • P0 x‖ ≤ 8 * η * Real.exp ((2 * N + 1 : ℝ) ^ 2 / 2) * (1 + R) ^ (2 * N) ∧
      ‖F1 x‖ ≤ 8 * η * Real.exp ((2 * N + 1 : ℝ) ^ 2 / 2) * (1 + R) ^ (2 * N) ∧
      ‖F2 x‖ ≤ 8 * η * Real.exp ((2 * N + 1 : ℝ) ^ 2 / 2) * (1 + R) ^ (2 * N) := by
  set E : ℝ := Real.exp ((2 * N + 1 : ℝ) ^ 2 / 2) with hE
  set S : ℝ := 8 * η * E * (1 + R) ^ (2 * N) with hS
  have S0 : 0 ≤ S := by positivity
  have prod : ∀ x (c : ℝ) (v : EuclideanSpace ℝ ι), |c| ≤ 2 * (1 + max 0 (|x| - R)) *
      Real.exp (-(max 0 (|x| - R)) ^ 2 / 2) → ‖v‖ ≤ η * (1 + |x|) ^ (2 * N) → ‖c • v‖ ≤ S / 4 := by
    intro x c v hc hv
    obtain ⟨s, hs⟩ : ∃ s, s = max 0 (|x| - R) := ⟨_, rfl⟩
    rw [← hs] at hc
    have s0 : 0 ≤ s := hs ▸ le_max_left _ _
    have xs : 1 + |x| ≤ (1 + R) * (1 + s) := by
      have : |x| - R ≤ s := hs ▸ le_max_right _ _
      nlinarith [mul_nonneg R0 s0]
    have gr : (1 + s) ^ (2 * N + 1) * Real.exp (-s ^ 2 / 2) ≤ E := by
      have h := Real.add_one_le_exp s
      rw [add_comm] at h
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add, hE]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [sq_nonneg (s - (2 * N + 1))]
    rw [norm_smul, Real.norm_eq_abs]
    have v' : ‖v‖ ≤ η * ((1 + R) ^ (2 * N) * (1 + s) ^ (2 * N)) := by
      refine hv.trans (mul_le_mul_of_nonneg_left ?_ η0)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) xs _
    refine (mul_le_mul hc v' (norm_nonneg _) (by positivity)).trans ?_
    have f : 2 * (1 + s) * Real.exp (-s ^ 2 / 2) * (η * ((1 + R) ^ (2 * N) * (1 + s) ^ (2 * N)))
        = 2 * η * (1 + R) ^ (2 * N) * ((1 + s) ^ (2 * N + 1) * Real.exp (-s ^ 2 / 2)) := by
      rw [pow_succ]
      ring
    rw [f]
    refine (mul_le_mul_of_nonneg_left gr (by positivity)).trans (le_of_eq ?_)
    rw [hS]
    ring
  have cb := fun x => cutG_bounds (u := x) R0
  refine ⟨fun u => cutG R u • P1 u + cutG₁ R u • P0 u,
    fun u => (cutG R u • P2 u + cutG₁ R u • P1 u) + (cutG₁ R u • P1 u + cutG₂ R u • P0 u),
    fun x => (hasDerivAt_cutG R x).smul (d0 x),
    fun x => ((hasDerivAt_cutG R x).smul (d1 x)).add ((hasDerivAt_cutG₁ R x).smul (d0 x)), fun x => ?_⟩
  refine ⟨(prod x _ _ (cb x).1 (b0 x)).trans (by linarith), ?_, ?_⟩
  · exact (norm_add_le _ _).trans ((add_le_add (prod x _ _ (cb x).1 (b1 x)) (prod x _ _ (cb x).2.1 (b0 x))).trans
      (by linarith))
  · refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
    have a := prod x _ _ (cb x).1 (b2 x)
    have b := prod x _ _ (cb x).2.1 (b1 x)
    have c := prod x _ _ (cb x).2.2 (b0 x)
    linarith

/-- the square of `1 - χ` against the weight -/
lemma one_sub_cutG_sq {R : ℝ} (R0 : 0 ≤ R) (u : ℝ) :
    (1 - cutG R u) ^ 2 ≤ Real.exp (-R ^ 2 / 16) * (4 + Real.exp (u ^ 2 / 4)) := by
  have le1 := cutG_le_one (u := u) R0
  have ge0 := cutG_nonneg (u := u) R0
  have f := (Real.exp_pos (-R ^ 2 / 16)).le
  rcases le_or_gt |u| (R / 2) with h | h
  · have a := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - cutG R u) (one_sub_cutG_le R0 h) 2
    have b : (2 * Real.exp (-R ^ 2 / 8)) ^ 2 = 4 * Real.exp (-R ^ 2 / 4) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num
      ring_nf
    have d : Real.exp (-R ^ 2 / 4) ≤ Real.exp (-R ^ 2 / 16) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg R])
    rw [b] at a
    have g := mul_nonneg f (Real.exp_pos (u ^ 2 / 4)).le
    nlinarith
  · have a : (1 - cutG R u) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have b : 1 ≤ Real.exp (-R ^ 2 / 16) * Real.exp (u ^ 2 / 4) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := pow_le_pow_left₀ (by linarith : 0 ≤ R / 2) h.le 2
      rw [sq_abs] at this
      linarith
    nlinarith

/-- the distance in `L²(γ)` of the recentred cut polynomial from the polynomial -/
lemma cut_l2_le (N : ℕ) {R η : ℝ} (R0 : 0 ≤ R) (P0 : ℝ → EuclideanSpace ℝ ι) (cP : Continuous P0)
    (b0 : ∀ x, ‖P0 x‖ ≤ η * (1 + |x|) ^ (2 * N)) (mP : Integrable P0 (gaussianReal 0 1))
    (P00 : ∫ u, P0 u ∂gaussianReal 0 1 = 0) :
    ∫ u, ‖(cutG R u • P0 u - ∫ x, cutG R x • P0 x ∂gaussianReal 0 1) - P0 u‖ ^ 2 ∂gaussianReal 0 1
      ≤ 4 * ((Real.exp (-R ^ 2 / 16) * η ^ 2) *
        ∫ u : ℝ, (4 + Real.exp (u ^ 2 / 4)) * (1 + |u|) ^ (4 * N) ∂gaussianReal 0 1) := by
  have cc0 : Continuous (cutG R) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_cutG R x).continuousAt
  have cF0 : Continuous fun u => cutG R u • P0 u := cc0.smul cP
  have iF0 : Integrable (fun u => cutG R u • P0 u) (gaussianReal 0 1) := by
    refine mP.norm.mono' cF0.aestronglyMeasurable (.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_of_nonneg (cutG_nonneg R0)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutG_le_one R0)
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ x, cutG R x • P0 x ∂gaussianReal 0 1 := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨Dv, hDv⟩ : ∃ Dv : ℝ → EuclideanSpace ℝ ι, ∀ u, Dv u = cutG R u • P0 u - P0 u := ⟨_, fun _ => rfl⟩
  have eD : Dv = fun u => cutG R u • P0 u - P0 u := funext hDv
  have cDv : Continuous Dv := eD ▸ cF0.sub cP
  have iD : Integrable Dv (gaussianReal 0 1) := eD ▸ iF0.sub mP
  have cDc : c = ∫ u, Dv u ∂gaussianReal 0 1 := by
    rw [eD, integral_sub iF0 mP, P00, sub_zero, hc]
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-R ^ 2 / 16) * η ^ 2 := ⟨_, rfl⟩
  rw [← hq]
  have q0 : 0 ≤ q := hq ▸ by positivity
  have pt : ∀ u, ‖Dv u‖ ^ 2 ≤ q * ((4 + Real.exp (u ^ 2 / 4)) * (1 + |u|) ^ (4 * N)) := by
    intro u
    have Du : Dv u = (cutG R u - 1) • P0 u := by
      rw [hDv, sub_smul, one_smul]
    rw [Du, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← neg_sq, neg_sub]
    have v := pow_le_pow_left₀ (norm_nonneg _) (b0 u) 2
    refine (mul_le_mul (one_sub_cutG_sq R0 u) v (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have p4 : ((1 + |u|) ^ (2 * N)) ^ 2 = (1 + |u|) ^ (4 * N) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [mul_pow, p4, hq]
    ring
  have iw := (integrable_tail_weight N).const_mul q
  have iD2 : Integrable (fun u => ‖Dv u‖ ^ 2) (gaussianReal 0 1) :=
    iw.mono' (cDv.norm.pow 2).aestronglyMeasurable (.of_forall fun u => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pt u)
  have D2 : ∫ u, ‖Dv u‖ ^ 2 ∂gaussianReal 0 1
      ≤ q * ∫ u : ℝ, (4 + Real.exp (u ^ 2 / 4)) * (1 + |u|) ^ (4 * N) ∂gaussianReal 0 1 := by
    refine (integral_mono iD2 iw pt).trans (le_of_eq ?_)
    rw [integral_const_mul]
  have cc : ‖c‖ ^ 2 ≤ ∫ u, ‖Dv u‖ ^ 2 ∂gaussianReal 0 1 := by
    have jensen : ‖c‖ ≤ ∫ u, ‖Dv u‖ ∂gaussianReal 0 1 := by
      rw [cDc]
      exact norm_integral_le_integral_norm _
    have v : (∫ u, ‖Dv u‖ ∂gaussianReal 0 1) ^ 2 ≤ ∫ u, ‖Dv u‖ ^ 2 ∂gaussianReal 0 1 := by
      have mem : MemLp (fun u => ‖Dv u‖) 2 (gaussianReal 0 1) :=
        (memLp_two_iff_integrable_sq cDv.norm.aestronglyMeasurable).2 iD2
      have h := variance_eq_sub mem
      have n := variance_nonneg (fun u => ‖Dv u‖) (gaussianReal 0 1)
      rw [h] at n
      simp only [Pi.pow_apply] at n
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) jensen 2).trans v
  have le : ∀ u, ‖cutG R u • P0 u - c - P0 u‖ ^ 2 ≤ 2 * ‖Dv u‖ ^ 2 + 2 * ‖c‖ ^ 2 := fun u => by
    have e : cutG R u • P0 u - c - P0 u = Dv u - c := by
      rw [hDv]
      abel
    rw [e]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Dv u) c) 2
    nlinarith [sq_nonneg (‖Dv u‖ - ‖c‖)]
  refine (integral_mono_of_nonneg (.of_forall fun u => sq_nonneg _) ((iD2.const_mul 2).add (integrable_const _))
    (.of_forall le)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (iD2.const_mul 2) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith

/-- the last comparison of exponentials -/
lemma cut_final {T η D R Z : ℝ} (η0 : 0 ≤ η) (D0 : 0 ≤ D) (R2 : R ^ 2 = 160 * T) (hZ : η ≤ Z)
    (hT : 2 * Z * √D ≤ T) : 4 * ((Real.exp (-R ^ 2 / 16) * η ^ 2) * D) ≤ (Real.exp (-4 * T)) ^ 2 := by
  have qe : Real.exp (-R ^ 2 / 16) = Real.exp (-5 * T) ^ 2 := by
    rw [← Real.exp_nat_mul, R2]
    congr 1
    push_cast
    ring
  have h : 2 * η * √D ≤ Real.exp T := by
    have c' : T ≤ Real.exp T := by
      have := Real.add_one_le_exp T
      linarith
    refine le_trans (le_trans ?_ hT) c'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ two_pos.le) (Real.sqrt_nonneg _)
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * η * √D) h 2
  rw [mul_pow (2 * η), Real.sq_sqrt D0] at sq
  have m2 := mul_le_mul_of_nonneg_left sq (sq_nonneg (Real.exp (-5 * T)))
  have l : 4 * ((Real.exp (-R ^ 2 / 16) * η ^ 2) * D) = Real.exp (-5 * T) ^ 2 * ((2 * η) ^ 2 * D) := by
    rw [qe]
    ring
  have r : Real.exp (-5 * T) ^ 2 * Real.exp T ^ 2 = (Real.exp (-4 * T)) ^ 2 := by
    rw [← mul_pow, ← Real.exp_add]
    congr 2
    ring
  rw [l, ← r]
  exact m2

/-- the size of the sup bound in terms of `T` -/
lemma cut_size {T η E R G C α e : ℝ} {N : ℕ} {C0 K : ℝ} (T0 : 0 ≤ T) (α0 : 0 ≤ α) (e0 : 0 ≤ e) (η0 : 0 ≤ η)
    (E0 : 0 ≤ E) (R0 : 0 ≤ R) (R1 : 1 + R ≤ 14 * (1 + T)) (hη : η = N * C0 * |K| * α * e)
    (hG : G = 16 * (N * C0 * |K|) * E * 14 ^ (2 * N)) (G0 : 0 ≤ G) (GC : G ≤ C) (NC : ((2 * N : ℕ) : ℝ) ≤ C) :
    2 * (8 * η * E * (1 + R) ^ (2 * N)) ≤ C * (1 + T) ^ C * α * e := by
  have p : (1 + R) ^ (2 * N) ≤ 14 ^ (2 * N) * (1 + T) ^ (2 * N) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) R1 _
  have a : 2 * (8 * η * E * (1 + R) ^ (2 * N)) ≤ (G * (1 + T) ^ (2 * N)) * α * e := by
    have h := mul_le_mul_of_nonneg_left p (show 0 ≤ 16 * η * E by positivity)
    have l : 2 * (8 * η * E * (1 + R) ^ (2 * N)) = 16 * η * E * (1 + R) ^ (2 * N) := by ring
    have r : (G * (1 + T) ^ (2 * N)) * α * e = 16 * η * E * (14 ^ (2 * N) * (1 + T) ^ (2 * N)) := by
      rw [hG, hη]
      ring
    rw [l, r]
    exact h
  have q : (1 + T) ^ (2 * N) ≤ (1 + T) ^ C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) NC
  refine a.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul GC q (by positivity) (G0.trans GC)) α0) e0

/-- **l. 17230–17256**: the bounded analytic input `m̃_T`, for any even centred polynomials with coefficients
`O(α e^{-aT})` -/
theorem smooth_input (N : ℕ) (K : ℝ) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ α ∈ Ioc (0 : ℝ) 1, ∀ mc : ℕ → EuclideanSpace ℝ ι,
    (∀ j ∈ Finset.Icc 1 N, ‖mc j‖ ≤ K * α * Real.exp (-0.99 * T)) → ∃ m : ℝ → EuclideanSpace ℝ ι,
      IsProfile m (C * (1 + T) ^ C * α * Real.exp (-0.99 * T)) ∧
      √(∫ u, ‖m u - hermSum N mc u‖ ^ 2 ∂gaussianReal 0 1) ≤ Real.exp (-4 * T) := by
  obtain ⟨C0, C00, HQ⟩ := exists_hermite_bound N
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ u : ℝ, (4 + Real.exp (u ^ 2 / 4)) * (1 + |u|) ^ (4 * N) ∂gaussianReal 0 1 := ⟨_, rfl⟩
  have D0 : 0 ≤ D := hD ▸ integral_nonneg fun u => by positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp ((2 * N + 1 : ℝ) ^ 2 / 2) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
  obtain ⟨G, hG⟩ : ∃ G, G = 16 * (N * C0 * |K|) * E * 14 ^ (2 * N) := ⟨_, rfl⟩
  have G0 : 0 ≤ G := hG ▸ by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (2 * G) (2 * N : ℕ) := ⟨_, rfl⟩
  have GC : G ≤ C := by
    have : 2 * G ≤ C := hC ▸ le_max_left _ _
    linarith
  have NC : ((2 * N : ℕ) : ℝ) ≤ C := hC ▸ le_max_right _ _
  refine ⟨C, max 1 (2 * (N * C0 * |K|) * √D), fun T hT α hα mc hmc => ?_⟩
  have T1 : 1 ≤ T := (le_max_left _ _).trans hT
  have T0 : 0 ≤ T := zero_le_one.trans T1
  have α0 := hα.1
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-0.99 * T) := ⟨_, rfl⟩
  rw [← he] at hmc ⊢
  have e0 : 0 < e := he ▸ Real.exp_pos _
  obtain ⟨η, hη⟩ : ∃ η, η = N * C0 * |K| * α * e := ⟨_, rfl⟩
  have η0 : 0 ≤ η := hη ▸ by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = √(160 * T) := ⟨_, rfl⟩
  have R0 : 0 ≤ R := hR ▸ Real.sqrt_nonneg _
  have R2 : R ^ 2 = 160 * T := hR ▸ Real.sq_sqrt (by linarith)
  have R1 : 1 + R ≤ 14 * (1 + T) := by
    have : R ≤ 13 * (1 + T) := by
      rw [hR, Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℝ[X], ∀ j, Q j = (hermite (2 * j)).map (algebraMap ℤ ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P : ℝ → EuclideanSpace ℝ ι, P = fun u => ∑ j ∈ Finset.Icc 1 N, (Q j).eval u • mc j := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P : ℝ → EuclideanSpace ℝ ι,
    P = fun u => ∑ j ∈ Finset.Icc 1 N, (derivative (Q j)).eval u • mc j := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : ℝ → EuclideanSpace ℝ ι,
    P = fun u => ∑ j ∈ Finset.Icc 1 N, (derivative (derivative (Q j))).eval u • mc j := ⟨_, rfl⟩
  have PH : hermSum N mc = P0 := funext fun u => by
    rw [hermSum_eq, hP0]
    exact Finset.sum_congr rfl fun j _ => by rw [He_eq_eval, hQ]
  have sumle : ∀ (f : ℕ → ℝ) (x : ℝ), (∀ j ∈ Finset.Icc 1 N, |f j| ≤ C0 * (1 + |x|) ^ (2 * N)) →
      ‖∑ j ∈ Finset.Icc 1 N, f j • mc j‖ ≤ η * (1 + |x|) ^ (2 * N) := by
    intro f x hf
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ j ∈ Finset.Icc 1 N, ‖f j • mc j‖ ≤ C0 * (1 + |x|) ^ (2 * N) * (|K| * α * e) := fun j hj => by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hf j hj) ((hmc j hj).trans ?_) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) α0.le) e0.le
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, hη]
    ring
  have b0 : ∀ x, ‖P0 x‖ ≤ η * (1 + |x|) ^ (2 * N) := fun x => by
    rw [hP0]
    exact sumle _ x fun j hj => hQ j ▸ (HQ j hj x).1
  have b1 : ∀ x, ‖P1 x‖ ≤ η * (1 + |x|) ^ (2 * N) := fun x => by
    rw [hP1]
    exact sumle _ x fun j hj => hQ j ▸ (HQ j hj x).2.1
  have b2 : ∀ x, ‖P2 x‖ ≤ η * (1 + |x|) ^ (2 * N) := fun x => by
    rw [hP2]
    exact sumle _ x fun j hj => hQ j ▸ (HQ j hj x).2.2
  have d0 : ∀ x, HasDerivAt P0 (P1 x) x := fun x => by
    rw [hP0, hP1]
    exact HasDerivAt.fun_sum fun j _ => ((Q j).hasDerivAt x).smul_const (mc j)
  have d1 : ∀ x, HasDerivAt P1 (P2 x) x := fun x => by
    rw [hP1, hP2]
    exact HasDerivAt.fun_sum fun j _ => ((derivative (Q j)).hasDerivAt x).smul_const (mc j)
  obtain ⟨F1, F2, dF0, dF1, Fb⟩ := cut_sup_bounds N R0 η0 P0 P1 P2 b0 b1 b2 d0 d1
  rw [← hE] at Fb
  obtain ⟨S, hS⟩ : ∃ S, S = 8 * η * E * (1 + R) ^ (2 * N) := ⟨_, rfl⟩
  rw [← hS] at Fb
  have S0 : 0 ≤ S := hS ▸ by positivity
  have size : 2 * S ≤ C * (1 + T) ^ C * α * e :=
    hS ▸ cut_size T0 α0.le e0.le η0 E0 R0 R1 hη hG G0 GC NC
  have cP0 : Continuous P0 := continuous_iff_continuousAt.2 fun x => (d0 x).continuousAt
  have cF0 : Continuous fun u => cutG R u • P0 u := continuous_iff_continuousAt.2 fun x => (dF0 x).continuousAt
  have iF0 : Integrable (fun u => cutG R u • P0 u) (gaussianReal 0 1) :=
    (integrable_const S).mono' cF0.aestronglyMeasurable (.of_forall fun x => (Fb x).1)
  have mP : Integrable P0 (gaussianReal 0 1) := PH ▸ integrable_hermSum' N mc
  have P00 : ∫ u, P0 u ∂gaussianReal 0 1 = 0 := PH ▸ integral_hermSum' N mc
  have L2 := cut_l2_le N (η := η) R0 P0 cP0 b0 mP P00
  rw [← hD] at L2
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ x, cutG R x • P0 x ∂gaussianReal 0 1 := ⟨_, rfl⟩
  rw [← hc] at L2
  have cS : ‖c‖ ≤ S := by
    rw [hc]
    refine (norm_integral_le_of_norm_le_const (.of_forall fun x => (Fb x).1)).trans (le_of_eq ?_)
    rw [probReal_univ, mul_one]
  obtain ⟨m, hm⟩ : ∃ m : ℝ → EuclideanSpace ℝ ι, m = fun u => cutG R u • P0 u - c := ⟨_, rfl⟩
  have dm : deriv m = F1 := funext fun x => by
    rw [hm]
    exact ((dF0 x).sub_const c).deriv
  have dm1 : deriv F1 = F2 := funext fun x => (dF1 x).deriv
  refine ⟨m, ⟨?_, fun x => ?_, ?_, fun k hk x => ?_⟩, ?_⟩
  · intro x _
    have a : AnalyticAt ℝ P0 x := by
      rw [hP0]
      refine Finset.analyticAt_fun_sum _ fun j _ => ?_
      exact (AnalyticOnNhd.eval_polynomial (Q j) x (mem_univ x)).smul analyticAt_const
    rw [hm]
    exact ((analyticAt_cutG R x).smul a).sub analyticAt_const
  · have p : P0 (-x) = P0 x := by
      rw [← PH]
      exact hermSum_neg' N mc x
    rw [hm]
    change cutG R (-x) • P0 (-x) - c = cutG R x • P0 x - c
    rw [cutG_neg, p]
  · rw [hm, integral_sub iF0 (integrable_const _), integral_const, probReal_univ, one_smul, hc, sub_self]
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [iteratedDeriv_zero, hm]
      refine (norm_sub_le _ _).trans ((add_le_add (Fb x).1 cS).trans ?_)
      linarith
    · rw [iteratedDeriv_one, dm]
      exact (Fb x).2.1.trans (le_trans (by linarith) size)
    · rw [iteratedDeriv_succ, iteratedDeriv_one, dm, dm1]
      exact (Fb x).2.2.trans (le_trans (by linarith) size)
  · have eq : (fun u => ‖m u - hermSum N mc u‖ ^ 2) = fun u => ‖(cutG R u • P0 u - c) - P0 u‖ ^ 2 := by
      rw [hm, PH]
    have Z : η ≤ N * C0 * |K| := by
      rw [hη]
      have e1 : e ≤ 1 := he ▸ Real.exp_le_one_iff.2 (by linarith)
      have z : 0 ≤ (N : ℝ) * C0 * |K| := by positivity
      have p := mul_le_mul hα.2 e1 e0.le zero_le_one
      rw [mul_one] at p
      rw [mul_assoc]
      exact mul_le_of_le_one_right z p
    have fin := cut_final η0 D0 R2 Z ((le_max_right _ _).trans hT)
    rw [eq]
    refine (Real.sqrt_le_sqrt (L2.trans fin)).trans (le_of_eq ?_)
    exact Real.sqrt_sq (Real.exp_pos _).le

end SGF.StartText

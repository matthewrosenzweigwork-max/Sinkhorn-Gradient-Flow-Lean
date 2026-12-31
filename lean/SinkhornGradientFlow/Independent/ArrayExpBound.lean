module

public import SinkhornGradientFlow.Independent.DerivBounds
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Smoothness of parametric integrals with exponentially bounded integrands

Used in step 7 of Lemma `ng:lem:code-array` (line 15969): the self-scaled kernel `e^{t z·y}/G_t(y)` has all
`(t,z)`-derivatives bounded by `C e^{c‖y‖}`. -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff Nat

noncomputable section

namespace SGF.CodeArr

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- smooth on `U × E` with every parameter derivative bounded by `C e^{c‖y‖}` -/
def Exb (U : Set P) (f : P → E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ univ) ∧ ∀ n : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
    ∀ y, ∀ p ∈ U, ‖iteratedFDerivWithin ℝ n (fun p => f p y) U p‖ ≤ C * Real.exp (c * ‖y‖)

variable {U : Set P} {f g : P → E → ℝ}

lemma Exb.slice (h : Exb U f) (y : E) : ContDiffOn ℝ ∞ (fun p => f p y) U :=
  h.1.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hp => ⟨hp, mem_univ _⟩

lemma le_nat (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

/-- a finite family of exponential bounds has a common one -/
lemma common_bound (C c : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    ∃ K k : ℝ, 1 ≤ K ∧ 0 ≤ k ∧ ∀ i ≤ n, ∀ r : ℝ, 0 ≤ r → C i * Real.exp (c i * r) ≤ K * Real.exp (k * r) := by
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), C i, ∑ i ∈ Finset.range (n + 1), c i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC i), Finset.sum_nonneg fun i _ => hc i,
    fun i hi r hr => ?_⟩
  have m : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  refine mul_le_mul ?_ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hr)) (Real.exp_pos _).le
    (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hC i))
  · exact (Finset.single_le_sum (fun i _ => hC i) m).trans (le_add_of_nonneg_left zero_le_one)
  · exact Finset.single_le_sum (fun i _ => hc i) m

lemma Exb.add (hU : UniqueDiffOn ℝ U) (hf : Exb U f) (hg : Exb U g) : Exb U fun p y => f p y + g p y := by
  refine ⟨hf.1.add hg.1, fun n => ?_⟩
  obtain ⟨C, c, C0, c0, h⟩ := hf.2 n
  obtain ⟨D, d, D0, d0, h'⟩ := hg.2 n
  refine ⟨C + D, c + d, by positivity, by positivity, fun y p hp => ?_⟩
  rw [fun_iteratedFDerivWithin_add_apply (((hf.slice y) p hp).of_le (le_nat n))
    (((hg.slice y) p hp).of_le (le_nat n)) hU hp, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h y p hp).trans ?_) ((h' y p hp).trans ?_))
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C0
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d0) (norm_nonneg _)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) D0
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left c0) (norm_nonneg _)

lemma Exb.zero : Exb U fun (_ : P) (_ : E) => (0 : ℝ) := by
  refine ⟨contDiffOn_const, fun n => ⟨0, 0, le_rfl, le_rfl, fun y p _ => ?_⟩⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [iteratedFDerivWithin_const_of_ne hn]; simp

lemma Exb.sum {ι : Type} (hU : UniqueDiffOn ℝ U) (s : Finset ι) {f : ι → P → E → ℝ}
    (h : ∀ i ∈ s, Exb U (f i)) : Exb U fun p y => ∑ i ∈ s, f i p y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Exb.zero (U := U) (E := E))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hU (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Exb.mul (hU : UniqueDiffOn ℝ U) (hf : Exb U f) (hg : Exb U g) : Exb U fun p y => f p y * g p y := by
  refine ⟨hf.1.mul hg.1, fun n => ?_⟩
  choose C c C0 c0 h using hf.2
  choose D d D0 d0 h' using hg.2
  obtain ⟨K, k, K1, k0, H⟩ := common_bound C c C0 c0 n
  obtain ⟨L, l, L1, l0, H'⟩ := common_bound D d D0 d0 n
  have K0 : (0 : ℝ) ≤ K := zero_le_one.trans K1
  have L0 : (0 : ℝ) ≤ L := zero_le_one.trans L1
  refine ⟨(∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (K * L), k + l, by positivity, by positivity,
    fun y p hp => ?_⟩
  refine (norm_iteratedFDerivWithin_mul_le (hf.slice y) (hg.slice y) hU hp (le_nat n)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have e : Real.exp ((k + l) * ‖y‖) = Real.exp (k * ‖y‖) * Real.exp (l * ‖y‖) := by
    rw [← Real.exp_add, add_mul]
  have key := mul_le_mul ((h i y p hp).trans (H i hi' _ (norm_nonneg _)))
    ((h' (n - i) y p hp).trans (H' (n - i) (Nat.sub_le _ _) _ (norm_nonneg _))) (norm_nonneg _)
    (by positivity)
  have key' := mul_le_mul_of_nonneg_left key (Nat.cast_nonneg (α := ℝ) (n.choose i))
  rw [e]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) (key'.trans (le_of_eq (by ring)))

/-- functions of the parameter alone, smooth near the compact closure -/
lemma Exb.of_param [FiniteDimensional ℝ P] {V : Set P} {g : P → ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hg : ContDiffOn ℝ ∞ g V) (hc : IsCompact (closure U)) (hUV : closure U ⊆ V) :
    Exb U fun p (_ : E) => g p := by
  refine ⟨(hg.mono (subset_closure.trans hUV)).comp contDiffOn_fst fun z hz => hz.1, fun n => ?_⟩
  have cont : ContinuousOn (iteratedFDerivWithin ℝ n g V) (closure U) :=
    (hg.continuousOn_iteratedFDerivWithin (le_nat n) hV.uniqueDiffOn).mono hUV
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn cont
  refine ⟨max M 0, 0, le_max_right _ _, le_rfl, fun y p hp => ?_⟩
  have pV : p ∈ V := hUV (subset_closure hp)
  have e : iteratedFDerivWithin ℝ n g U p = iteratedFDerivWithin ℝ n g V p := by
    rw [iteratedFDerivWithin_of_isOpen n hU hp, iteratedFDerivWithin_of_isOpen n hV pV]
  rw [e, zero_mul, Real.exp_zero, mul_one]
  exact (hM p (subset_closure hp)).trans (le_max_left _ _)

/-- the exponential of a function with polynomially bounded derivatives -/
lemma Exb.exp (hU : IsOpen U) {q : P → E → ℝ} (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (U ×ˢ univ))
    (A : ℝ) (hA : 0 ≤ A) (h0 : ∀ y, ∀ p ∈ U, q p y ≤ A * ‖y‖)
    (hD : ∀ y, ∀ p ∈ U, ∀ i, 1 ≤ i → ‖iteratedFDerivWithin ℝ i (fun p => q p y) U p‖ ≤ (A * (1 + ‖y‖)) ^ i) :
    Exb U fun p y => Real.exp (q p y) := by
  refine ⟨Real.contDiff_exp.comp_contDiffOn hq, fun n => ?_⟩
  refine ⟨n ! * A ^ n * Real.exp n, A + n, by positivity, by positivity, fun y p hp => ?_⟩
  have sl : ContDiffOn ℝ ∞ (fun p => q p y) U :=
    hq.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hp => ⟨hp, mem_univ _⟩
  have hC : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i Real.exp univ (q p y)‖ ≤ Real.exp (A * ‖y‖) := by
    intro i _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (h0 y p hp)
  have key := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := fun p => q p y) (n := n) (N := ∞)
    Real.contDiff_exp.contDiffOn sl (le_nat n) uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hp hC
    (fun i hi _ => hD y p hp i hi)
  refine key.trans ?_
  have p1 : (1 + ‖y‖) ^ n ≤ Real.exp n * Real.exp (n * ‖y‖) := by
    rw [← Real.exp_add, show (n : ℝ) + n * ‖y‖ = n * (1 + ‖y‖) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 + ‖y‖)]) n
  rw [mul_pow, show (A + (n : ℝ)) * ‖y‖ = A * ‖y‖ + n * ‖y‖ by ring, Real.exp_add]
  calc (n ! : ℝ) * Real.exp (A * ‖y‖) * (A ^ n * (1 + ‖y‖) ^ n)
      ≤ (n ! : ℝ) * Real.exp (A * ‖y‖) * (A ^ n * (Real.exp n * Real.exp (n * ‖y‖))) := by
        gcongr
    _ = _ := by ring

/-- the reciprocal of a function bounded below by `m e^{-c‖y‖}` -/
lemma Exb.inv (hU : IsOpen U) (hf : Exb U f) (m c0 : ℝ) (m0 : 0 < m) (m1 : m ≤ 1) (hc0 : 0 ≤ c0)
    (low : ∀ y, ∀ p ∈ U, m * Real.exp (-(c0 * ‖y‖)) ≤ f p y) : Exb U fun p y => (f p y)⁻¹ := by
  have pos : ∀ y, ∀ p ∈ U, 0 < f p y := fun y p hp =>
    lt_of_lt_of_le (mul_pos m0 (Real.exp_pos _)) (low y p hp)
  refine ⟨hf.1.inv fun z hz => (pos z.2 z.1 hz.1).ne', fun n => ?_⟩
  choose C c C0 cc h using hf.2
  obtain ⟨K, k, K1, k0, H⟩ := common_bound C c C0 cc n
  have K0 : (0 : ℝ) ≤ K := zero_le_one.trans K1
  refine ⟨n ! * (n ! * (m⁻¹) ^ (n + 1)) * K ^ n, c0 * (n + 1) + k * n, by positivity, by positivity,
    fun y p hp => ?_⟩
  set L := m⁻¹ * Real.exp (c0 * ‖y‖) with hL
  have L1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le ((one_le_inv₀ m0).2 m1)
    (Real.one_le_exp (by positivity))
  have inv_le : (f p y)⁻¹ ≤ L := by
    have := inv_anti₀ (mul_pos m0 (Real.exp_pos _)) (low y p hp)
    rwa [mul_inv, ← Real.exp_neg, neg_neg] at this
  have hC : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i (fun u : ℝ => u⁻¹) (Ioi 0) (f p y)‖ ≤ n ! * L ^ (n + 1) := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (pos y p hp), norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate, iter_deriv_inv]
    have e : ‖(-1 : ℝ) ^ i * i ! * f p y ^ (-1 - i : ℤ)‖ = i ! * ((f p y)⁻¹) ^ (i + 1) := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
        show (-1 - i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow,
        Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 (pos y p hp).le) _)]
    rw [e]
    refine mul_le_mul (Nat.cast_le.2 (Nat.factorial_le hi)) ?_
      (pow_nonneg (inv_nonneg.2 (pos y p hp).le) _) (Nat.cast_nonneg _)
    exact (pow_le_pow_left₀ (inv_nonneg.2 (pos y p hp).le) inv_le _).trans
      (pow_le_pow_right₀ L1 (Nat.succ_le_succ hi))
  have hD : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i (fun p => f p y) U p‖ ≤ (K * Real.exp (k * ‖y‖)) ^ i := by
    intro i i1 hi
    refine ((h i y p hp).trans (H i hi _ (norm_nonneg _))).trans ?_
    exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le K1 (Real.one_le_exp (by positivity))) (by omega)
  have key := norm_iteratedFDerivWithin_comp_le (g := fun u : ℝ => u⁻¹) (f := fun p => f p y) (n := n) (N := ∞)
    (contDiffOn_inv ℝ |>.mono fun u (hu : u ∈ Ioi (0 : ℝ)) => ne_of_gt hu) (hf.slice y) (le_nat n)
    isOpen_Ioi.uniqueDiffOn hU.uniqueDiffOn (fun p hp => pos y p hp) hp hC hD
  refine key.trans (le_of_eq ?_)
  have e : Real.exp ((c0 * (n + 1) + k * n) * ‖y‖)
      = Real.exp (c0 * ‖y‖) ^ (n + 1) * Real.exp (k * ‖y‖) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [e, hL, mul_pow, mul_pow]; ring

section integral

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}

/-- the parameter derivative of a jointly smooth function is continuous in the other variable -/
lemma Exb.continuous_deriv (hU : IsOpen U) (hf : Exb U f) (n : ℕ) {p : P} (hp : p ∈ U) :
    Continuous fun y => iteratedFDerivWithin ℝ n (fun p => f p y) U p := by
  set F := Function.uncurry f with hF
  have o : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  set L := ContinuousLinearMap.inl ℝ P E with hL
  have pre : L ⁻¹' (U ×ˢ univ) = U := by ext q; simp [hL]
  have e : ∀ y, iteratedFDerivWithin ℝ n (fun p => f p y) U p
      = (iteratedFDerivWithin ℝ n F (U ×ˢ univ) (p, y)).compContinuousLinearMap fun _ => L := by
    intro y
    set Fy : P × E → ℝ := fun z => F (z + (0, y)) with hFy
    have sm : ContDiffOn ℝ ∞ Fy (U ×ˢ univ) :=
      hf.1.comp (contDiffOn_id.add contDiffOn_const) fun z hz => ⟨by simpa using hz.1, mem_univ _⟩
    have h1 : iteratedFDerivWithin ℝ n (Fy ∘ L) (L ⁻¹' (U ×ˢ univ)) p
        = (iteratedFDerivWithin ℝ n Fy (U ×ˢ univ) (L p)).compContinuousLinearMap fun _ => L :=
      L.iteratedFDerivWithin_comp_right sm o.uniqueDiffOn (by rw [pre]; exact hU.uniqueDiffOn)
        (by simp [hL, hp]) (le_nat n)
    rw [pre] at h1
    have c : (Fy ∘ L) = fun p => f p y := by
      funext q; simp [hFy, hF, hL]
    rw [c] at h1
    rw [h1]
    congr 1
    have h2 : iteratedFDeriv ℝ n Fy (L p) = iteratedFDeriv ℝ n F (L p + (0, y)) :=
      iteratedFDeriv_comp_add_right n (0, y) (L p)
    have m1 : L p ∈ U ×ˢ (univ : Set E) := by simp [hL, hp]
    have m2 : ((p, y) : P × E) ∈ U ×ˢ (univ : Set E) := ⟨hp, mem_univ _⟩
    rw [iteratedFDerivWithin_of_isOpen n o m1, h2, iteratedFDerivWithin_of_isOpen n o m2]
    congr 1
    simp [hL]
  simp_rw [e]
  have c : ContinuousOn (iteratedFDerivWithin ℝ n F (U ×ˢ univ)) (U ×ˢ univ) :=
    hf.1.continuousOn_iteratedFDerivWithin (le_nat n) o.uniqueDiffOn
  have c' : Continuous fun y => iteratedFDerivWithin ℝ n F (U ×ˢ univ) (p, y) :=
    c.comp_continuous (by fun_prop) fun y => ⟨hp, mem_univ _⟩
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) fun _ : Fin n => L).continuous.comp c'

/-- **smooth parametric integrals** -/
theorem Exb.contDiffOn_integral (hU : IsOpen U) (hf : Exb U f) (hμ : ∀ c : ℝ, Integrable (fun y => Real.exp (c * ‖y‖)) μ)
    {h : E → ℝ} (hm : Measurable h) {H d : ℝ} (hH : ∀ y, |h y| ≤ H * Real.exp (d * ‖y‖)) :
    ContDiffOn ℝ ∞ (fun p => ∫ y, f p y * h y ∂μ) U := by
  choose C c C0 c0 hb using hf.2
  have H0 : 0 ≤ H := by
    have := (abs_nonneg _).trans (hH 0)
    simpa using this
  have eq : ∀ (i : ℕ) (y : E), ∀ p ∈ U, iteratedFDeriv ℝ i (fun p => f p y * h y) p
      = h y • iteratedFDerivWithin ℝ i (fun p => f p y) U p := by
    intro i y p hp
    have sm : ContDiffAt ℝ i (fun p => f p y) p :=
      ((hf.slice y).contDiffAt (hU.mem_nhds hp)).of_le (le_nat i)
    have : (fun p => f p y * h y) = h y • fun p => f p y := by
      funext q; simp [mul_comm]
    rw [this, iteratedFDeriv_const_smul_apply sm, iteratedFDerivWithin_of_isOpen i hU hp]
  refine (SGF.Bnd.integral_contDiffOn (μ := μ) (s := U) (f := fun p y => f p y * h y)
    (b := fun i y => H * C i * Real.exp ((d + c i) * ‖y‖)) hU (fun i => (hμ (d + c i)).const_mul _)
    (fun y => (hf.slice y).mul contDiffOn_const) (fun i p hp => ?_) (fun i y p hp => ?_)).1
  · have : (fun y => iteratedFDeriv ℝ i (fun p => f p y * h y) p)
        = fun y => h y • iteratedFDerivWithin ℝ i (fun p => f p y) U p := funext fun y => eq i y p hp
    rw [this]
    exact hm.aestronglyMeasurable.smul (hf.continuous_deriv hU i hp).aestronglyMeasurable
  · rw [eq i y p hp, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (hH y) (hb i y p hp) (norm_nonneg _)
      (mul_nonneg H0 (Real.exp_pos _).le)).trans (le_of_eq ?_)
    rw [add_mul, Real.exp_add]; ring

end integral

end SGF.CodeArr

module
public import SinkhornGradientFlow.Independent.NineNodes

/-!
# Products of one-variable trigonometric functions in distinct coordinates

Used in Lemma 5.10 (`lem:interpolation`, manuscript line 7258): such products are trigonometric
polynomials with squared frequencies at most the number of coordinates, and their partial derivatives
are again such products.
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Interp
open SGF.Trig SGF.Nine

/-- `α + β cos θ + γ sin θ` -/
abbrev Trig1 := ℝ × ℝ × ℝ

def ev (g : Trig1) (θ : ℝ) : ℝ := g.1 + g.2.1 * cos θ + g.2.2 * sin θ

def der (g : Trig1) : Trig1 := (0, g.2.2, -g.2.1)

lemma hasDerivAt_ev (g : Trig1) (θ : ℝ) : HasDerivAt (ev g) (ev (der g) θ) θ := by
  have h := ((hasDerivAt_const θ g.1).add ((hasDerivAt_cos θ).const_mul g.2.1)).add
    ((hasDerivAt_sin θ).const_mul g.2.2)
  refine h.congr_deriv ?_
  simp [ev, der]; ring

variable {d : ℕ}

def prodT (C : Finset (Fin d)) (g : Fin d → Trig1) (x : E d) : ℝ := ∏ c ∈ C, ev (g c) (x c)

/-- differentiate the factor of the coordinate `i` -/
def dT (i : Fin d) (g : Fin d → Trig1) : Fin d → Trig1 := Function.update g i (der (g i))

lemma hasFDerivAt_prodT (C : Finset (Fin d)) (g : Fin d → Trig1) (x : E d) :
    HasFDerivAt (prodT C g)
      (∑ c ∈ C, (∏ c' ∈ C.erase c, ev (g c') (x c'))
        • (ev (der (g c)) (x c) • (EuclideanSpace.proj (𝕜 := ℝ) c))) x := by
  unfold prodT
  refine HasFDerivAt.finsetProd fun c _ => ?_
  exact (hasDerivAt_ev (g c) (x c)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt

lemma differentiable_prodT (C : Finset (Fin d)) (g : Fin d → Trig1) :
    Differentiable ℝ (prodT C g) := fun x => (hasFDerivAt_prodT C g x).differentiableAt

lemma fderiv_prodT (C : Finset (Fin d)) (g : Fin d → Trig1) (x : E d) (i : Fin d) :
    fderiv ℝ (prodT C g) x (EuclideanSpace.single i 1) = if i ∈ C then prodT C (dT i g) x else 0 := by
  have h := hasFDerivAt_prodT C g x
  rw [h.fderiv]
  simp only [sum_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq']
  by_cases hi : i ∈ C
  · rw [ite_eq_left hi, ite_eq_left hi]
    have e : prodT C (dT i g) x
        = ev (der (g i)) (x i) * ∏ c ∈ C.erase i, ev (g c) (x c) := by
      unfold prodT dT
      rw [← Finset.mul_prod_erase C (fun c => ev (Function.update g i (der (g i)) c) (x c)) hi,
        Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun c hc => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [e, mul_comm]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-! ### membership in the trigonometric space -/

/-- the integer frequencies with squared length at most `n` -/
def freqs (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun m => ∑ i, m i ^ 2 ≤ (n : ℤ)

lemma mem_freqs {n : ℕ} {m : Fin d → ℤ} (h : ∑ i, m i ^ 2 ≤ (n : ℤ)) : m ∈ freqs d n := by
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, h⟩
  have h1 : m i ^ 2 ≤ n :=
    (Finset.single_le_sum (f := fun i => m i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  have h2 : |m i| ≤ m i ^ 2 := by
    rw [← sq_abs]
    exact Int.le_self_sq _
  exact abs_le.1 (h2.trans h1)

def lf (n : ℕ) (k : freqs d n) : E d := ivec k.1

lemma exists_coeff (n : ℕ) (C : Finset (Fin d)) (g : Fin d → Trig1) (hC : C.card ≤ n) :
    ∃ p : freqs d n → ℝ × ℝ, tpoly (lf n) p = prodT C g := by
  classical
  set z : Fin d → Fin 3 → ℂ := fun c => ![((g c).1 : ℂ),
    (g c).2.1 / 2 - (g c).2.2 / 2 * Complex.I, (g c).2.1 / 2 + (g c).2.2 / 2 * Complex.I] with hz
  set μ : Fin 3 → ℤ := ![0, 1, -1] with hμ
  have hfac : ∀ (c : Fin d) (θ : ℝ),
      (ev (g c) θ : ℂ) = ∑ a : Fin 3, z c a * Complex.exp (((μ a : ℝ) * θ : ℝ) * Complex.I) := by
    intro c θ
    simp only [Fin.sum_univ_three, hz, hμ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, Int.cast_one,
      one_mul, Int.cast_neg, neg_mul, mul_one, ev]
    rw [Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    linear_combination ((g c).2.2 : ℂ) * Complex.sin θ * Complex.I_sq
  -- frequencies of the expansion
  set nm : (C → Fin 3) → Fin d → ℤ := fun m c => if h : c ∈ C then μ (m ⟨c, h⟩) else 0 with hnm
  set Z : (C → Fin 3) → ℂ := fun m => ∏ c : C, z c (m c) with hZ
  have hmem : ∀ m, nm m ∈ freqs d n := by
    intro m
    refine mem_freqs ?_
    have h1 : ∀ c, nm m c ^ 2 ≤ if c ∈ C then 1 else 0 := by
      intro c
      simp only [hnm]
      split_ifs with h
      · have : ∀ a : Fin 3, μ a ^ 2 ≤ 1 := by rw [hμ]; decide
        exact this _
      · simp
    refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hC
  set κm : (C → Fin 3) → freqs d n := fun m => ⟨nm m, hmem m⟩ with hκ
  have hexp : ∀ x : E d, (prodT C g x : ℂ)
      = ∑ m : C → Fin 3, Z m * Complex.exp ((⟪ivec (nm m), x⟫ : ℝ) * Complex.I) := by
    intro x
    have h1 : (prodT C g x : ℂ) = ∏ c : C, ∑ a : Fin 3,
        z c a * Complex.exp (((μ a : ℝ) * x c : ℝ) * Complex.I) := by
      rw [prodT, Complex.ofReal_prod, ← Finset.prod_coe_sort C]
      exact Finset.prod_congr rfl fun c _ => hfac _ _
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 4
    rw [inner_ivec]
    have e : ∑ c : Fin d, (nm m c : ℝ) * x c = ∑ c ∈ C, (nm m c : ℝ) * x c :=
      (Finset.sum_subset (Finset.subset_univ C) fun c _ hc => by simp [hnm, hc]).symm
    rw [e, ← Finset.sum_coe_sort C]
    exact Finset.sum_congr rfl fun c _ => by simp [hnm]
  refine ⟨fun k => (∑ m ∈ Finset.univ.filter (fun m => κm m = k), (Z m).re,
    -∑ m ∈ Finset.univ.filter (fun m => κm m = k), (Z m).im), funext fun x => ?_⟩
  have h : prodT C g x = ∑ m : C → Fin 3,
      ((Z m).re * cos ⟪lf n (κm m), x⟫ + -(Z m).im * sin ⟪lf n (κm m), x⟫) := by
    have := congrArg Complex.re (hexp x)
    rw [Complex.ofReal_re, Complex.re_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [lf, hκ]
    ring
  rw [h, tpoly, ← Finset.sum_fiberwise (Finset.univ : Finset (C → Fin 3)) κm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only
  rw [neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(Finset.mem_filter.1 hm).2]
  ring

end SGF.Interp

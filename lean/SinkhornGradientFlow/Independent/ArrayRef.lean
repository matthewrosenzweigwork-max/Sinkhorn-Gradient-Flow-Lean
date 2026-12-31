module

public import SinkhornGradientFlow.Independent.ArrayCode
public import SinkhornGradientFlow.Independent.ArrayGeneric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Lemma `ng:lem:code-array` (line 15969): the transverse reference configuration

A perturbation of the code with exact covariance, moments close to Gaussian and no polynomial
relation of degree `24`. -/

@[expose] public section

open Finset Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped Nat

noncomputable section

namespace SGF.CodeArr

section mono

variable {K T σ : Type*} [Fintype K] [Fintype T] [Fintype σ] [DecidableEq K]

/-- the values of the monomials `β k` at the points `z t` -/
def Phi (β : K → σ → ℕ) (z : T → σ → ℝ) : Matrix K T ℝ := Matrix.of fun k t => ∏ b, z t b ^ β k b

lemma continuous_Phi (β : K → σ → ℕ) : Continuous fun z : T → σ → ℝ => Phi β z := by
  refine continuous_pi fun k => continuous_pi fun t => ?_
  change Continuous fun z : T → σ → ℝ => ∏ b, z t b ^ β k b
  exact continuous_finsetProd _ fun b _ => ((continuous_apply b).comp (continuous_apply t)).pow _

/-- the Gram determinant as a polynomial in the points -/
def detPoly (β : K → σ → ℕ) : MvPolynomial (T × σ) ℝ :=
  let M : Matrix K T (MvPolynomial (T × σ) ℝ) := Matrix.of fun k t => ∏ b, MvPolynomial.X (t, b) ^ β k b
  (M * Mᵀ).det

lemma eval_detPoly (β : K → σ → ℕ) (x : T × σ → ℝ) :
    MvPolynomial.eval x (detPoly β) = (Phi β (fun t b => x (t, b)) * (Phi β (fun t b => x (t, b)))ᵀ).det := by
  rw [detPoly, RingHom.map_det]
  refine congrArg Matrix.det ?_
  ext k l
  simp [Phi, Matrix.mul_apply, map_sum, map_prod, map_pow]

end mono

lemma det_of_transpose_injective {K T : Type*} [Fintype K] [Fintype T] [DecidableEq K] (M : Matrix K T ℝ)
    (h : ∀ c, Mᵀ *ᵥ c = 0 → c = 0) : (M * Mᵀ).det ≠ 0 := by
  intro d
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
  refine x0 (h x ?_)
  have h0 : x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at h0
  exact dotProduct_self_eq_zero.1 h0

/-- weights with Gaussian moments of degree `4` make the monomials of degree `2` independent -/
lemma det_of_gaussian_moments {K T : Type*} [Fintype K] [Fintype T] [DecidableEq K] {d : ℕ}
    (β : K → Fin d → ℕ) (inj : Function.Injective β) (deg : ∀ k, ∑ b, β k b ≤ 2)
    (ev : ∀ k, Even (∑ b, β k b)) (z : T → Fin d → ℝ) (p : T → ℝ)
    (mom : ∀ γ : Fin d → ℕ, ∑ b, γ b ≤ 4 → Even (∑ b, γ b) →
      ∑ t, p t * ∏ b, z t b ^ γ b = ∏ b, gmom (γ b)) :
    (Phi β z * (Phi β z)ᵀ).det ≠ 0 := by
  refine det_of_transpose_injective _ fun c hc => ?_
  have : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  set γ := Measure.pi fun _ : Fin d => gaussianReal 0 1 with hγ
  set f : (Fin d → ℝ) → ℝ := fun x => ∑ k, c k * ∏ b, x b ^ β k b with hf
  have fc : Continuous f := continuous_finsetSum _ fun k _ => continuous_const.mul
    (continuous_finsetProd _ fun b _ => (continuous_apply b).pow _)
  have term : ∀ k l, (fun x : Fin d → ℝ => c k * (∏ b, x b ^ β k b) * (c l * ∏ b, x b ^ β l b))
      = fun x => c k * c l * ∏ b, x b ^ (β k b + β l b) := by
    intro k l
    funext x
    simp only [pow_add, prod_mul_distrib]
    ring
  have int : ∀ k l, Integrable (fun x : Fin d → ℝ => c k * (∏ b, x b ^ β k b) * (c l * ∏ b, x b ^ β l b)) γ := by
    intro k l
    rw [term]
    exact (Integrable.fintype_prod (f := fun b x => x ^ (β k b + β l b))
      fun b => integrable_pow_gauss _).const_mul _
  have sq : (fun x => f x ^ 2) = fun x => ∑ k, ∑ l, c k * (∏ b, x b ^ β k b) * (c l * ∏ b, x b ^ β l b) := by
    funext x
    rw [pow_two, hf, sum_mul_sum]
  have i2 : Integrable (fun x => f x ^ 2) γ := by
    rw [sq]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => int k l
  have zero : ∫ x, f x ^ 2 ∂γ = 0 := by
    have val : ∀ k l, ∫ x, c k * (∏ b, x b ^ β k b) * (c l * ∏ b, x b ^ β l b) ∂γ
        = ∑ t, p t * ((c k * ∏ b, z t b ^ β k b) * (c l * ∏ b, z t b ^ β l b)) := by
      intro k l
      rw [term, integral_const_mul, hγ, integral_fintype_prod_eq_prod (f := fun b x => x ^ (β k b + β l b))]
      have : ∏ b, ∫ x, x ^ (β k b + β l b) ∂gaussianReal 0 1 = ∏ b, gmom (β k b + β l b) := rfl
      rw [this, ← mom (fun b => β k b + β l b) (by rw [sum_add_distrib]; have := deg k; have := deg l; omega)
        (by rw [sum_add_distrib]; exact (ev k).add (ev l)), mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp only [pow_add, prod_mul_distrib]
      ring
    have zt : ∀ t, ∑ k, c k * ∏ b, z t b ^ β k b = 0 := fun t => by
      refine Eq.trans ?_ (congrFun hc t)
      exact sum_congr rfl fun k _ => mul_comm _ _
    rw [sq, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => int k l]
    rw [sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => int k l]
    simp only [val]
    rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
    refine sum_eq_zero fun t _ => ?_
    simp_rw [← mul_sum, zt, mul_zero, sum_const_zero, mul_zero]
  have f0 : f = 0 := by
    have ae : f =ᵐ[γ] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) i2).1 zero] with x hx
      exact pow_eq_zero_iff two_ne_zero |>.1 hx
    exact (fc.ae_eq_iff_eq γ continuous_zero).1 ae
  set P : MvPolynomial (Fin d) ℝ := ∑ k, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (β k)) (c k) with hP
  have P0 : P = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_zero, ← show f x = 0 from congrFun f0 x, hP, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  funext k
  have := congrArg (fun q : MvPolynomial (Fin d) ℝ => q.coeff (Finsupp.equivFunOnFinite.symm (β k))) P0
  rw [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at this
  simpa [MvPolynomial.coeff_monomial, Finsupp.equivFunOnFinite.symm.injective.eq_iff, inj.eq_iff] using this

/-! ## the index sets -/

/-- monomials of degree at most `24` -/
abbrev Idx24 (d : ℕ) := {β : Fin d → Fin 25 // ∑ b, (β b : ℕ) ≤ 24}

/-- even monomials of degree at most `2` -/
abbrev Idx2 (d : ℕ) := {β : Fin d → Fin 3 // ∑ b, (β b : ℕ) ≤ 2 ∧ Even (∑ b, (β b : ℕ))}

def ex24 {d : ℕ} (k : Idx24 d) : Fin d → ℕ := fun b => k.1 b

def ex2 {d : ℕ} (k : Idx2 d) : Fin d → ℕ := fun b => k.1 b

lemma ex24_inj {d : ℕ} : Function.Injective (ex24 (d := d)) := fun _ _ h =>
  Subtype.ext (funext fun b => Fin.ext (congrFun h b))

lemma ex2_inj {d : ℕ} : Function.Injective (ex2 (d := d)) := fun _ _ h =>
  Subtype.ext (funext fun b => Fin.ext (congrFun h b))

lemma card_Idx24 (d : ℕ) : Fintype.card (Idx24 d) ≤ (d + 1) ^ 24 := by
  classical
  have c : ∀ (k : Idx24 d), Multiset.card (∑ b, Multiset.replicate (k.1 b : ℕ) (some b)
      + Multiset.replicate (24 - ∑ b, (k.1 b : ℕ)) (none : Option (Fin d))) = 24 := by
    intro k
    rw [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
    simp only [Multiset.card_replicate]
    have := k.2
    omega
  have ex : ∀ k : Idx24 d, ∃ f : Fin 24 → Option (Fin d), Multiset.map f univ.val
      = ∑ b, Multiset.replicate (k.1 b : ℕ) (some b) + Multiset.replicate (24 - ∑ b, (k.1 b : ℕ)) none := by
    intro k
    obtain ⟨l, hl⟩ := Quot.exists_rep (∑ b, Multiset.replicate (k.1 b : ℕ) (some b)
      + Multiset.replicate (24 - ∑ b, (k.1 b : ℕ)) (none : Option (Fin d)))
    have len : l.length = 24 := by
      have := c k
      rwa [← hl] at this
    refine ⟨fun i => l[i.val]'(by omega), ?_⟩
    rw [Fin.univ_val_map, ← hl]
    refine congrArg Multiset.ofList (List.ext_getElem (by simp [len]) fun i h1 h2 => ?_)
    rw [List.getElem_ofFn]
  choose F hF using ex
  have inj : Function.Injective F := by
    intro k l h
    refine Subtype.ext (funext fun b => Fin.ext ?_)
    have cnt : ∀ m : Idx24 d, Multiset.count (some b) (Multiset.map (F m) univ.val) = m.1 b := by
      intro m
      rw [hF, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate, if_neg (by simp), add_zero,
        sum_eq_single b (fun b' _ h => by rw [Multiset.count_replicate, if_neg (by simp [h])])
          (fun h => absurd (mem_univ _) h), Multiset.count_replicate_self]
    rw [← cnt k, ← cnt l, h]
  refine (Fintype.card_le_of_injective F inj).trans ?_
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]

/-! ## the reference configuration -/

/-- the points `±w t` -/
def pm {T σ : Type*} (w : T → σ → ℝ) : T × Bool → σ → ℝ := fun q b => if q.2 then w q.1 b else -w q.1 b

/-- the moments of the symmetrised representatives -/
def smom {T : Type*} [Fintype T] {d : ℕ} (p : T → ℝ) (w : T → Fin d → ℝ) (β : Fin d → ℕ) : ℝ :=
  ∑ t, p t * ((∏ b, w t b ^ β b + ∏ b, (-w t b) ^ β b) / 2)

lemma sum_pm {T : Type*} [Fintype T] {d : ℕ} (p : T → ℝ) (w : T → Fin d → ℝ) (β : Fin d → ℕ) :
    ∑ q : T × Bool, p q.1 / 2 * ∏ b, pm w q b ^ β b = smom p w β := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  simp only [Fintype.sum_bool, pm, if_true, Bool.false_eq_true, if_false]
  ring

lemma neg_prod_pow {d : ℕ} (x : Fin d → ℝ) (β : Fin d → ℕ) :
    ∏ b, (-x b) ^ β b = (-1) ^ (∑ b, β b) * ∏ b, x b ^ β b := by
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun b _ => neg_pow _ _

lemma smom_odd {T : Type*} [Fintype T] {d : ℕ} (p : T → ℝ) (w : T → Fin d → ℝ) {β : Fin d → ℕ}
    (h : Odd (∑ b, β b)) : smom p w β = 0 := by
  refine sum_eq_zero fun t _ => ?_
  rw [neg_prod_pow, h.neg_one_pow]
  ring

lemma smom_even {T : Type*} [Fintype T] {d : ℕ} (p : T → ℝ) (w : T → Fin d → ℝ) {β : Fin d → ℕ}
    (h : Even (∑ b, β b)) : smom p w β = ∑ t, p t * ∏ b, w t b ^ β b := by
  refine sum_congr rfl fun t _ => ?_
  rw [neg_prod_pow, h.neg_one_pow]
  ring

lemma gmom_prod_odd {d : ℕ} {β : Fin d → ℕ} (h : Odd (∑ b, β b)) : ∏ b, gmom (β b) = 0 := by
  have : ∃ b, Odd (β b) := by
    by_contra hh
    push Not at hh
    refine (Nat.not_even_iff_odd.2 h) (even_sum _ fun b _ => ?_)
    exact Nat.not_odd_iff_even.1 (Nat.not_odd_iff_even.2 (hh b))
  obtain ⟨b, hb⟩ := this
  exact prod_eq_zero (mem_univ b) (gmom_of_odd hb)

/-- **stage one**: perturb the code -/
theorem exists_reference {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (g : Λ → Fin 5 → ℝ)
    (mom : ∀ n ≤ 32, ((5 : ℝ) ^ Fintype.card Λ)⁻¹ * ∑ U : Λ → Fin 5, (∑ r, g r (U r)) ^ n = gmom n)
    (d : ℕ) (hd : 0 < d) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ n : ℕ, n ≤ 5 * (5 * (d * Fintype.card Λ)) ^ 25 ∧ ∃ (p : Fin n → ℝ) (w : Fin n → Fin d → ℝ),
      (∀ t, 0 < p t) ∧ (Phi ex24 (pm w) * (Phi ex24 (pm w))ᵀ).det ≠ 0 ∧
      (∀ β : Fin d → ℕ, ∑ b, β b ≤ 2 → smom p w β = ∏ b, gmom (β b)) ∧
      ∀ β : Fin d → Fin 33, ∑ b, (β b : ℕ) ≤ 32 →
        |smom p w (fun b => β b) - ∏ b, gmom (β b)| ≤ ε := by
  classical
  obtain ⟨Ω, _, _, z, cΩ, code⟩ := exists_transverse g mom d hd
  set n := max (Fintype.card Ω) (Fintype.card (Idx24 d)) with hn
  have cn : n ≤ 5 * (5 * (d * Fintype.card Λ)) ^ 25 := by
    refine max_le cΩ ((card_Idx24 d).trans ?_)
    have L : 1 ≤ Fintype.card Λ := Fintype.card_pos
    have h1 : d + 1 ≤ 5 * (d * Fintype.card Λ) := by
      have := Nat.le_mul_of_pos_right d L
      omega
    refine (Nat.pow_le_pow_left h1 24).trans ?_
    refine (Nat.pow_le_pow_right (by omega) (by norm_num : 24 ≤ 25)).trans ?_
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  refine ⟨n, cn, ?_⟩
  -- pad the code
  obtain ⟨emb⟩ : Nonempty (Ω ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact le_max_left _ _)
  set π : Fin n → Ω := Function.invFun emb with hπ
  have πs : Function.Surjective π := Function.invFun_surjective emb.injective
  set fib : Ω → ℕ := fun ω => (univ.filter fun t => π t = ω).card with hfib
  have fib0 : ∀ ω, 0 < fib ω := fun ω => by
    obtain ⟨t, ht⟩ := πs ω
    exact card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩
  set p0 : Fin n → ℝ := fun t => (Fintype.card Ω : ℝ)⁻¹ / fib (π t) with hp0
  set w0 : Fin n → Fin d → ℝ := fun t => z (π t) with hw0
  have p00 : ∀ t, 0 < p0 t := fun t => by
    have h1 : (0 : ℝ) < fib (π t) := by exact_mod_cast fib0 _
    have h2 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    exact div_pos (inv_pos.2 h2) h1
  have push : ∀ F : Ω → ℝ, ∑ t, p0 t * F (π t) = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, F ω := by
    intro F
    rw [← sum_fiberwise_of_maps_to (g := π) (t := univ) (fun _ _ => mem_univ _), mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    have : ∀ t ∈ univ.filter (fun t => π t = ω), p0 t * F (π t)
        = (Fintype.card Ω : ℝ)⁻¹ / fib ω * F ω := fun t ht => by
      rw [hp0]
      simp only
      rw [(mem_filter.1 ht).2]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have h1 : (fib ω : ℝ) ≠ 0 := by exact_mod_cast (fib0 ω).ne'
    change (fib ω : ℝ) * _ = _
    field_simp
  have m0 : ∀ β : Fin d → ℕ, ∑ b, β b ≤ 32 → smom p0 w0 β = ∏ b, gmom (β b) := by
    intro β hβ
    rw [smom, push fun ω => (∏ b, z ω b ^ β b + ∏ b, (-z ω b) ^ β b) / 2]
    exact code β hβ
  -- the degree-two system
  set m2 : Idx2 d → ℝ := fun k => ∏ b, gmom (ex2 k b) with hm2
  have start : Phi ex2 w0 *ᵥ p0 = m2 := by
    funext k
    have h := m0 (ex2 k) (le_trans k.2.1 (by norm_num))
    rw [smom_even _ _ (show Even (∑ b, ex2 k b) from k.2.2)] at h
    change ∑ t, Phi ex2 w0 k t * p0 t = ∏ b, gmom (ex2 k b)
    refine Eq.trans ?_ h
    exact sum_congr rfl fun t _ => mul_comm (Phi ex2 w0 k t) (p0 t)
  have det2 : (Phi ex2 w0 * (Phi ex2 w0)ᵀ).det ≠ 0 := by
    refine det_of_gaussian_moments ex2 ex2_inj (fun k => k.2.1) (fun k => k.2.2) w0 p0 fun γ hγ e => ?_
    have h := m0 γ (hγ.trans (by norm_num))
    rwa [smom_even _ _ e] at h
  set p : (Fin n → Fin d → ℝ) → Fin n → ℝ := fun w => solveW (Phi ex2 w) p0 m2 with hp
  have pc : ContinuousAt p w0 := continuousAt_solveW (continuous_Phi ex2) det2 p0 m2
  have pw0 : p w0 = p0 := by
    rw [hp]; simp only; rw [← start]; exact solveW_self _ _
  -- the conditions valid near the code
  have near1 : ∀ᶠ w in 𝓝 w0, ∀ t, 0 < p w t := by
    refine eventually_all.2 fun t => ?_
    have : ContinuousAt (fun w => p w t) w0 := (continuous_apply t).continuousAt.comp pc
    refine this.eventually_const_lt ?_
    change 0 < p w0 t
    rw [pw0]; exact p00 t
  have near2 : ∀ᶠ w in 𝓝 w0, (Phi ex2 w * (Phi ex2 w)ᵀ).det ≠ 0 :=
    ((continuous_Phi ex2).matrix_mul (continuous_Phi ex2).matrix_transpose).matrix_det.continuousAt.eventually_ne
      det2
  have near3 : ∀ᶠ w in 𝓝 w0, ∀ β : Fin d → Fin 33, ∑ b, (β b : ℕ) ≤ 32 →
      |smom (p w) w (fun b => β b) - ∏ b, gmom (β b)| < ε := by
    refine eventually_all.2 fun β => ?_
    by_cases hβ : ∑ b, (β b : ℕ) ≤ 32
    swap
    · exact Eventually.of_forall fun _ h => absurd h hβ
    have c : ContinuousAt (fun w => smom (p w) w (fun b => β b)) w0 := by
      unfold smom
      refine tendsto_finsetSum _ fun t _ => ?_
      have a : ContinuousAt (fun w => p w t) w0 := (continuous_apply t).continuousAt.comp pc
      have q : ∀ b, Continuous fun w : Fin n → Fin d → ℝ => w t b := fun b =>
        (continuous_apply b).comp (continuous_apply t)
      refine a.mul (Continuous.continuousAt (Continuous.div_const (Continuous.add ?_ ?_) _))
      · exact continuous_finsetProd _ fun b _ => (q b).pow _
      · exact continuous_finsetProd _ fun b _ => (q b).neg.pow _
    have v : smom (p w0) w0 (fun b => (β b : ℕ)) = ∏ b, gmom (β b) := by
      rw [pw0]; exact m0 _ hβ
    have : ContinuousAt (fun w => |smom (p w) w (fun b => β b) - ∏ b, gmom (β b)|) w0 :=
      (c.sub continuousAt_const).abs
    refine (this.eventually_lt_const (u := ε) ?_).mono fun w h _ => h
    change |smom (p w0) w0 (fun b => (β b : ℕ)) - ∏ b, gmom (β b)| < ε
    rw [v, sub_self, abs_zero]; exact ε0
  -- generic position
  have F0 : detPoly (T := Fin n) (ex24 (d := d)) ≠ 0 := by
    intro h
    obtain ⟨y, hy⟩ := exists_unisolvent (K := Idx24 d) (T := Fin n) ex24 ex24_inj
      (by rw [Fintype.card_fin]; exact le_max_right _ _)
    have d0 : (Phi ex24 y * (Phi ex24 y)ᵀ).det ≠ 0 := by
      refine det_of_surjective _ fun m => ?_
      obtain ⟨a, ha⟩ := hy m
      exact ⟨a, funext ha⟩
    have := congrArg (MvPolynomial.eval fun q : Fin n × Fin d => y q.1 q.2) h
    rw [eval_detPoly, map_zero] at this
    exact d0 this
  set U : Set (Fin n × Fin d → ℝ) := (fun x => fun t b => x (t, b)) ⁻¹'
    {w | (∀ t, 0 < p w t) ∧ (Phi ex2 w * (Phi ex2 w)ᵀ).det ≠ 0 ∧
      ∀ β : Fin d → Fin 33, ∑ b, (β b : ℕ) ≤ 32 → |smom (p w) w (fun b => β b) - ∏ b, gmom (β b)| < ε} with hU
  have curry : Continuous fun x : Fin n × Fin d → ℝ => fun t b => x (t, b) :=
    continuous_pi fun t => continuous_pi fun b => continuous_apply _
  have Un : U ∈ 𝓝 fun q : Fin n × Fin d => w0 q.1 q.2 :=
    curry.continuousAt.preimage_mem_nhds (near1.and (near2.and near3))
  obtain ⟨x, xU, hx⟩ := exists_near_eval_ne F0 _ Un
  obtain ⟨h1, h2, h3⟩ := xU
  set w : Fin n → Fin d → ℝ := fun t b => x (t, b) with hw
  refine ⟨p w, w, h1, ?_, fun β hβ => ?_, fun β hβ => (h3 β hβ).le⟩
  · rw [eval_detPoly] at hx
    refine det_of_surjective _ fun m => ?_
    obtain ⟨a, ha⟩ := surjective_of_det hx m
    refine ⟨fun q => if q.2 then a q.1 else 0, ?_⟩
    rw [← ha]
    funext k
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, mul_zero, add_zero]
    rfl
  · rcases Nat.even_or_odd (∑ b, β b) with e | o
    swap
    · rw [smom_odd _ _ o, gmom_prod_odd o]
    have le : ∀ b, β b < 3 := fun b =>
      Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b)).trans hβ)
    set k : Idx2 d := ⟨fun b => ⟨β b, le b⟩, hβ, e⟩ with hk
    have s := congrFun (solveW_moments h2 p0 m2) k
    rw [smom_even _ _ e]
    refine Eq.trans ?_ (show m2 k = ∏ b, gmom (β b) from rfl)
    rw [← s]
    change _ = ∑ t, Phi ex2 w k t * p w t
    exact sum_congr rfl fun t _ => mul_comm (p w t) (Phi ex2 w k t)

end SGF.CodeArr

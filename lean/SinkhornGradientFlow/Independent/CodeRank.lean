module

public import SinkhornGradientFlow.Independent.CodeRankSites
public import SinkhornGradientFlow.Independent.PairMoments

/-! # Lemma `ng:lem:code-rank` (line 16654): the rank statement and its uniform lower bound -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset SGF
open scoped ENNReal NNReal

noncomputable section

namespace SGF.CodeRank

open SGF.CodePair

variable {J e e' : ℕ} [NeZero J] {v : ZMod J → E (J - 1)} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e}
  {S' : SiteArray J e'} (H : IsCodePair v B η h S S')

include H

/-- an almost sure property of the labels holds almost surely in `G` for every site pair -/
lemma ae_each {P : (Fin S.n × Fin S'.n) × ℝ → Prop} (hP : ∀ᵐ w ∂labelMeasure B S S', P w) (i : Fin S.n)
    (j : Fin S'.n) : ∀ᵐ g ∂lineGaussian B, P ((i, j), g) := by
  have pos : ENNReal.ofReal (S.a i * S'.a j) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (H.code.pos i) (H.code'.pos j))).ne'
  have ac : (lineGaussian B).map (Prod.mk (i, j)) ≪ labelMeasure B S S' := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    rw [label_eq H] at hs
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Finset.sum_eq_zero_iff] at hs
    exact (mul_eq_zero.1 (hs i (Finset.mem_univ _) j (Finset.mem_univ _))).resolve_left pos
  exact ae_of_ae_map measurable_prodMk_left.aemeasurable (ac.ae_le hP)

/-- **the rank statement** of Lemma C.8 -/
theorem rank {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (P : Fin 48 → Fin S.n × Fin S'.n → ℝ)
    (mem : ∀ l : Fin 48, P l ∈ siteSpace S S' (48 - (l + 1)))
    (zero : ∀ᵐ w ∂labelMeasure B S S', ∑ l : Fin 48, ((l : ℝ) + 1) * mixY h S S' ρ w ^ (l : ℕ) * P l w.1 = 0) :
    P = 0 := by
  have rep : ∀ l : Fin 48, ∃ p : MvPolynomial ((Fin (J - 1) ⊕ Fin e) ⊕ (Fin (J - 1) ⊕ Fin e')) ℝ,
      p.totalDegree ≤ 47 - (l : ℕ) ∧ ∀ i j, P l (i, j) = MvPolynomial.eval (Sum.elim (S.x i) (S'.x j)) p := by
    intro l
    obtain ⟨p, hp, e⟩ := Submodule.mem_map.1 (mem l)
    refine ⟨p, ?_, fun i j => ?_⟩
    · have := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 hp
      have l48 := l.isLt
      omega
    · rw [← e]
      rfl
  choose p deg val using rep
  have poly : ∀ i j, ∀ᵐ g ∂lineGaussian B, ∑ l : Fin 48,
      ((l : ℝ) + 1) * (ρ * nodeF h S S' (i, j) + √(1 - ρ ^ 2) * g) ^ (l : ℕ) * P l (i, j) = 0 := fun i j =>
    ae_each H zero i j
  suffices ∀ l i j, P l (i, j) = 0 by
    funext l ⟨i, j⟩
    exact this l i j
  rcases hρ.2.lt_or_eq with lt | one
  · -- `ρ < 1`: the conditional law of `Y` has no atoms, so the coefficients vanish
    intro l i j
    have σ0 : √(1 - ρ ^ 2) ≠ 0 := by
      have := hρ.1
      exact (Real.sqrt_pos.2 (by nlinarith)).ne'
    set F := nodeF h S S' (i, j)
    set Q : Polynomial ℝ := ∑ l : Fin 48, Polynomial.C (((l : ℝ) + 1) * P l (i, j)) * Polynomial.X ^ (l : ℕ) with hQ
    have var : (B ^ 2).toNNReal ≠ 0 := by
      have := H.pos
      exact (Real.toNNReal_pos.2 (by positivity)).ne'
    have : NullSingletonClass (lineGaussian B) := by
      rw [line_eq]; exact noAtoms_gaussianReal var
    have inf : {g : ℝ | Q.eval (ρ * F + √(1 - ρ ^ 2) * g) = 0}.Infinite := by
      intro fin
      have ae : ∀ᵐ g ∂lineGaussian B, g ∈ {g : ℝ | Q.eval (ρ * F + √(1 - ρ ^ 2) * g) = 0} := by
        filter_upwards [poly i j] with g hg
        change Q.eval (ρ * F + √(1 - ρ ^ 2) * g) = 0
        rw [hQ, Polynomial.eval_finsetSum, ← hg]
        refine sum_congr rfl fun l _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
      have nil := fin.countable.ae_notMem (lineGaussian B)
      have : ∀ᵐ _ ∂lineGaussian B, False := by
        filter_upwards [ae, nil] with g a b using b a
      rw [ae_iff] at this
      simp only [not_false_eq_true, setOf_true, measure_univ] at this
      exact one_ne_zero this
    have Q0 : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Q ?_
      refine (inf.image (f := fun g => ρ * F + √(1 - ρ ^ 2) * g) fun a _ b _ h => ?_).mono ?_
      · exact mul_left_cancel₀ σ0 (add_left_cancel h)
      · rintro y ⟨g, hg, rfl⟩
        exact hg
    have : Q.coeff (l : ℕ) = ((l : ℝ) + 1) * P l (i, j) := by
      rw [hQ, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [sum_eq_single l (fun m _ hm => if_neg fun e => hm (Fin.ext e.symm))
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    rw [Q0, Polynomial.coeff_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero _)
  · -- `ρ = 1`: the two groups are separated
    have nodes : ∀ i j, ∑ l : Fin 48, ((l : ℝ) + 1) * h (S.c i + S'.c j) ^ (l : ℕ)
        * MvPolynomial.eval (Sum.elim (S.x i) (S'.x j)) (p l) = 0 := by
      intro i j
      have := poly i j
      rw [one] at this
      simp only [one_pow, sub_self, Real.sqrt_zero, zero_mul, add_zero, one_mul] at this
      obtain ⟨_, hg⟩ := this.exists
      rw [← hg]
      exact sum_congr rfl fun l _ => by rw [val]; rfl
    intro l i j
    rw [val]
    exact rank_nodes H p deg nodes l i j

/-! ## the uniform lower bound -/

variable (κ : Fin 48 → Type) [∀ l, Fintype (κ l)]
  (b : ∀ l : Fin 48, Module.Basis (κ l) ℝ (siteSpace S S' (48 - (l + 1))))

/-- the expectation in closed form -/
def quad (B : ℝ) (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e')
    (b : ∀ l : Fin 48, Module.Basis (κ l) ℝ (siteSpace S S' (48 - (l + 1)))) (ρ : ℝ) (a : ∀ l, κ l → ℝ) : ℝ :=
  ∑ i, ∑ j, (S.a i * S'.a j) * ∑ q : Σ l, κ l, ∑ q' : Σ l, κ l,
    (a q.1 q.2 * ((q.1 : ℝ) + 1) * (b q.1 q.2 : Fin S.n × Fin S'.n → ℝ) (i, j))
      * (a q'.1 q'.2 * ((q'.1 : ℝ) + 1) * (b q'.1 q'.2 : Fin S.n × Fin S'.n → ℝ) (i, j))
      * phi B ρ (nodeF h S S' (i, j)) ((q.1 : ℕ) + q'.1)

/-- the integrand of Lemma C.8 -/
def integrand (h : ZMod J → ℝ) (S : SiteArray J e) (S' : SiteArray J e')
    (b : ∀ l : Fin 48, Module.Basis (κ l) ℝ (siteSpace S S' (48 - (l + 1)))) (ρ : ℝ) (a : ∀ l, κ l → ℝ)
    (w : (Fin S.n × Fin S'.n) × ℝ) : ℝ :=
  ∑ l : Fin 48, ∑ k, a l k * ((l : ℝ) + 1) * mixY h S S' ρ w ^ (l : ℕ) * (b l k : Fin S.n × Fin S'.n → ℝ) w.1

lemma integral_sq (ρ : ℝ) (a : ∀ l, κ l → ℝ) :
    Integrable (fun w => integrand κ h S S' b ρ a w ^ 2) (labelMeasure B S S') ∧
      ∫ w, integrand κ h S S' b ρ a w ^ 2 ∂labelMeasure B S S' = quad κ B h S S' b ρ a := by
  have m : Measurable fun w => integrand κ h S S' b ρ a w ^ 2 := by
    refine measurable_from_prod_countable_right fun p => ?_
    unfold integrand mixY
    fun_prop
  have sq : ∀ i j g, integrand κ h S S' b ρ a ((i, j), g) ^ 2
      = ∑ q : Σ l, κ l, ∑ q' : Σ l, κ l,
        (a q.1 q.2 * ((q.1 : ℝ) + 1) * (b q.1 q.2 : Fin S.n × Fin S'.n → ℝ) (i, j))
          * (a q'.1 q'.2 * ((q'.1 : ℝ) + 1) * (b q'.1 q'.2 : Fin S.n × Fin S'.n → ℝ) (i, j))
          * (ρ * nodeF h S S' (i, j) + √(1 - ρ ^ 2) * g) ^ ((q.1 : ℕ) + q'.1) := by
    intro i j g
    have flat : integrand κ h S S' b ρ a ((i, j), g) = ∑ q : Σ l, κ l,
        (a q.1 q.2 * ((q.1 : ℝ) + 1) * (b q.1 q.2 : Fin S.n × Fin S'.n → ℝ) (i, j))
          * (ρ * nodeF h S S' (i, j) + √(1 - ρ ^ 2) * g) ^ (q.1 : ℕ) := by
      rw [integrand, Fintype.sum_sigma]
      exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mixY]; ring
    rw [flat, sq, sum_mul_sum]
    exact sum_congr rfl fun q _ => sum_congr rfl fun q' _ => by rw [pow_add]; ring
  have int : ∀ p, Integrable (fun g => integrand κ h S S' b ρ a (p, g) ^ 2) (lineGaussian B) := by
    rintro ⟨i, j⟩
    simp only [sq]
    exact integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ =>
      (integrable_phi B _ _ _).const_mul _
  refine ⟨(integral_label H m int).1, ?_⟩
  rw [(integral_label H m int).2, quad]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg _ ?_
  simp only [sq]
  rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun q' _ => (integrable_phi B _ _ _).const_mul _]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_finsetSum _ fun q' _ => (integrable_phi B _ _ _).const_mul _]
  exact sum_congr rfl fun q' _ => integral_const_mul _ _

omit [NeZero J] H in
lemma continuous_quad : Continuous fun x : ℝ × (∀ l, κ l → ℝ) => quad κ B h S S' b x.1 x.2 := by
  have cphi : ∀ F n, Continuous fun x : ℝ × (∀ l, κ l → ℝ) => phi B x.1 F n := fun F n => by
    simp only [phi_expand]
    fun_prop
  unfold quad
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun q' _ => ?_
  have ca : ∀ q : Σ l, κ l, Continuous fun x : ℝ × (∀ l, κ l → ℝ) => x.2 q.1 q.2 := fun q =>
    (continuous_apply q.2).comp ((continuous_apply q.1).comp continuous_snd)
  exact (((ca q).mul continuous_const).mul continuous_const |>.mul
    (((ca q').mul continuous_const).mul continuous_const)).mul (cphi _ _)

/-- the coefficient sphere -/
def sphere : Set (∀ l, κ l → ℝ) := {a | ∑ l, ∑ k, a l k ^ 2 = 1}

omit [NeZero J] H in
lemma compact_sphere : IsCompact (sphere κ) := by
  have box : IsCompact (Set.pi univ fun l => Set.pi univ fun _ : κ l => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun l => isCompact_univ_pi fun _ => CompactIccSpace.isCompact_Icc
  refine box.of_isClosed_subset ?_ fun a ha l _ k _ => ?_
  · refine isClosed_eq (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ => ?_) continuous_const
    exact ((continuous_apply k).comp (continuous_apply l)).pow 2
  · have h1 : a l k ^ 2 ≤ ∑ k, a l k ^ 2 :=
      single_le_sum (fun k _ => sq_nonneg (a l k)) (Finset.mem_univ k)
    have h2 : ∑ k, a l k ^ 2 ≤ ∑ l, ∑ k, a l k ^ 2 :=
      single_le_sum (f := fun l => ∑ k, a l k ^ 2) (fun l _ => sum_nonneg fun k _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h3 : ∑ l, ∑ k, a l k ^ 2 = 1 := ha
    have h4 : a l k ^ 2 ≤ 1 := by linarith
    exact abs_le.1 ((sq_le_one_iff_abs_le_one (a l k)).1 h4)

/-- at every `ρ ∈ [0,1]` the form is positive on the sphere -/
lemma quad_pos {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {a : ∀ l, κ l → ℝ} (ha : a ∈ sphere κ) :
    0 < quad κ B h S S' b ρ a := by
  have val := integral_sq H κ b ρ a
  rw [← val.2]
  refine lt_of_le_of_ne (integral_nonneg fun w => sq_nonneg _) fun zero => ?_
  have ae := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg _) val.1).1 zero.symm
  have exP : ∀ l : Fin 48, ∃ P : siteSpace S S' (48 - (l + 1)), P = ∑ k, a l k • b l k := fun l => ⟨_, rfl⟩
  choose Pa hPa using exP
  have coe : ∀ (l : Fin 48) (p), (Pa l : Fin S.n × Fin S'.n → ℝ) p
      = ∑ k, a l k * (b l k : Fin S.n × Fin S'.n → ℝ) p := fun l p => by
    rw [hPa]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have P0 := rank H hρ (fun l => (Pa l : Fin S.n × Fin S'.n → ℝ)) (fun l => (Pa l).2) (by
    filter_upwards [ae] with w hw
    have hw' : integrand κ h S S' b ρ a w = 0 := pow_eq_zero_iff two_ne_zero |>.1 hw
    rw [← hw', integrand]
    refine sum_congr rfl fun l _ => ?_
    rw [coe, mul_sum]
    exact sum_congr rfl fun k _ => by ring)
  have a00 : ∀ l k, a l k = 0 := fun l k => by
    have z : Pa l = 0 := Subtype.ext (congrFun P0 l)
    rw [hPa] at z
    exact Fintype.linearIndependent_iff.1 (b l).linearIndependent _ z k
  have one : (∑ l, ∑ k, a l k ^ 2) = 1 := ha
  simp [a00] at one

/-- **the uniform lower bound** of Lemma C.8 -/
theorem lower : ∃ c > 0, ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ a : ∀ l, κ l → ℝ, ∑ l, ∑ k, a l k ^ 2 = 1 →
    c ≤ ∫ w, integrand κ h S S' b ρ a w ^ 2 ∂labelMeasure B S S' := by
  have K : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ sphere κ) := CompactIccSpace.isCompact_Icc.prod (compact_sphere κ)
  have low : ∃ c > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1 ×ˢ sphere κ, c ≤ quad κ B h S S' b x.1 x.2 :=
    K.exists_forall_le' (continuous_quad κ (B := B) (h := h) b).continuousOn
      fun x hx => quad_pos H κ b hx.1 hx.2
  obtain ⟨c, c0, hc⟩ := low
  refine ⟨c, c0, fun ρ hρ a ha => ?_⟩
  rw [(integral_sq H κ b ρ a).2]
  exact hc (ρ, a) ⟨hρ, ha⟩

end SGF.CodeRank

namespace SGF

variable {J e e' : ℕ} [NeZero J]

/-- **Lemma C.8** (`ng:lem:code-rank`) -/
theorem code_rank {v} {B η : ℝ} {h : ZMod J → ℝ} {S : SiteArray J e} {S' : SiteArray J e'}
    (H : IsCodePair v B η h S S') :
    (∀ ρ ∈ Icc (0 : ℝ) 1, ∀ P : Fin 48 → Fin S.n × Fin S'.n → ℝ, (∀ l : Fin 48, P l ∈ siteSpace S S' (48 - (l + 1))) →
      (∀ᵐ w ∂labelMeasure B S S', ∑ l : Fin 48, ((l : ℝ) + 1) * mixY h S S' ρ w ^ (l : ℕ) * P l w.1 = 0) → P = 0) ∧
    ∀ (κ : Fin 48 → Type) [∀ l, Fintype (κ l)] (b : ∀ l : Fin 48, Module.Basis (κ l) ℝ (siteSpace S S' (48 - (l + 1)))),
      ∃ c > 0, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ a : ∀ l, κ l → ℝ, ∑ l, ∑ k, a l k ^ 2 = 1 →
        c ≤ ∫ w, (∑ l : Fin 48, ∑ k, a l k * ((l : ℝ) + 1) * mixY h S S' ρ w ^ (l : ℕ) *
          (b l k : Fin S.n × Fin S'.n → ℝ) w.1) ^ 2 ∂labelMeasure B S S' :=
  ⟨fun _ hρ P mem zero => CodeRank.rank H hρ P mem zero, fun κ _ b => CodeRank.lower H κ b⟩

end SGF

module
public import SinkhornGradientFlow.Independent.InterpSites
public import SinkhornGradientFlow.Independent.AnalyticSolve

/-!
# Lemma 5.10 (`lem:interpolation`, manuscript line 7258): interpolation at `O(d^k)` nodes of `𝕋^d`

Surjectivity of the jet map at the sites, then an analytic path to the given nodes.
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real Matrix
open scoped RealInnerProductSpace
namespace SGF.Interp
open SGF.Trig SGF.Nine

variable {d k r N : ℕ}

local notation "K" => freqs d (k + 3)

/-- coefficients of the derivative in direction `e_a` -/
noncomputable def dp (a : Fin d) (p : K → ℝ × ℝ) : K → ℝ × ℝ :=
  fun κ => ((p κ).2 * (κ.1 a : ℝ), -(p κ).1 * (κ.1 a : ℝ))

lemma pd_tpoly (a : Fin d) (p : K → ℝ × ℝ) :
    pd (tpoly (lf (k + 3)) p) a = tpoly (lf (k + 3)) (dp a p) := by
  funext x
  rw [pd, (hasFDerivAt_tpoly (lf (k + 3)) p x).fderiv, dpoly, tpoly, _root_.sum_apply]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have e : ⟪lf (k + 3) κ, EuclideanSpace.single a (1 : ℝ)⟫ = (κ.1 a : ℝ) := by
    simp [lf, inner_ivec, mul_ite]
  rw [_root_.smul_apply, innerSL_apply_apply, e, smul_eq_mul]
  simp only [dp]
  ring

/-- the jet of a trigonometric polynomial -/
noncomputable def jp (p : K → ℝ × ℝ) (x : E d) : JT d → ℝ
  | .inl _ => tpoly (lf (k + 3)) p x
  | .inr (.inl a) => tpoly (lf (k + 3)) (dp a p) x
  | .inr (.inr q) => tpoly (lf (k + 3)) (dp q.1.1 (dp q.1.2 p)) x

lemma jetOf_tpoly (p : K → ℝ × ℝ) (x : E d) : jetOf (tpoly (lf (k + 3)) p) x = jp p x := by
  funext τ
  rcases τ with _ | a | q
  · rfl
  · exact congrFun (pd_tpoly a p) x
  · show pd (pd (tpoly (lf (k + 3)) p) q.1.2) q.1.1 x = _
    rw [pd_tpoly, pd_tpoly]
    rfl

abbrev Coef (d k : ℕ) := freqs d (k + 3) × Fin 2 → ℝ

def pc (x : Coef d k) : K → ℝ × ℝ := fun κ => (x (κ, 0), x (κ, 1))

lemma tpoly_add (p q : K → ℝ × ℝ) (x : E d) :
    tpoly (lf (k + 3)) (p + q) x = tpoly (lf (k + 3)) p x + tpoly (lf (k + 3)) q x := by
  simp only [tpoly, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma tpoly_smul (c : ℝ) (p : K → ℝ × ℝ) (x : E d) :
    tpoly (lf (k + 3)) (c • p) x = c * tpoly (lf (k + 3)) p x := by
  simp only [tpoly, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma dp_add (a : Fin d) (p q : K → ℝ × ℝ) : dp a (p + q) = dp a p + dp a q := by
  funext κ
  exact Prod.ext (by simp [dp]; ring) (by simp [dp]; ring)

lemma dp_smul (a : Fin d) (c : ℝ) (p : K → ℝ × ℝ) : dp a (c • p) = c • dp a p := by
  funext κ
  exact Prod.ext (by simp [dp]; ring) (by simp [dp]; ring)

noncomputable def jetMap (nodes : Fin N → E d) : Coef d k →ₗ[ℝ] (Fin N × JT d → ℝ) where
  toFun x := fun i => jp (pc x) (nodes i.1) i.2
  map_add' x y := by
    funext ⟨i, τ⟩
    have h : pc (x + y) = pc x + pc y := rfl
    rcases τ with _ | a | q <;> simp only [jp, h, dp_add, tpoly_add, Pi.add_apply]
  map_smul' c x := by
    funext ⟨i, τ⟩
    have h : pc (c • x) = c • pc x := rfl
    rcases τ with _ | a | q <;>
      simp only [jp, h, dp_smul, tpoly_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

lemma analytic_tpoly_line (p : K → ℝ × ℝ) (x v : E d) (s : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => tpoly (lf (k + 3)) p (x + s • v)) s := by
  unfold tpoly
  refine Finset.analyticAt_fun_sum _ fun κ _ => ?_
  have h : AnalyticAt ℝ (fun s : ℝ => ⟪lf (k + 3) κ, x + s • v⟫) s := by
    simp only [inner_add_right, real_inner_smul_right]
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  exact (analyticAt_const.mul (analyticAt_cos.comp h)).add (analyticAt_const.mul (analyticAt_sin.comp h))

lemma analytic_jetMap (w v : Fin N → E d) (i : Fin N × JT d) (x : Coef d k) (s : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => jetMap (fun j => w j + s • v j) x i) s := by
  obtain ⟨i, τ⟩ := i
  rcases τ with _ | a | q <;> exact analytic_tpoly_line _ _ _ _

/-! ### surjectivity at the sites -/

variable (hBr : (k + 4) * r ≤ d) [Fact r.Prime]

omit [Fact r.Prime] in
lemma realize (nodes : Fin N → E d) (C : Finset (Fin d)) (g : Fin d → Trig1) (hC : C.card ≤ k + 3) :
    ∃ x : Coef d k, jetMap nodes x = fun i => jetOf (prodT C g) (nodes i.1) i.2 := by
  obtain ⟨p, hp⟩ := exists_coeff (k + 3) C g hC
  refine ⟨fun q => ![(p q.1).1, (p q.1).2] q.2, ?_⟩
  have h : pc (d := d) (k := k) (fun q => ![(p q.1).1, (p q.1).2] q.2) = p := funext fun κ => rfl
  funext ⟨i, τ⟩
  show jp _ (nodes i) τ = _
  rw [h, ← jetOf_tpoly, hp]

include hBr in
lemma jet_surjective (hr : k + 4 ≤ r) (σ : Fin N → Site k r) (hσ : Function.Injective σ) :
    Function.Surjective (jetMap (k := k) (fun i => site hBr (σ i))) := by
  classical
  set nodes := fun i => site hBr (σ i) with hnodes
  set R := LinearMap.range (jetMap (k := k) nodes) with hR
  have mem : ∀ (C : Finset (Fin d)) (g : Fin d → Trig1), C.card ≤ k + 3 →
      (fun i : Fin N × JT d => jetOf (prodT C g) (nodes i.1) i.2) ∈ R := fun C g hC =>
    realize nodes C g hC
  -- a product with these vanishing properties realizes a multiple of a basis vector
  have single : ∀ (C : Finset (Fin d)) (g : Fin d → Trig1), C.card ≤ k + 3 →
      ∀ (i : Fin N) (τ0 : JT d) (c : ℝ), c ≠ 0 →
      (∀ j, j ≠ i → ∀ τ, jetOf (prodT C g) (nodes j) τ = 0) →
      (∀ τ, jetOf (prodT C g) (nodes i) τ = Pi.single (M := fun _ => ℝ) τ0 c τ) →
      Pi.single (M := fun _ => ℝ) (i, τ0) 1 ∈ R := by
    intro C g hC i τ0 c hc hoff hon
    have e : Pi.single (M := fun _ => ℝ) (i, τ0) 1
        = c⁻¹ • fun j : Fin N × JT d => jetOf (prodT C g) (nodes j.1) j.2 := by
      funext ⟨j, τ⟩
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj
        rw [hon]
        by_cases hτ : τ = τ0
        · subst hτ
          rw [Pi.single_eq_same, Pi.single_eq_same, inv_mul_cancel₀ hc]
        · rw [Pi.single_eq_of_ne (by simpa using hτ), Pi.single_eq_of_ne hτ, mul_zero]
      · rw [hoff j hj, mul_zero, Pi.single_eq_of_ne (by simp [hj])]
    rw [e]
    exact R.smul_mem _ (mem C g hC)
  -- coordinates of matching sites
  have coords : ∀ (f : Site k r) (I : Finset (Fin (k + 4))), ∀ c ∈ coordsI hBr f I,
      ev Lg (site hBr f c) = 1 ∧ ev (der Lg) (site hBr f c) = 0
        ∧ ev (der (der Lg)) (site hBr f c) = -(1 / 2) := fun f I c hc => Lg_match hBr hc
  have sin0 : ∀ (f : Site k r) (c : Fin d), ev Sg (site hBr f c) = 0 := fun f c => by
    simp [ev, Sg, sin_site]
  have sin1 : ∀ (f : Site k r) (c : Fin d), ev (der Sg) (site hBr f c) = cos (site hBr f c) :=
    fun f c => by simp [ev, der, Sg]
  have sin2 : ∀ (f : Site k r) (c : Fin d), ev (der (der Sg)) (site hBr f c) = 0 := fun f c => by
    simp [ev, der, Sg, sin_site]
  have cos_ne : ∀ (f : Site k r) (c : Fin d), cos (site hBr f c) ≠ 0 := fun f c h => by
    have := cos_site_sq hBr f c
    simp [h] at this
  -- first derivatives
  have hd1 : ∀ (i : Fin N) (a : Fin d), Pi.single (M := fun _ => ℝ) (i, (.inr (.inl a) : JT d)) 1 ∈ R := by
    intro i a
    obtain ⟨I, hI, hav⟩ := exists_blocks (r := r) hBr {a} (by simp) (k + 1) (by simp)
    have ha : a ∉ coordsI hBr (σ i) I := hav _ a (Finset.mem_singleton_self a)
    set C := insert a (coordsI hBr (σ i) I) with hC
    set g : Fin d → Trig1 := Function.update (fun _ => Lg) a Sg with hg
    have ga : g a = Sg := Function.update_self _ _ _
    have gc : ∀ c, c ≠ a → g c = Lg := fun c hc => Function.update_of_ne hc _ _
    have hca : ∀ c ∈ coordsI hBr (σ i) I, c ≠ a := fun c hc h => ha (h ▸ hc)
    refine single C g (by rw [hC, Finset.card_insert_of_notMem ha, card_coordsI]; omega) i _
      (cos (site hBr (σ i) a)) (cos_ne _ _) (fun j hj τ => ?_) fun τ => ?_
    · obtain ⟨J, hJ, hJc, hJn⟩ := exists_unmatched hr (hσ.ne hj.symm) I 1 (by omega)
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hJc
      have hbI : b ∈ I := hJ (Finset.mem_singleton_self b)
      have hc1 : coord hBr b (sval (σ i) b) ∈ coordsI hBr (σ i) I := Finset.mem_image_of_mem _ hbI
      have hu := Lg_unmatched hBr (σ i) (σ j) b (hJn b (Finset.mem_singleton_self b))
      exact jet_zero (c1 := coord hBr b (sval (σ i) b)) (c2 := a) (Finset.mem_insert_of_mem hc1)
        (Finset.mem_insert_self _ _) (hca _ hc1).symm (by rw [gc _ (hca _ hc1)]; exact hu.1)
        (by rw [gc _ (hca _ hc1)]; exact hu.2) (by rw [ga]; exact sin0 _ _) τ
    · have za : prodT C g (nodes i) = 0 :=
        prodT_zero (Finset.mem_insert_self _ _) (by rw [ga]; exact sin0 _ _)
      have zb : ∀ b, b ≠ a → prodT C (dT b g) (nodes i) = 0 := fun b hb =>
        prodT_zero (Finset.mem_insert_self _ _) (by rw [dT_ne hb.symm, ga]; exact sin0 _ _)
      have one : prodT C (dT a g) (nodes i) = cos (site hBr (σ i) a) := by
        rw [prodT, hC, Finset.prod_insert ha, dT_self, ga, sin1, Finset.prod_eq_one, mul_one]
        intro c hc
        rw [dT_ne (hca c hc), gc c (hca c hc)]
        exact (coords _ _ c hc).1
      rcases τ with _ | b | q
      · rw [Pi.single_eq_of_ne (by simp)]; exact za
      · rw [jet_d1]
        by_cases hb : b = a
        · subst hb
          rw [Pi.single_eq_same, ite_eq_left (Finset.mem_insert_self _ _), one]
        · rw [Pi.single_eq_of_ne (by simpa using hb), zb b hb, ite_self]
      · rw [Pi.single_eq_of_ne (by simp), jet_d2]
        have z2 : q.1.2 ∈ C → q.1.1 ∈ C → prodT C (dT q.1.1 (dT q.1.2 g)) (nodes i) = 0 := by
          intro h2 h1
          by_cases e1 : q.1.1 = a
          · by_cases e2 : q.1.2 = a
            · exact prodT_zero (Finset.mem_insert_self _ _)
                (by rw [e1, e2, dT_self, dT_self, ga]; exact sin2 _ _)
            · have hc : q.1.2 ∈ coordsI hBr (σ i) I := (Finset.mem_insert.1 h2).resolve_left e2
              refine prodT_zero h2 ?_
              rw [e1, dT_ne e2, dT_self, gc _ e2]
              exact (coords _ _ _ hc).2.1
          · by_cases e2 : q.1.2 = a
            · have hc : q.1.1 ∈ coordsI hBr (σ i) I := (Finset.mem_insert.1 h1).resolve_left e1
              refine prodT_zero h1 ?_
              rw [e2, dT_self, dT_ne e1, gc _ e1]
              exact (coords _ _ _ hc).2.1
            · exact prodT_zero (Finset.mem_insert_self _ _)
                (by rw [dT_ne (Ne.symm e1), dT_ne (Ne.symm e2), ga]; exact sin0 _ _)
        split_ifs with h2 h1
        exacts [z2 h2 h1, rfl, rfl]
  -- mixed second derivatives
  have hd2 : ∀ (i : Fin N) (q : {p : Fin d × Fin d // p.1 ≤ p.2}), q.1.1 ≠ q.1.2 →
      Pi.single (M := fun _ => ℝ) (i, (.inr (.inr q) : JT d)) 1 ∈ R := by
    intro i q hne
    set a := q.1.1 with hqa
    set b := q.1.2 with hqb
    obtain ⟨I, hI, hav⟩ := exists_blocks (r := r) hBr {a, b}
      (by rw [Finset.card_pair hne]; omega) (k + 1) (by rw [Finset.card_pair hne]; omega)
    have ha : a ∉ coordsI hBr (σ i) I := hav _ a (by simp)
    have hb : b ∉ coordsI hBr (σ i) I := hav _ b (by simp)
    have ha' : a ∉ insert b (coordsI hBr (σ i) I) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hne, ha⟩
    set C := insert a (insert b (coordsI hBr (σ i) I)) with hC
    set g : Fin d → Trig1 := Function.update (Function.update (fun _ => Lg) a Sg) b Sg with hg
    have ga : g a = Sg := by rw [hg, Function.update_of_ne hne, Function.update_self]
    have gb : g b = Sg := Function.update_self _ _ _
    have gc : ∀ c, c ≠ a → c ≠ b → g c = Lg := fun c h1 h2 => by
      rw [hg, Function.update_of_ne h2, Function.update_of_ne h1]
    have hca : ∀ c ∈ coordsI hBr (σ i) I, c ≠ a := fun c hc h => ha (h ▸ hc)
    have hcb : ∀ c ∈ coordsI hBr (σ i) I, c ≠ b := fun c hc h => hb (h ▸ hc)
    have aC : a ∈ C := Finset.mem_insert_self _ _
    have bC : b ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    refine single C g (by
        rw [hC, Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb, card_coordsI]; omega)
      i _ (cos (site hBr (σ i) a) * cos (site hBr (σ i) b)) (mul_ne_zero (cos_ne _ _) (cos_ne _ _))
      (fun j hj τ => ?_) fun τ => ?_
    · obtain ⟨J, hJ, hJc, hJn⟩ := exists_unmatched hr (hσ.ne hj.symm) I 1 (by omega)
      obtain ⟨b', rfl⟩ := Finset.card_eq_one.1 hJc
      have hbI : b' ∈ I := hJ (Finset.mem_singleton_self b')
      have hc1 : coord hBr b' (sval (σ i) b') ∈ coordsI hBr (σ i) I := Finset.mem_image_of_mem _ hbI
      have hu := Lg_unmatched hBr (σ i) (σ j) b' (hJn b' (Finset.mem_singleton_self b'))
      exact jet_zero (c1 := coord hBr b' (sval (σ i) b')) (c2 := a)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc1)) aC (hca _ hc1).symm
        (by rw [gc _ (hca _ hc1) (hcb _ hc1)]; exact hu.1)
        (by rw [gc _ (hca _ hc1) (hcb _ hc1)]; exact hu.2) (by rw [ga]; exact sin0 _ _) τ
    · have za : ∀ h : Fin d → Trig1, h a = Sg → prodT C h (nodes i) = 0 := fun h e =>
        prodT_zero aC (by rw [e]; exact sin0 _ _)
      have zb : ∀ h : Fin d → Trig1, h b = Sg → prodT C h (nodes i) = 0 := fun h e =>
        prodT_zero bC (by rw [e]; exact sin0 _ _)
      have zd1 : ∀ c, prodT C (dT c g) (nodes i) = 0 := by
        intro c
        by_cases hc : c = a
        · exact zb _ (by rw [dT_ne (hc ▸ hne.symm), gb])
        · exact za _ (by rw [dT_ne (Ne.symm hc), ga])
      rcases τ with _ | c | p
      · rw [Pi.single_eq_of_ne (by simp)]; exact za g ga
      · rw [Pi.single_eq_of_ne (by simp), jet_d1, zd1, ite_self]
      · rw [jet_d2]
        by_cases hpq : p = q
        · subst hpq
          rw [Pi.single_eq_same, ← hqa, ← hqb, ite_eq_left bC, ite_eq_left aC, prodT, hC,
            Finset.prod_insert ha', Finset.prod_insert hb, Finset.prod_eq_one, mul_one]
          · rw [dT_self, dT_ne hne, ga, sin1, dT_ne hne.symm, dT_self, gb, sin1]
          · intro c hc
            rw [dT_ne (hca c hc), dT_ne (hcb c hc), gc c (hca c hc) (hcb c hc)]
            exact (coords _ _ c hc).1
        rw [Pi.single_eq_of_ne (by simpa using hpq)]
        have z2 : prodT C (dT p.1.1 (dT p.1.2 g)) (nodes i) = 0 := by
          have hle : a ≤ b := q.2
          have hnot : ¬((p.1.1 = a ∧ p.1.2 = b) ∨ (p.1.1 = b ∧ p.1.2 = a)) := by
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact hpq (Subtype.ext (Prod.ext h1 h2))
            · have := p.2
              rw [h1, h2] at this
              exact hne (le_antisymm hle this)
          -- one of the two sines is differentiated an even number of times
          have dd : ∀ c : Fin d, p.1.1 ≠ c → p.1.2 ≠ c → dT p.1.1 (dT p.1.2 g) c = g c :=
            fun c h1 h2 => by rw [dT_ne (Ne.symm h1), dT_ne (Ne.symm h2)]
          have two : ∀ c : Fin d, p.1.1 = c → p.1.2 = c → dT p.1.1 (dT p.1.2 g) c = der (der (g c)) :=
            fun c h1 h2 => by rw [h1, h2, dT_self, dT_self]
          by_cases e1 : p.1.1 = a
          · by_cases e2 : p.1.2 = a
            · exact prodT_zero aC (by rw [two a e1 e2, ga]; exact sin2 _ _)
            · have e3 : p.1.2 ≠ b := fun h => hnot (Or.inl ⟨e1, h⟩)
              exact prodT_zero bC (by
                rw [dd b (fun h => hne (e1.symm.trans h)) e3, gb]; exact sin0 _ _)
          · by_cases e2 : p.1.2 = a
            · have e3 : p.1.1 ≠ b := fun h => hnot (Or.inr ⟨h, e2⟩)
              exact prodT_zero bC (by
                rw [dd b e3 (fun h => hne (e2.symm.trans h)), gb]; exact sin0 _ _)
            · exact prodT_zero aC (by rw [dd a e1 e2, ga]; exact sin0 _ _)
        rw [z2, ite_self, ite_self]
  -- pure second derivatives
  have hdd : ∀ (i : Fin N) (q : {p : Fin d × Fin d // p.1 ≤ p.2}), q.1.1 = q.1.2 →
      Pi.single (M := fun _ => ℝ) (i, (.inr (.inr q) : JT d)) 1 ∈ R := by
    intro i q hq
    set a := q.1.1 with hqa
    obtain ⟨I, hI, hav⟩ := exists_blocks (r := r) hBr {a} (by simp) (k + 2) (by simp)
    have ha : a ∉ coordsI hBr (σ i) I := hav _ a (Finset.mem_singleton_self a)
    set C := insert a (coordsI hBr (σ i) I) with hC
    set co := cos (site hBr (σ i) a) with hco
    set g : Fin d → Trig1 := Function.update (fun _ => Lg) a (-co, 1, 0) with hg
    have ga : g a = (-co, 1, 0) := Function.update_self _ _ _
    have gc : ∀ c, c ≠ a → g c = Lg := fun c hc => Function.update_of_ne hc _ _
    have hca : ∀ c ∈ coordsI hBr (σ i) I, c ≠ a := fun c hc h => ha (h ▸ hc)
    have aC : a ∈ C := Finset.mem_insert_self _ _
    have q0 : ev (g a) (nodes i a) = 0 := by
      rw [ga]; simp [ev, hco, hnodes]
    have q1 : ev (der (g a)) (nodes i a) = 0 := by
      rw [ga]; simp [ev, der, hnodes, sin_site]
    have q2 : ev (der (der (g a))) (nodes i a) = -co := by
      rw [ga]; simp [ev, der, hco, hnodes]
    refine single C g (by rw [hC, Finset.card_insert_of_notMem ha, card_coordsI]; omega) i _
      (-co) (neg_ne_zero.2 (cos_ne _ _)) (fun j hj τ => ?_) fun τ => ?_
    · obtain ⟨J, hJ, hJc, hJn⟩ := exists_unmatched hr (hσ.ne hj.symm) I 2 (by omega)
      obtain ⟨b1, b2, hb12, rfl⟩ := Finset.card_eq_two.1 hJc
      have h1 : coord hBr b1 (sval (σ i) b1) ∈ coordsI hBr (σ i) I :=
        Finset.mem_image_of_mem _ (hJ (by simp))
      have h2 : coord hBr b2 (sval (σ i) b2) ∈ coordsI hBr (σ i) I :=
        Finset.mem_image_of_mem _ (hJ (by simp))
      have u1 := Lg_unmatched hBr (σ i) (σ j) b1 (hJn b1 (by simp))
      have u2 := Lg_unmatched hBr (σ i) (σ j) b2 (hJn b2 (by simp))
      exact jet_zero (c1 := coord hBr b1 (sval (σ i) b1)) (c2 := coord hBr b2 (sval (σ i) b2))
        (Finset.mem_insert_of_mem h1) (Finset.mem_insert_of_mem h2)
        (fun e => hb12 (coord_inj hBr e).1.symm) (by rw [gc _ (hca _ h1)]; exact u1.1)
        (by rw [gc _ (hca _ h1)]; exact u1.2) (by rw [gc _ (hca _ h2)]; exact u2.1) τ
    · have za : ∀ b, b ≠ a → prodT C (dT b g) (nodes i) = 0 := fun b hb =>
        prodT_zero aC (by rw [dT_ne hb.symm]; exact q0)
      have zaa : prodT C (dT a g) (nodes i) = 0 := prodT_zero aC (by rw [dT_self]; exact q1)
      rcases τ with _ | c | p
      · rw [Pi.single_eq_of_ne (by simp)]; exact prodT_zero aC q0
      · rw [Pi.single_eq_of_ne (by simp), jet_d1]
        by_cases hc : c = a
        · rw [hc, zaa, ite_self]
        · rw [za c hc, ite_self]
      · rw [jet_d2]
        by_cases hpq : p = q
        · subst hpq
          rw [Pi.single_eq_same, ← hq, ← hqa, ite_eq_left aC, ite_eq_left aC, prodT, hC,
            Finset.prod_insert ha, dT_self, dT_self, Finset.prod_eq_one, mul_one]
          · exact q2
          · intro c hc
            rw [dT_ne (hca c hc), dT_ne (hca c hc), gc c (hca c hc)]
            exact (coords _ _ c hc).1
        rw [Pi.single_eq_of_ne (by simpa using hpq)]
        have z2 : p.1.2 ∈ C → p.1.1 ∈ C → prodT C (dT p.1.1 (dT p.1.2 g)) (nodes i) = 0 := by
          intro h2 h1
          have hnot : ¬(p.1.1 = a ∧ p.1.2 = a) := fun h =>
            hpq (Subtype.ext (Prod.ext h.1 (h.2.trans hq)))
          by_cases e1 : p.1.1 = a
          · have e2 : p.1.2 ≠ a := fun h => hnot ⟨e1, h⟩
            exact prodT_zero aC (by rw [e1, dT_self, dT_ne e2.symm]; exact q1)
          · by_cases e2 : p.1.2 = a
            · exact prodT_zero aC (by rw [e2, dT_ne (Ne.symm e1), dT_self]; exact q1)
            · exact prodT_zero aC (by rw [dT_ne (Ne.symm e1), dT_ne (Ne.symm e2)]; exact q0)
        split_ifs with h2 h1
        exacts [z2 h2 h1, rfl, rfl]
  -- values
  have hv : ∀ (i : Fin N), Pi.single (M := fun _ => ℝ) (i, (.inl () : JT d)) 1 ∈ R := by
    intro i
    obtain ⟨I, hI, -⟩ := exists_blocks (r := r) hBr ∅ (by simp) (k + 2) (by simp)
    set C := coordsI hBr (σ i) I with hC
    set g : Fin d → Trig1 := fun _ => Lg with hg
    have hCc : C.card ≤ k + 3 := by rw [hC, card_coordsI]; omega
    have hoff : ∀ j, j ≠ i → ∀ τ, jetOf (prodT C g) (nodes j) τ = 0 := by
      intro j hj τ
      obtain ⟨J, hJ, hJc, hJn⟩ := exists_unmatched hr (hσ.ne hj.symm) I 2 (by omega)
      obtain ⟨b1, b2, hb12, rfl⟩ := Finset.card_eq_two.1 hJc
      have h1 : coord hBr b1 (sval (σ i) b1) ∈ C := Finset.mem_image_of_mem _ (hJ (by simp))
      have h2 : coord hBr b2 (sval (σ i) b2) ∈ C := Finset.mem_image_of_mem _ (hJ (by simp))
      have u1 := Lg_unmatched hBr (σ i) (σ j) b1 (hJn b1 (by simp))
      have u2 := Lg_unmatched hBr (σ i) (σ j) b2 (hJn b2 (by simp))
      exact jet_zero (c1 := coord hBr b1 (sval (σ i) b1)) (c2 := coord hBr b2 (sval (σ i) b2))
        h1 h2 (fun e => hb12 (coord_inj hBr e).1.symm) u1.1 u1.2 u2.1 τ
    have one : ∀ h : Fin d → Trig1, (∀ c ∈ C, ev (h c) (nodes i c) = 1) → prodT C h (nodes i) = 1 :=
      fun h e => Finset.prod_eq_one e
    have z1 : ∀ a ∈ C, prodT C (dT a g) (nodes i) = 0 := fun a ha =>
      prodT_zero ha (by rw [dT_self]; exact (coords _ _ a ha).2.1)
    have zab : ∀ a ∈ C, ∀ b, a ≠ b → prodT C (dT a (dT b g)) (nodes i) = 0 := fun a ha b hab =>
      prodT_zero ha (by rw [dT_self, dT_ne hab]; exact (coords _ _ a ha).2.1)
    have own : (fun j : Fin N × JT d => jetOf (prodT C g) (nodes j.1) j.2)
        = Pi.single (M := fun _ => ℝ) (i, (.inl () : JT d)) 1
          + ∑ a ∈ C, (-(1 / 2) : ℝ) • Pi.single (M := fun _ => ℝ)
              (i, (.inr (.inr ⟨(a, a), le_rfl⟩) : JT d)) 1 := by
      funext ⟨j, τ⟩
      rw [Pi.add_apply, Finset.sum_apply]
      by_cases hj : j = i
      swap
      · rw [hoff j hj, Pi.single_eq_of_ne (by simp [hj]), zero_add]
        exact (Finset.sum_eq_zero fun a _ => by
          rw [Pi.smul_apply, Pi.single_eq_of_ne (by simp [hj]), smul_zero]).symm
      subst hj
      rcases τ with u | b | p
      · rw [Finset.sum_eq_zero, add_zero, Pi.single_eq_same]
        · exact one g fun c hc => (coords _ _ c hc).1
        · intro a _
          rw [Pi.smul_apply, Pi.single_eq_of_ne (by simp), smul_zero]
      · rw [Finset.sum_eq_zero, add_zero, Pi.single_eq_of_ne (by simp), jet_d1]
        · split_ifs with h
          exacts [z1 b h, rfl]
        · intro a _
          rw [Pi.smul_apply, Pi.single_eq_of_ne (by simp), smul_zero]
      · rw [Pi.single_eq_of_ne (by simp), zero_add, jet_d2]
        by_cases hp : p.1.1 = p.1.2 ∧ p.1.1 ∈ C
        · obtain ⟨he, hm⟩ := hp
          rw [ite_eq_left (he ▸ hm), ite_eq_left hm, Finset.sum_eq_single p.1.1]
          · have e : (⟨(p.1.1, p.1.1), le_rfl⟩ : {p : Fin d × Fin d // p.1 ≤ p.2}) = p :=
              Subtype.ext (Prod.ext rfl he)
            rw [Pi.smul_apply, e, Pi.single_eq_same, smul_eq_mul, mul_one, prodT,
              ← Finset.mul_prod_erase C _ hm, ← he, dT_self, dT_self,
              (coords _ _ _ hm).2.2, Finset.prod_eq_one, mul_one]
            intro c hc
            rw [dT_ne (Finset.ne_of_mem_erase hc), dT_ne (Finset.ne_of_mem_erase hc)]
            exact (coords _ _ c (Finset.mem_of_mem_erase hc)).1
          · intro a _ ha
            rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
            intro h
            simp only [Prod.mk.injEq, Sum.inr.injEq, true_and] at h
            exact ha (congrArg (fun q => q.1.1) h).symm
          · exact fun h => absurd hm h
        · rw [Finset.sum_eq_zero]
          · split_ifs with h2 h1
            · have hne : p.1.1 ≠ p.1.2 := fun e => hp ⟨e, h1⟩
              exact zab _ h1 _ hne
            · rfl
            · rfl
          · intro a ha
            rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
            intro h
            simp only [Prod.mk.injEq, Sum.inr.injEq, true_and] at h
            exact hp ⟨by rw [h], by rw [h]; exact ha⟩
    have e : Pi.single (M := fun _ => ℝ) (i, (.inl () : JT d)) 1
        = (fun j : Fin N × JT d => jetOf (prodT C g) (nodes j.1) j.2)
          - ∑ a ∈ C, (-(1 / 2) : ℝ) • Pi.single (M := fun _ => ℝ)
              (i, (.inr (.inr ⟨(a, a), le_rfl⟩) : JT d)) 1 := by
      rw [own, add_sub_cancel_right]
    rw [e]
    exact R.sub_mem (mem C g hCc) (R.sum_mem fun a _ => R.smul_mem _ (hdd i _ rfl))
  -- all basis vectors
  have all : ∀ j : Fin N × JT d, Pi.single (M := fun _ => ℝ) j 1 ∈ R := by
    rintro ⟨i, u | a | q⟩
    · exact hv i
    · exact hd1 i a
    · by_cases h : q.1.1 = q.1.2
      · exact hdd i q h
      · exact hd2 i q h
  intro b
  have hb : b ∈ R := by
    rw [pi_eq_sum_univ' b]
    exact R.sum_mem fun j _ => R.smul_mem _ (all j)
  exact hb

end SGF.Interp

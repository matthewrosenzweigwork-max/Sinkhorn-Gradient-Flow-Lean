module
public import SinkhornGradientFlow.Independent.CubatureSetup

/-!
# Integer certificates for Lemmas 5.6 and 5.7

All identities needed at the `2^d` sign nodes are finite integer identities. `checkNode` evaluates
them for one node; the data for the individual lemmas are checked by `decide`.
-/

@[expose] public section
open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Trig

/-- one frequency: coordinates `m`, the sine coefficient `b` of `P₀`, the cosine coefficient `a`
of `P₁` and the sine coefficients `r` of the corrections -/
structure Row where
  m : List ℤ
  b : ℤ
  a : ℤ
  r : List ℤ

/-- the data of a certificate -/
structure Cert where
  rows : List Row
  /-- number of corrections -/
  nR : ℕ
  /-- common denominator of the displacements -/
  D : ℕ
  /-- common denominator of the multipliers -/
  Δ : ℤ
  /-- bound for `|⟨m, D τ⟩|` -/
  L : ℕ
  /-- `D τ` at a node -/
  T : List ℕ → List ℤ
  α : ℕ → ℕ → ℤ
  β : ℕ → ℕ → ℤ
  γ : ℕ → ℕ → ℕ → ℤ
  /-- the diagonal part of the leading Hessian -/
  diag : ℤ
  /-- the remaining squares `w (e · y)²` of the leading Hessian at a node -/
  squares : List ℕ → List (ℤ × List ℤ)

def dot (l : List ℤ) (l' : List ℤ) : ℤ := (List.zipWith (· * ·) l l').sum

def Row.at (R : Row) (j : ℕ) : ℤ := R.m.getD j 0

def sig (R : Row) (ε : List ℕ) : ℤ := if dot R.m (ε.map Int.ofNat) % 2 = 0 then 1 else -1

def lsum (l : List Row) (f : Row → ℤ) : ℤ := (l.map f).sum

def nsum (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

def allNodes : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 => (allNodes d).flatMap fun l => [0 :: l, 1 :: l]

/-- the correction table `g_b` at `t = 0` -/
def gtab (c : Cert) (ε : List ℕ) (j b : ℕ) : ℤ :=
  lsum c.rows fun R => sig R ε * R.r.getD b 0 * R.at j

def checkSpan (c : Cert) (ε : List ℕ) (j n : ℕ) : Bool :=
  let N := fun R : Row => dot R.m (c.T ε)
  let cls := c.rows.filter fun R => (N R).natAbs == n
  let g := (List.range c.nR).map (gtab c ε j)
  (c.Δ * lsum cls (fun R => sig R ε * R.b * R.at j)
      == nsum c.nR fun b => c.α b n * g.getD b 0)
  && (c.Δ * lsum cls (fun R => (N R).sign * (sig R ε * R.a * R.at j))
      == nsum c.nR fun b => c.β b n * g.getD b 0)
  && (List.range c.nR).all fun b' =>
    c.Δ * lsum cls (fun R => sig R ε * R.r.getD b' 0 * R.at j)
      == nsum c.nR fun b => c.γ b b' n * g.getD b 0

def checkHess (c : Cert) (ε : List ℕ) (i j : ℕ) : Bool :=
  lsum c.rows (fun R => sig R ε * (R.b * dot R.m (c.T ε) + c.D * R.a) * (R.at i * R.at j))
    == (if i = j then c.diag else 0)
      + ((c.squares ε).map fun q => q.1 * (q.2.getD i 0 * q.2.getD j 0)).sum

def checkNode (d : ℕ) (c : Cert) (ε : List ℕ) : Bool :=
  ((List.range d).all fun j => lsum c.rows (fun R => sig R ε * R.b * R.at j) == 0)
  && (c.rows.all fun R => R.m.length == d)
  && (c.rows.all fun R => decide ((dot R.m (c.T ε)).natAbs < c.L))
  && ((c.squares ε).all fun q => decide (0 ≤ q.1))
  && ((List.range d).all fun i => (List.range d).all fun j => checkHess c ε i j)
  && ((List.range d).all fun j => (List.range c.L).all fun n => checkSpan c ε j n)

lemma ofFn_mem_allNodes {d : ℕ} (ε : Fin d → Fin 2) :
    (List.ofFn fun i => (ε i : ℕ)) ∈ allNodes d := by
  induction d with
  | zero => simp [allNodes]
  | succ d ih =>
    rw [List.ofFn_succ, allNodes, List.mem_flatMap]
    refine ⟨_, ih fun i => ε i.succ, ?_⟩
    have h := (ε 0).isLt
    rcases Nat.lt_or_ge (ε 0 : ℕ) 1 with h0 | h0
    · rw [show (ε 0 : ℕ) = 0 by omega]; simp
    · rw [show (ε 0 : ℕ) = 1 by omega]; simp

lemma dot_ofFn (l : List ℤ) {d : ℕ} (f : Fin d → ℤ) :
    dot l (List.ofFn f) = ∑ i : Fin d, l.getD i 0 * f i := by
  induction d generalizing l with
  | zero => simp [dot]
  | succ d ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases l with
    | nil => simp [dot]
    | cons a l =>
      have h := ih l fun i => f i.succ
      simp only [dot] at h ⊢
      rw [List.zipWith_cons_cons, List.sum_cons, h]
      simp

lemma dot_eq_sum {d : ℕ} (l l' : List ℤ) (hl : l.length = d) :
    dot l l' = ∑ i : Fin d, l.getD i 0 * l'.getD i 0 := by
  induction d generalizing l l' with
  | zero => rw [List.length_eq_zero_iff.1 hl]; simp [dot]
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      rw [Fin.sum_univ_succ]
      cases l' with
      | nil => simp [dot]
      | cons a' l' =>
        have := ih l l' (by simpa using hl)
        simp only [dot] at this ⊢
        rw [List.zipWith_cons_cons, List.sum_cons, this]
        simp

lemma lsum_eq (l : List Row) (f : Row → ℤ) : lsum l f = ∑ k : Fin l.length, f l[k] := by
  rw [lsum, ← Fin.sum_univ_fun_getElem]
  rfl

lemma nsum_eq (n : ℕ) (f : ℕ → ℤ) : nsum n f = ∑ b : Fin n, f b := by
  rw [nsum, Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

lemma lsum_filter_eq (l : List Row) (p : Row → Bool) (f : Row → ℤ) :
    lsum (l.filter p) f = ∑ k : Fin l.length, if p l[k] then f l[k] else 0 := by
  rw [← lsum_eq l fun R => if p R then f R else 0, lsum, lsum]
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

/-- regrouping a sum by the value of `n = |N k|` -/
lemma sum_by_natAbs {K L : ℕ} (N : Fin K → ℤ) (hN : ∀ k, (N k).natAbs < L) (w : Fin K → ℝ)
    (F : ℕ → ℝ) :
    ∑ k, w k * F (N k).natAbs = ∑ n : Fin L, (∑ k, if (N k).natAbs == n then w k else 0) * F n := by
  have h : ∀ k, w k * F (N k).natAbs
      = ∑ n : Fin L, (if (N k).natAbs == n then w k else 0) * F n := by
    intro k
    rw [Finset.sum_eq_single (⟨(N k).natAbs, hN k⟩ : Fin L)]
    · simp
    · intro n _ hn
      have : (N k).natAbs ≠ (n : ℕ) := fun h => hn (Fin.ext h.symm)
      simp [this]
    · simp
  simp_rw [h, Finset.sum_mul]
  exact Finset.sum_comm

lemma sum_cos_regroup {K L : ℕ} (N : Fin K → ℤ) (hN : ∀ k, (N k).natAbs < L) (w : Fin K → ℝ) (x : ℝ) :
    ∑ k, w k * cos (N k * x)
      = ∑ n : Fin L, (∑ k, if (N k).natAbs == n then w k else 0) * cos (n * x) := by
  rw [← sum_by_natAbs N hN w fun n => cos (n * x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.cast_natAbs]
  rcases abs_cases (N k) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  rw [Int.cast_neg, neg_mul, cos_neg]

lemma sum_sin_regroup {K L : ℕ} (N : Fin K → ℤ) (hN : ∀ k, (N k).natAbs < L) (w : Fin K → ℝ) (x : ℝ) :
    ∑ k, w k * sin (N k * x)
      = ∑ n : Fin L, (∑ k, if (N k).natAbs == n then (N k).sign * w k else 0) * sin (n * x) := by
  rw [← sum_by_natAbs N hN (fun k => (N k).sign * w k) fun n => sin (n * x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (N k) 0 with h | h | h
  · have e : (((N k).natAbs : ℕ) : ℝ) = -(N k : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_neg h, Int.cast_neg]
    rw [Int.sign_eq_neg_one_of_neg h, e, neg_mul, sin_neg]; push_cast; ring
  · simp [h]
  · have e : (((N k).natAbs : ℕ) : ℝ) = (N k : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_pos h]
    rw [Int.sign_eq_one_of_pos h, e]; push_cast; ring

/-- the lemma from a certificate -/
theorem latticeCubature_of_cert (d : ℕ) (c : Cert) (hD : 0 < c.D) (hΔ : 0 < c.Δ) (hdiag : 0 < c.diag)
    (hcheck : ∀ ε ∈ allNodes d, checkNode d c ε = true)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (M n₀ : ℝ)
    (hn : ∀ R ∈ c.rows, ∑ i : Fin d, ∑ j : Fin d, (R.at i : ℝ) * G i j * R.at j ≤ n₀)
    (hgap : ∀ z : Fin d → ℤ, z ≠ 0 → M ≤ ∑ i, ∑ j, (2 * (z i : ℝ)) * G i j * (2 * z j)) :
    LatticeCubature d M n₀ False := by
  set K := c.rows.length with hK
  set m : Fin K → Fin d → ℤ := fun k i => c.rows[k].at i with hm
  set ℓ : (Fin d → Fin 2) → List ℕ := fun ε => List.ofFn fun i => (ε i : ℕ) with hℓ
  set t : (Fin d → Fin 2) → Fin d → ℝ := fun ε i => ((c.T (ℓ ε)).getD i 0 : ℤ) / c.D with ht
  set p0 : Fin K → ℝ × ℝ := fun k => (0, (c.rows[k].b : ℝ)) with hp0
  set p1 : Fin K → ℝ × ℝ := fun k => ((c.rows[k].a : ℝ), 0) with hp1
  set R : Fin c.nR → Fin K → ℝ × ℝ := fun b k => (0, (c.rows[k].r.getD b 0 : ℝ)) with hR
  set N : Fin K → (Fin d → Fin 2) → ℤ := fun k ε => dot c.rows[k].m (c.T (ℓ ε)) with hNdef
  have hDr : (c.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hΔr : (c.Δ : ℝ) ≠ 0 := by exact_mod_cast hΔ.ne'
  -- the certificate at a node
  have hc : ∀ ε, checkNode d c (ℓ ε) = true := fun ε => hcheck _ (ofFn_mem_allNodes ε)
  simp only [checkNode, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    beq_iff_eq] at hc
  have hmem : ∀ k : Fin K, c.rows[k] ∈ c.rows := fun k => List.getElem_mem _
  have hlen : ∀ k : Fin K, c.rows[k].m.length = d := fun k =>
    (hc fun _ => 0).1.1.1.1.2 _ (hmem k)
  have hsig : ∀ k ε, sgn (m k) ε = (sig c.rows[k] (ℓ ε) : ℝ) := by
    intro k ε
    have e : dot c.rows[k].m ((ℓ ε).map Int.ofNat) = ∑ i, m k i * ((ε i : ℕ) : ℤ) := by
      rw [dot_eq_sum _ _ (hlen k)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp [hℓ]
    rw [sgn_eq, sig, e]
    split_ifs with h
    · rw [Even.neg_one_zpow (Int.even_iff.2 h), Int.cast_one]
    · rw [Odd.neg_one_zpow (Int.odd_iff.2 (by omega)), Int.cast_neg, Int.cast_one]
  have hφ : ∀ k ε, ∑ i, (m k i : ℝ) * t ε i = (N k ε : ℝ) / c.D := by
    intro k ε
    have e : N k ε = ∑ i : Fin d, m k i * (c.T (ℓ ε)).getD i 0 := dot_eq_sum _ _ (hlen k)
    rw [e]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [ht]; ring
  have hNL : ∀ ε k, (N k ε).natAbs < c.L := fun ε k => (hc ε).1.1.1.2 _ (hmem k)
  -- the three class sums
  set Cw : (Fin d → Fin 2) → Fin d → ℕ → ℤ := fun ε j n =>
    lsum (c.rows.filter fun R => (dot R.m (c.T (ℓ ε))).natAbs == n)
      (fun R => sig R (ℓ ε) * R.b * R.at j) with hCw
  set Sw : (Fin d → Fin 2) → Fin d → ℕ → ℤ := fun ε j n =>
    lsum (c.rows.filter fun R => (dot R.m (c.T (ℓ ε))).natAbs == n)
      (fun R => (dot R.m (c.T (ℓ ε))).sign * (sig R (ℓ ε) * R.a * R.at j)) with hSw
  set CR : (Fin d → Fin 2) → Fin d → ℕ → ℕ → ℤ := fun ε j b n =>
    lsum (c.rows.filter fun R => (dot R.m (c.T (ℓ ε))).natAbs == n)
      (fun R => sig R (ℓ ε) * R.r.getD b 0 * R.at j) with hCR
  set g : (Fin d → Fin 2) → Fin d → Fin c.nR → ℤ := fun ε j b => gtab c (ℓ ε) j b with hg
  have hspan : ∀ ε (j : Fin d) (n : Fin c.L),
      c.Δ * Cw ε j n = ∑ b : Fin c.nR, c.α b n * g ε j b ∧
      c.Δ * Sw ε j n = ∑ b : Fin c.nR, c.β b n * g ε j b ∧
      ∀ b' : Fin c.nR, c.Δ * CR ε j b' n = ∑ b : Fin c.nR, c.γ b b' n * g ε j b := by
    intro ε j n
    have h := (hc ε).2 j j.2 n n.2
    simp only [checkSpan, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have hget : ∀ b : Fin c.nR, ((List.range c.nR).map (gtab c (ℓ ε) j)).getD b 0 = g ε j b := by
      intro b
      simp [hg, List.getD_eq_getElem?_getD]
    have hsum : ∀ f : ℕ → ℤ, (nsum c.nR fun b => f b * ((List.range c.nR).map (gtab c (ℓ ε) j)).getD b 0)
        = ∑ b : Fin c.nR, f b * g ε j b := fun f => by
      rw [nsum_eq]
      exact Finset.sum_congr rfl fun b _ => by rw [hget]
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨h1.trans (hsum fun b => c.α b n), h2.trans (hsum fun b => c.β b n),
      fun b' => (h3 b' b'.2).trans (hsum fun b => c.γ b b' n)⟩
  -- the jets
  set χ : Fin K → (Fin d → Fin 2) → ℝ := fun k ε => sgn (m k) ε with hχ
  set φ : Fin K → (Fin d → Fin 2) → ℝ := fun k ε => ∑ i, (m k i : ℝ) * t ε i with hφdef
  set u : Fin K → Fin d → ℝ := fun k i => (m k i : ℝ) with hu
  have hsnd : ∀ (s : ℝ) (p : Fin K → ℝ × ℝ) ε j, (jet χ φ u 0 s p ε).2 j
      = ∑ k, (χ k ε * (-(p k).1 * sin (s * φ k ε) + (p k).2 * cos (s * φ k ε))) * (m k j : ℝ) := by
    intro s p ε j
    simp [jet, Finset.sum_apply, hu]
  have hfst : ∀ (s : ℝ) (p : Fin K → ℝ × ℝ) ε, (jet χ φ u 0 s p ε).1 = 0 := by
    intro s p ε
    simp [jet]
  have hφ' : ∀ (s : ℝ) k ε, s * φ k ε = (N k ε : ℝ) * (s / c.D) := by
    intro s k ε
    rw [hφdef]
    simp only [hφ]
    ring
  have hcast : ∀ (ε : Fin d → Fin 2) (n : ℕ) (f : Row → ℤ) (w : Fin K → ℝ),
      (∀ k : Fin K, w k = (f c.rows[k] : ℝ)) →
      (∑ k, if (N k ε).natAbs == n then w k else 0)
        = (lsum (c.rows.filter fun R => (dot R.m (c.T (ℓ ε))).natAbs == n) f : ℝ) := by
    intro ε n f w hw
    rw [lsum_filter_eq, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_ite, Int.cast_zero, hw k]
  have hgjet : ∀ b : Fin c.nR, ∀ ε j, (jet χ φ u 0 0 (R b) ε).2 j = (g ε j b : ℝ) := by
    intro b ε j
    rw [hsnd, hg]
    simp only [gtab, lsum_eq, Int.cast_sum, zero_mul, sin_zero, cos_zero, mul_zero, mul_one, hR,
      neg_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hχ]
    rw [hsig]
    simp only [hm]
    push_cast
    ring
  -- the combination
  have hcomb : ∀ (s x : ℝ) (p : Fin K → ℝ × ℝ) (μ : Fin c.nR → ℝ),
      (∀ ε j, (jet χ φ u 0 s p ε).2 j = ∑ b, μ b * (g ε j b : ℝ)) →
      jet χ φ u 0 s p ∈ Submodule.span ℝ (range fun b => jet χ φ u 0 0 (R b)) := by
    intro s x p μ h
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨μ, ?_⟩
    funext ε
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [Prod.fst_sum, Finset.sum_apply, hfst]
    · rw [h]
      simp only [Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, hgjet]
  have hreg : ∀ (x : ℝ) (μ : Fin c.nR → ℕ → ℤ) (W : (Fin d → Fin 2) → Fin d → ℕ → ℤ) (h : ℕ → ℝ → ℝ),
      (∀ ε j (n : Fin c.L), c.Δ * W ε j n = ∑ b : Fin c.nR, μ b n * g ε j b) →
      ∀ ε j, ∑ n : Fin c.L, (W ε j n : ℝ) * h n x
        = ∑ b : Fin c.nR, (∑ n : Fin c.L, (μ b n : ℝ) / c.Δ * h n x) * (g ε j b : ℝ) := by
    intro x μ W h hW ε j
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : (W ε j n : ℝ) = ∑ b : Fin c.nR, (μ b n : ℝ) / c.Δ * (g ε j b : ℝ) := by
      have h' : (c.Δ : ℝ) * W ε j n = ∑ b : Fin c.nR, (μ b n : ℝ) * g ε j b := by
        exact_mod_cast hW ε j n
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← h']
      field_simp
    rw [e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine latticeCubature_of_data (κ := Fin K) (β := Fin c.nR) hG M n₀ m (fun k => hn _ (hmem k)) hgap
    t p0 p1 R ?_ ?_ ?_ ?_ ?_ ?_
  · funext ε
    refine Prod.ext (hfst 0 p0 ε) (funext fun j => ?_)
    show (jet χ φ u 0 0 p0 ε).2 j = 0
    rw [hsnd]
    have h := (hc ε).1.1.1.1.1 j j.2
    rw [lsum_eq] at h
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_sum, Int.cast_zero] at h'
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h'
    simp only [hp0, hχ, zero_mul, sin_zero, cos_zero, mul_zero, mul_one, neg_zero, zero_add]
    rw [hsig]
    simp only [hm]
    push_cast; ring
  · funext ε
    refine Prod.ext (hfst 0 p1 ε) (funext fun j => ?_)
    show (jet χ φ u 0 0 p1 ε).2 j = 0
    rw [hsnd]
    exact Finset.sum_eq_zero fun k _ => by simp [hp1]
  · intro ε y
    exact Finset.sum_eq_zero fun k _ => by simp [hp0]
  · have hDp : (0 : ℝ) < c.D := by exact_mod_cast hD
    refine ⟨(c.diag : ℝ) / c.D, div_pos (by exact_mod_cast hdiag) hDp, fun ε y => ?_⟩
    have hH : ∀ i j : Fin d, (∑ k : Fin K, (sig c.rows[k] (ℓ ε) : ℝ)
          * ((c.rows[k].b : ℝ) * N k ε + c.D * c.rows[k].a) * ((m k i : ℝ) * m k j))
        = (if i = j then (c.diag : ℝ) else 0)
          + (((c.squares (ℓ ε)).map fun q => q.1 * (q.2.getD i 0 * q.2.getD j 0)).sum : ℤ) := by
      intro i j
      have h := (hc ε).1.2 i i.2 j j.2
      rw [checkHess, beq_iff_eq, lsum_eq] at h
      have h' := congrArg (fun z : ℤ => (z : ℝ)) h
      simp only [Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_zero] at h'
      simp only [Fin.val_inj] at h'
      rw [← h']
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      rfl
    have hsq : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
        ((((c.squares (ℓ ε)).map fun q => q.1 * (q.2.getD i 0 * q.2.getD j 0)).sum : ℤ) : ℝ)
          * (y i * y j) := by
      have hw : ∀ q ∈ c.squares (ℓ ε), 0 ≤ q.1 := (hc ε).1.1.2
      have gen : ∀ l : List (ℤ × List ℤ), (∀ q ∈ l, 0 ≤ q.1) → 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
          (((l.map fun q => q.1 * (q.2.getD i 0 * q.2.getD j 0)).sum : ℤ) : ℝ) * (y i * y j) := by
        intro l
        induction l with
        | nil => simp
        | cons q l ih =>
          intro h
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
          refine add_nonneg ?_ (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
          have e : ∑ i : Fin d, ∑ j : Fin d,
              (((q.1 * (q.2.getD i 0 * q.2.getD j 0) : ℤ)) : ℝ) * (y i * y j)
              = (q.1 : ℝ) * (∑ i : Fin d, (q.2.getD i 0 : ℝ) * y i) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast; ring
          rw [e]
          exact mul_nonneg (by exact_mod_cast h q List.mem_cons_self) (sq_nonneg _)
      exact gen _ hw
    have key : ∑ k, χ k ε * ((p0 k).2 * φ k ε + (p1 k).1) * (∑ i, (m k i : ℝ) * y i) ^ 2
        = (∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin K, (sig c.rows[k] (ℓ ε) : ℝ)
            * ((c.rows[k].b : ℝ) * N k ε + c.D * c.rows[k].a) * ((m k i : ℝ) * m k j))
              * (y i * y j)) / c.D := by
      have e : ∀ k : Fin K, χ k ε * ((p0 k).2 * φ k ε + (p1 k).1) * (∑ i, (m k i : ℝ) * y i) ^ 2
          = (∑ i : Fin d, ∑ j : Fin d, (sig c.rows[k] (ℓ ε) : ℝ)
            * ((c.rows[k].b : ℝ) * N k ε + c.D * c.rows[k].a) * ((m k i : ℝ) * m k j)
              * (y i * y j)) / c.D := by
        intro k
        have e1 : φ k ε = (N k ε : ℝ) / c.D := hφ k ε
        have e2 : χ k ε = (sig c.rows[k] (ℓ ε) : ℝ) := hsig k ε
        have e3 : ∑ i : Fin d, ∑ j : Fin d, (sig c.rows[k] (ℓ ε) : ℝ)
            * ((c.rows[k].b : ℝ) * N k ε + c.D * c.rows[k].a) * ((m k i : ℝ) * m k j) * (y i * y j)
            = (sig c.rows[k] (ℓ ε) : ℝ) * ((c.rows[k].b : ℝ) * N k ε + c.D * c.rows[k].a)
              * (∑ i, (m k i : ℝ) * y i) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e3, e1, e2, hp0, hp1]
        field_simp
      rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    rw [key, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hDp.le
    simp_rw [hH, add_mul, Finset.sum_add_distrib]
    have hdiagsum : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (c.diag : ℝ) else 0) * (y i * y j)
        = c.diag * ∑ i, y i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ite_mul, sq]
    rw [hdiagsum]
    linarith
  · intro s
    refine hcomb s (s / c.D) _ (fun b => (∑ n : Fin c.L, (c.α b n : ℝ) / c.Δ * cos (n * (s / c.D)))
      - s * ∑ n : Fin c.L, (c.β b n : ℝ) / c.Δ * sin (n * (s / c.D))) fun ε j => ?_
    have h1 := hreg (s / c.D) (fun b n => c.α b n) Cw (fun n x => cos (n * x))
      (fun ε j n => (hspan ε j n).1) ε j
    have h2 := hreg (s / c.D) (fun b n => c.β b n) Sw (fun n x => sin (n * x))
      (fun ε j n => (hspan ε j n).2.1) ε j
    have e : (jet χ φ u 0 s (p0 + s • p1) ε).2 j
        = ∑ n : Fin c.L, (Cw ε j n : ℝ) * cos (n * (s / c.D))
          - s * ∑ n : Fin c.L, (Sw ε j n : ℝ) * sin (n * (s / c.D)) := by
      rw [hsnd]
      have a1 := sum_cos_regroup (L := c.L) (fun k => N k ε) (hNL ε)
        (fun k => χ k ε * (c.rows[k].b : ℝ) * (m k j : ℝ)) (s / c.D)
      have a2 := sum_sin_regroup (L := c.L) (fun k => N k ε) (hNL ε)
        (fun k => χ k ε * (c.rows[k].a : ℝ) * (m k j : ℝ)) (s / c.D)
      have b1 : ∀ n : Fin c.L, (∑ k, if (N k ε).natAbs == n then
          χ k ε * (c.rows[k].b : ℝ) * (m k j : ℝ) else 0) = (Cw ε j n : ℝ) := fun n =>
        hcast ε n _ _ fun k => by simp only [hχ]; rw [hsig]; simp only [hm]; push_cast; ring
      have b2 : ∀ n : Fin c.L, (∑ k, if (N k ε).natAbs == n then
          (N k ε).sign * (χ k ε * (c.rows[k].a : ℝ) * (m k j : ℝ)) else 0) = (Sw ε j n : ℝ) :=
        fun n => hcast ε n _ _ fun k => by
          simp only [hχ]; rw [hsig]; simp only [hm, hNdef]; push_cast; ring
      simp only [b1] at a1
      simp only [b2] at a2
      rw [← a1, ← a2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hφ']
      simp only [hp0, hp1, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, zero_add]
      ring
    rw [e, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro s b'
    refine hcomb s (s / c.D) _ (fun b => ∑ n : Fin c.L, (c.γ b b' n : ℝ) / c.Δ * cos (n * (s / c.D)))
      fun ε j => ?_
    have h1 := hreg (s / c.D) (fun b n => c.γ b b' n) (fun ε j n => CR ε j b' n)
      (fun n x => cos (n * x)) (fun ε j n => (hspan ε j n).2.2 b') ε j
    rw [← h1, hsnd]
    have a1 := sum_cos_regroup (L := c.L) (fun k => N k ε) (hNL ε)
      (fun k => χ k ε * (c.rows[k].r.getD b' 0 : ℝ) * (m k j : ℝ)) (s / c.D)
    have b1 : ∀ n : Fin c.L, (∑ k, if (N k ε).natAbs == n then
        χ k ε * (c.rows[k].r.getD b' 0 : ℝ) * (m k j : ℝ) else 0) = (CR ε j b' n : ℝ) := fun n =>
      hcast ε n _ _ fun k => by simp only [hχ]; rw [hsig]; simp only [hm]; push_cast; ring
    simp only [b1] at a1
    rw [← a1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hφ']
    simp only [hR]
    ring

end SGF.Trig

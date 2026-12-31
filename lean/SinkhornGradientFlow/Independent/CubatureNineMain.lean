module
public import SinkhornGradientFlow.Independent.CubatureNine

/-! # Lemma 5.8 (`lem:nine`, manuscript line 7000): value, gradient and Hessian tables, assembly -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace SGF.Nine
open SGF.Trig

def alpha (e : ℕ) : ℝ := 1 / (10 * ((e : ℝ) + 1))

def p0 (e : ℕ) : Idx e → ℝ × ℝ :=
  Sum.elim (fun r => (0, ((rows[r].b0 : ℝ) + alpha e * rows[r].b1) / 160)) fun _ => (0, alpha e / 16)

def p1 (e : ℕ) : Idx e → ℝ × ℝ :=
  Sum.elim (fun r => (((rows[r].a0 : ℝ) + alpha e * rows[r].a1) / 160, 0)) fun _ => 0

def oddI (e : ℕ) : Idx e → Prop := Sum.elim (fun r => odd rows[r]) fun _ => True

def corr (e : ℕ) (b : K0) : Idx e → ℝ × ℝ :=
  Pi.single (.inl b) (if odd rows[b] then (0, 1) else (1, 0))

def phi (e : ℕ) (κ : Idx e) (c : Cls) : ℝ := ⟪ivec (freqN e κ), tauE e c⟫

def uvec (e : ℕ) (κ : Idx e) : Fin (9 + e) → ℝ := fun i => (freqN e κ i : ℝ)

/-! ### reversal of the three signs -/

lemma sgn1_flip (u : Fin 2) : sgn1 ((u + 1 : Fin 2) : ℕ) = -sgn1 (u : ℕ) := by
  revert u; decide

lemma sig_eq (c : Cls) (r : Row) :
    sig (cl c) r = sgn1 (c 0 : ℕ) ^ r.x * sgn1 (c 1 : ℕ) ^ r.y * sgn1 (c 2 : ℕ) ^ r.z := by
  have h : cl c = [(c 0 : ℕ), (c 1 : ℕ), (c 2 : ℕ)] := by
    simp [cl, List.ofFn_succ]
  simp only [sig, sgn1, h, List.getD_cons_zero, List.getD_cons_succ, pow_add, ← pow_mul, mul_comm]

lemma sig_flip (c : Cls) (r : Row) :
    sig (cl (flip c)) r = (-1) ^ (r.x + r.y + r.z) * sig (cl c) r := by
  simp only [sig_eq, flip, sgn1_flip]
  rw [neg_pow (sgn1 (c 0 : ℕ)), neg_pow (sgn1 (c 1 : ℕ)), neg_pow (sgn1 (c 2 : ℕ)), pow_add,
    pow_add]
  ring

lemma sig_flip_odd (c : Cls) {r : Row} (h : odd r) : sig (cl (flip c)) r = -sig (cl c) r := by
  rw [sig_flip, Odd.neg_one_pow (Nat.odd_iff.2 h), neg_one_mul]

lemma sig_flip_even (c : Cls) {r : Row} (h : ¬odd r) : sig (cl (flip c)) r = sig (cl c) r := by
  rw [sig_flip, Even.neg_one_pow (Nat.even_iff.2 (by unfold odd at h; omega)), one_mul]

lemma tau_flip (c : Cls) (i : ℕ) : tau (cl (flip c)) i = -tau (cl c) i := by
  have h : ∀ (c : Cls) (j : Fin 3), (cl c).getD j 0 = (c j : ℕ) := by
    intro c j
    fin_cases j <;> simp [cl]
  have h0 : ∀ c : Cls, (cl c).getD 0 0 = (c 0 : ℕ) := fun c => h c 0
  have h1 : ∀ c : Cls, (cl c).getD 1 0 = (c 1 : ℕ) := fun c => h c 1
  have h2 : ∀ c : Cls, (cl c).getD 2 0 = (c 2 : ℕ) := fun c => h c 2
  simp only [tau, h0, h1, h2, flip, sgn1_flip]
  split_ifs <;> ring

lemma chi_flip_odd (e : ℕ) (κ : Idx e) (c : Cls) (h : oddI e κ) :
    chi e κ (flip c) = -chi e κ c := by
  rcases κ with r | ⟨k, q, s⟩
  · simp only [chi]
    rw [sig_flip_odd c h, Int.cast_neg]
  · simp only [chi, flip, sgn1_flip, Int.cast_neg]

lemma chi_flip_even (e : ℕ) (κ : Idx e) (c : Cls) (h : ¬oddI e κ) :
    chi e κ (flip c) = chi e κ c := by
  rcases κ with r | ⟨k, q, s⟩
  · simp only [chi]
    rw [sig_flip_even c h]
  · exact absurd trivial h

lemma phi_flip (e : ℕ) (κ : Idx e) (c : Cls) : phi e κ (flip c) = -phi e κ c := by
  have h : tauE e (flip c) = -tauE e c := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [tauE, tau_flip]
    · simp [tauE]
  rw [phi, phi, h, inner_neg_right]

/-! ### jets -/

lemma jet_fst (e : ℕ) (t : ℝ) (p : Idx e → ℝ × ℝ) (c : Cls) :
    (jet (chi e) (phi e) (uvec e) 1 t p c).1
      = ∑ κ, chi e κ c * ((p κ).1 * cos (t * phi e κ c) + (p κ).2 * sin (t * phi e κ c)) := by
  simp [jet]

lemma jet_snd (e : ℕ) (t : ℝ) (p : Idx e → ℝ × ℝ) (c : Cls) (j : Fin (9 + e)) :
    (jet (chi e) (phi e) (uvec e) 1 t p c).2 j
      = ∑ κ, chi e κ c * (-(p κ).1 * sin (t * phi e κ c) + (p κ).2 * cos (t * phi e κ c))
        * (freqN e κ j : ℝ) := by
  simp [jet, Finset.sum_apply, uvec]

def Par (e : ℕ) (p : Idx e → ℝ × ℝ) : Prop :=
  ∀ κ, (oddI e κ → (p κ).1 = 0) ∧ (¬oddI e κ → (p κ).2 = 0)

def Sym (e : ℕ) (p : Idx e → ℝ × ℝ) : Prop := ∀ k q, p (.inr (k, q, 0)) = p (.inr (k, q, 1))

/-- the tables spanned by the corrections -/
def Good (e : ℕ) (J : Cls → ℝ × (Fin (9 + e) → ℝ)) : Prop :=
  (∀ c, (J (flip c)).1 = (J c).1) ∧ (∀ c, (J (flip c)).2 = -(J c).2) ∧
    ∀ c (k : Fin e), (J c).2 (Fin.natAdd 9 k) = 0

lemma good_jet (e : ℕ) (t : ℝ) (p : Idx e → ℝ × ℝ) (hp : Par e p) (hs : Sym e p) :
    Good e (jet (chi e) (phi e) (uvec e) 1 t p) := by
  refine ⟨fun c => ?_, fun c => funext fun j => ?_, fun c k => ?_⟩
  · rw [jet_fst, jet_fst]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [phi_flip, mul_neg, cos_neg, sin_neg]
    by_cases h : oddI e κ
    · rw [chi_flip_odd e κ c h, (hp κ).1 h]; ring
    · rw [chi_flip_even e κ c h, (hp κ).2 h]; ring
  · rw [Pi.neg_apply, jet_snd, jet_snd, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [phi_flip, mul_neg, cos_neg, sin_neg]
    by_cases h : oddI e κ
    · rw [chi_flip_odd e κ c h, (hp κ).1 h]; ring
    · rw [chi_flip_even e κ c h, (hp κ).2 h]; ring
  · rw [jet_snd, Fintype.sum_sum_type]
    have h1 : ∀ r : K0, freqN e (.inl r) (Fin.natAdd 9 k) = 0 := fun r => by simp [freqN]
    simp only [h1, Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun q _ => ?_
    rw [Fin.sum_univ_two]
    have hphi : phi e (.inr (k', q, 1)) c = phi e (.inr (k', q, 0)) c := by
      simp only [phi, inner_ivec]
      rw [freqN_inr, freqN_inr]
      simp [tauE]
    have hf : (freqN e (.inr (k', q, 1)) (Fin.natAdd 9 k) : ℝ)
        = -(freqN e (.inr (k', q, 0)) (Fin.natAdd 9 k) : ℝ) := by
      simp only [freqN, Fin.append_right]
      rcases eq_or_ne k k' with h | h
      · subst h; simp [two]
      · simp [h]
    rw [hphi, hf, hs k' q, show chi e (.inr (k', q, 1)) c = chi e (.inr (k', q, 0)) c from rfl]
    ring

/-! ### characters of the sign cube -/

def psiv (ψ c : Cls) : ℤ := sgn1 (c 0 : ℕ) ^ (ψ 0 : ℕ) * sgn1 (c 1 : ℕ) ^ (ψ 1 : ℕ)
  * sgn1 (c 2 : ℕ) ^ (ψ 2 : ℕ)

def parity (ψ : Cls) : ℕ := ((ψ 0 : ℕ) + (ψ 1 : ℕ) + (ψ 2 : ℕ)) % 2

lemma orth_even : ∀ c c' : Cls, ∑ ψ ∈ Finset.univ.filter (fun ψ => parity ψ = 0), psiv ψ c' * psiv ψ c
    = (if c' = c then 4 else 0) + (if c' = flip c then 4 else 0) := by decide +kernel

lemma orth_odd : ∀ c c' : Cls, ∑ ψ ∈ Finset.univ.filter (fun ψ => ¬parity ψ = 0), psiv ψ c' * psiv ψ c
    = (if c' = c then 4 else 0) - (if c' = flip c then 4 else 0) := by decide +kernel

lemma fourier_even (f : Cls → ℝ) (hf : ∀ c, f (flip c) = f c) (c : Cls) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ => parity ψ = 0), ((∑ c', f c' * psiv ψ c') / 8) * psiv ψ c
      = f c := by
  have h : ∑ ψ ∈ Finset.univ.filter (fun ψ => parity ψ = 0), ((∑ c', f c' * psiv ψ c') / 8) * psiv ψ c
      = (∑ c', f c' * ∑ ψ ∈ Finset.univ.filter (fun ψ => parity ψ = 0),
          ((psiv ψ c' * psiv ψ c : ℤ) : ℝ)) / 8 := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun ψ _ => by push_cast; ring
  rw [h]
  simp_rw [← Int.cast_sum, orth_even]
  push_cast
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, hf]
  ring

lemma fourier_odd (f : Cls → ℝ) (hf : ∀ c, f (flip c) = -f c) (c : Cls) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ => ¬parity ψ = 0), ((∑ c', f c' * psiv ψ c') / 8) * psiv ψ c
      = f c := by
  have h : ∑ ψ ∈ Finset.univ.filter (fun ψ => ¬parity ψ = 0), ((∑ c', f c' * psiv ψ c') / 8) * psiv ψ c
      = (∑ c', f c' * ∑ ψ ∈ Finset.univ.filter (fun ψ => ¬parity ψ = 0),
          ((psiv ψ c' * psiv ψ c : ℤ) : ℝ)) / 8 := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun ψ _ => by push_cast; ring
  rw [h]
  simp_rw [← Int.cast_sum, orth_odd]
  push_cast
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, hf]
  ring

lemma chi_row (e : ℕ) (r : K0) (ψ c : Cls) (hx : rows[r].x = (ψ 0 : ℕ)) (hy : rows[r].y = (ψ 1 : ℕ))
    (hz : rows[r].z = (ψ 2 : ℕ)) : chi e (.inl r) c = (psiv ψ c : ℝ) := by
  simp only [chi, sig_eq, psiv, hx, hy, hz]

lemma odd_row (r : K0) (ψ : Cls) (hx : rows[r].x = (ψ 0 : ℕ)) (hy : rows[r].y = (ψ 1 : ℕ))
    (hz : rows[r].z = (ψ 2 : ℕ)) : odd rows[r] ↔ ¬parity ψ = 0 := by
  unfold odd parity
  rw [hx, hy, hz]
  omega

lemma jet_corr (e : ℕ) (b : K0) (c : Cls) :
    jet (chi e) (phi e) (uvec e) 1 0 (corr e b) c
      = if odd rows[b] then (0, chi e (.inl b) c • uvec e (.inl b)) else (chi e (.inl b) c, 0) := by
  have h : ∀ κ : Idx e, κ ≠ .inl b → corr e b κ = 0 := fun κ hκ => by simp [corr, hκ]
  have h' : corr e b (.inl b) = if odd rows[b] then (0, 1) else (1, 0) := by simp [corr]
  simp only [jet, zero_mul, cos_zero, sin_zero, mul_one, mul_zero, add_zero, zero_add, one_mul]
  rw [Finset.sum_eq_single (Sum.inl b) (fun κ _ hκ => by simp [h κ hκ]) (by simp),
    Finset.sum_eq_single (Sum.inl b) (fun κ _ hκ => by simp [h κ hκ]) (by simp), h']
  split_ifs <;> simp

lemma zipWith_sum {β : Type*} (f : ℤ → β → ℤ) : ∀ (l : List ℤ) (R : List β), l.length = R.length →
    (List.zipWith f l R).sum = ∑ r : Fin R.length, f (l.getD r 0) R[r] := by
  intro l R
  induction R generalizing l with
  | nil => intro h; simp
  | cons a R ih =>
    intro h
    cases l with
    | nil => simp at h
    | cons x l =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih l (by simpa using h)]
      exact (Fin.sum_univ_succ (fun r : Fin (R.length + 1) =>
        f ((x :: l).getD r 0) ((a :: R)[r]))).symm

lemma cert_facts (ψ : Cls) (hψ : ¬parity ψ = 0) (j : Fin 9) :
    ∃ w : K0 → ℝ,
      (∀ j' : Fin 9, ∑ r, w r * (rows[r].at j' : ℝ) = if j' = j then 1 else 0) ∧
      ∀ r, w r ≠ 0 → rows[r].x = (ψ 0 : ℕ) ∧ rows[r].y = (ψ 1 : ℕ) ∧ rows[r].z = (ψ 2 : ℕ) := by
  have hcases : ∀ ψ : Cls, ¬parity ψ = 0 →
      (ψ 0 = 1 ∧ ψ 1 = 0 ∧ ψ 2 = 0) ∨ (ψ 0 = 0 ∧ ψ 1 = 1 ∧ ψ 2 = 0)
      ∨ (ψ 0 = 0 ∧ ψ 1 = 0 ∧ ψ 2 = 1) ∨ (ψ 0 = 1 ∧ ψ 1 = 1 ∧ ψ 2 = 1) := by
    decide +kernel
  have hc : checkCert (ψ 0) (ψ 1) (ψ 2) j = true := by
    have h := cert_ok j (List.mem_range.2 j.2)
    rcases hcases ψ hψ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c]
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
  simp only [checkCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, id] at hc
  obtain ⟨⟨hlen, hsum⟩, hch⟩ := hc
  set l := cert (ψ 0) (ψ 1) (ψ 2) j with hl
  have hD : (certD : ℝ) ≠ 0 := by
    have : certD ≠ 0 := by decide
    exact_mod_cast this
  refine ⟨fun r => (l.getD r 0 : ℝ) / certD, fun j' => ?_, fun r hr => ?_⟩
  · have h := hsum j' j'.2
    rw [zipWith_sum _ _ _ hlen] at h
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_sum, Int.cast_mul] at h'
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, h']
    simp only [Fin.val_inj]
    split_ifs <;> simp [hD]
  · have hr' : (r : ℕ) < (List.zipWith (fun c r => decide (c = 0 ∨ (r.x = (ψ 0 : ℕ) ∧ r.y = (ψ 1 : ℕ)
        ∧ r.z = (ψ 2 : ℕ)))) l rows).length := by
      simp [hlen]
    have h := hch _ (List.getElem_mem hr')
    rw [List.getElem_zipWith, decide_eq_true_eq] at h
    rcases h with h | h
    · refine absurd ?_ hr
      have e' : l.getD r 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        simpa using h
      simp only [e', Int.cast_zero, zero_div]
    · exact h

lemma good_mem_span (e : ℕ) (J : Cls → ℝ × (Fin (9 + e) → ℝ)) (hJ : Good e J) :
    J ∈ Submodule.span ℝ (range fun b => jet (chi e) (phi e) (uvec e) 1 0 (corr e b)) := by
  obtain ⟨h1, h2, h3⟩ := hJ
  set Φ := fun b => jet (chi e) (phi e) (uvec e) 1 0 (corr e b) with hΦ
  have heven : ∀ ψ : Cls, parity ψ = 0 → ∃ b : K0, rows[b].x = (ψ 0 : ℕ) ∧ rows[b].y = (ψ 1 : ℕ)
      ∧ rows[b].z = (ψ 2 : ℕ) := by
    intro ψ hψ
    obtain ⟨r, hr, h⟩ := even_ok (cl ψ) (ofFn_mem_allNodes ψ) (by simpa [cl, parity] using hψ)
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hr
    exact ⟨⟨b, hb⟩, by simpa [cl] using h⟩
  choose b0 hb0 using heven
  choose w hw hwc using cert_facts
  set f := fun (ψ : Cls) => (∑ c, (J c).1 * psiv ψ c) / 8 with hf
  set g := fun (ψ : Cls) (j : Fin 9) => (∑ c, (J c).2 (Fin.castAdd e j) * psiv ψ c) / 8 with hg
  -- values
  set V : Cls → ℝ × (Fin (9 + e) → ℝ) :=
    ∑ ψ ∈ (Finset.univ.filter fun ψ => parity ψ = 0).attach,
      f ψ.1 • Φ (b0 ψ.1 (Finset.mem_filter.1 ψ.2).2) with hV
  -- gradients
  set W : Cls → ℝ × (Fin (9 + e) → ℝ) :=
    ∑ ψ ∈ (Finset.univ.filter fun ψ => ¬parity ψ = 0).attach, ∑ j : Fin 9,
      g ψ.1 j • ∑ r, w ψ.1 (Finset.mem_filter.1 ψ.2).2 j r • Φ r with hW
  have hmemΦ : ∀ b, Φ b ∈ Submodule.span ℝ (range Φ) := fun b => Submodule.subset_span ⟨b, rfl⟩
  have hVm : V ∈ Submodule.span ℝ (range Φ) :=
    Submodule.sum_mem _ fun ψ _ => Submodule.smul_mem _ _ (hmemΦ _)
  have hWm : W ∈ Submodule.span ℝ (range Φ) :=
    Submodule.sum_mem _ fun ψ _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hmemΦ _))
  have hVc : ∀ c, V c = ((J c).1, 0) := by
    intro c
    have hterm : ∀ ψ : {ψ // ψ ∈ Finset.univ.filter fun ψ => parity ψ = 0},
        (f ψ.1 • Φ (b0 ψ.1 (Finset.mem_filter.1 ψ.2).2)) c = (f ψ.1 * psiv ψ.1 c, 0) := by
      intro ψ
      have hp := (Finset.mem_filter.1 ψ.2).2
      obtain ⟨a, b, d⟩ := hb0 ψ.1 hp
      rw [Pi.smul_apply, hΦ]
      simp only [jet_corr, if_neg (mt (odd_row _ _ a b d).1 (not_not_intro hp)), chi_row e _ _ c a b d,
        Prod.smul_mk, smul_eq_mul, smul_zero]
    rw [hV, Finset.sum_apply, Finset.sum_congr rfl fun ψ _ => hterm ψ]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      rw [Finset.sum_attach (Finset.univ.filter fun ψ => parity ψ = 0) fun ψ => f ψ * psiv ψ c]
      exact fourier_even (fun c => (J c).1) h1 c
    · simp [Prod.snd_sum]
  have hWc : ∀ c, W c = (0, (J c).2) := by
    intro c
    have hterm : ∀ (ψ : {ψ // ψ ∈ Finset.univ.filter fun ψ => ¬parity ψ = 0}) (j : Fin 9),
        (∑ r, w ψ.1 (Finset.mem_filter.1 ψ.2).2 j r • Φ r) c
          = (0, (psiv ψ.1 c : ℝ) • Pi.single (Fin.castAdd e j) 1) := by
      intro ψ j
      have hp := (Finset.mem_filter.1 ψ.2).2
      have hr : ∀ r, w ψ.1 hp j r • Φ r c
          = (0, ((psiv ψ.1 c : ℝ) * w ψ.1 hp j r) • uvec e (.inl r)) := by
        intro r
        rcases eq_or_ne (w ψ.1 hp j r) 0 with h0 | h0
        · simp [h0, Prod.ext_iff]
        obtain ⟨a, b, d⟩ := hwc ψ.1 hp j r h0
        rw [hΦ]
        simp only [jet_corr, if_pos ((odd_row _ _ a b d).2 hp), chi_row e _ _ c a b d, Prod.smul_mk,
          smul_zero, smul_smul, mul_comm]
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply]
      rw [Finset.sum_congr rfl fun r _ => hr r]
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      rw [Prod.snd_sum]
      simp only
      funext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have h := hw ψ.1 hp j i
        rw [show Pi.single (M := fun _ => ℝ) (Fin.castAdd e j) 1 (Fin.castAdd e i)
            = if i = j then 1 else 0 by
          rw [Pi.single_apply]; simp only [Fin.castAdd_inj], ← h]
        exact Finset.sum_congr rfl fun r _ => by simp [uvec, freqN]
      · have hne : Fin.natAdd 9 i ≠ Fin.castAdd e j := by
          intro h
          have := congrArg (fun x : Fin (9 + e) => (x : ℕ)) h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at this
          omega
        rw [Pi.single_eq_of_ne hne]
        exact Finset.sum_eq_zero fun r _ => by simp [uvec, freqN]
    have e1 : ∀ ψ : {ψ // ψ ∈ Finset.univ.filter fun ψ => ¬parity ψ = 0},
        (∑ j : Fin 9, g ψ.1 j • ∑ r, w ψ.1 (Finset.mem_filter.1 ψ.2).2 j r • Φ r) c
          = (0, ∑ j : Fin 9, (g ψ.1 j * psiv ψ.1 c) • Pi.single (Fin.castAdd e j) 1) := by
      intro ψ
      rw [Finset.sum_apply]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Pi.smul_apply, hterm, Prod.smul_mk]
        exact smul_zero _
      · rw [Prod.snd_sum]
        dsimp only
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, hterm, Prod.smul_mk, smul_smul]
    rw [hW, Finset.sum_apply, Finset.sum_congr rfl fun ψ _ => e1 ψ]
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    rw [Prod.snd_sum]
    simp only
    rw [Finset.sum_attach (Finset.univ.filter fun ψ => ¬parity ψ = 0) fun ψ =>
      ∑ j : Fin 9, (g ψ j * psiv ψ c) • Pi.single (M := fun _ => ℝ) (Fin.castAdd e j) 1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hcomp : ∀ j : Fin 9, ∑ ψ ∈ Finset.univ.filter (fun ψ => ¬parity ψ = 0), g ψ j * psiv ψ c
        = (J c).2 (Fin.castAdd e j) := fun j =>
      fourier_odd (fun c => (J c).2 (Fin.castAdd e j)) (fun c => by simp [h2]) c
    simp_rw [hcomp]
    funext i
    rw [Finset.sum_apply]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
      · simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne (fun h => hj (Fin.castAdd_injective _ _ h).symm),
          smul_zero]
    · rw [h3, Finset.sum_eq_zero]
      intro j _
      have hne : Fin.natAdd 9 i ≠ Fin.castAdd e j := by
        intro h
        have := congrArg (fun x : Fin (9 + e) => (x : ℕ)) h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
  have e : J = V + W := by
    funext c
    rw [Pi.add_apply, hVc, hWc]
    simp
  rw [e]
  exact add_mem hVm hWm

end SGF.Nine

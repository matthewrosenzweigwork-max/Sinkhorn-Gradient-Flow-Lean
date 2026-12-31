module
public import Mathlib

/-!
# Formal exponential and logarithm, and formal fixed points

Tools for the expansion of the potentials in the inverse coefficient (Lemma `ng:lem:expansion`, line 15502).
-/

@[expose] public section
open PowerSeries Finset
noncomputable section
namespace SGF.Fml

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### uniqueness for `F' = F f'` -/

lemma eq_zero_of_derivative {H g : R⟦X⟧} (h0 : constantCoeff H = 0) (h : d⁄dX H = H * g) :
    H = 0 := by
  have key : ∀ n, ∀ k ≤ n, coeff k H = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [Nat.le_zero.1 hk, coeff_zero_eq_constantCoeff_apply, h0]
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_ge k (n + 1) with h1 | h1
      · exact ih k (by omega)
      have e : k = n + 1 := by omega
      have c := congrArg (coeff n) h
      rw [coeff_derivative, coeff_mul] at c
      rw [Finset.sum_eq_zero (fun x hx => by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        rw [ih x.1 (by omega), zero_mul])] at c
      have u : IsUnit (algebraMap ℚ R (n + 1)) :=
        (isUnit_iff_ne_zero.2 (by positivity : (n + 1 : ℚ) ≠ 0)).map _
      rw [map_add, map_natCast, map_one] at u
      rw [e]
      exact u.mul_left_eq_zero.1 c
  ext n
  rw [key n n le_rfl, map_zero]

lemma eq_of_derivative {F G g : R⟦X⟧} (h0 : constantCoeff F = constantCoeff G)
    (hF : d⁄dX F = F * g) (hG : d⁄dX G = G * g) : F = G := by
  have h := eq_zero_of_derivative (H := F - G) (g := g) (by rw [map_sub, h0, sub_self])
    (by rw [map_sub, hF, hG, sub_mul])
  exact sub_eq_zero.1 h

lemma eq_of_derivative_eq {F G : R⟦X⟧} (h0 : constantCoeff F = constantCoeff G)
    (h : d⁄dX F = d⁄dX G) : F = G := by
  have h1 := eq_zero_of_derivative (H := F - G) (g := 0) (by rw [map_sub, h0, sub_self])
    (by rw [map_sub, h, sub_self, mul_zero])
  exact sub_eq_zero.1 h1

/-! ### `exp` and `log` -/

def expS (f : R⟦X⟧) : R⟦X⟧ := (PowerSeries.exp R).subst f
def logS (F : R⟦X⟧) : R⟦X⟧ := PowerSeries.logOf F

lemma constantCoeff_expS {f : R⟦X⟧} (hf : constantCoeff f = 0) : constantCoeff (expS f) = 1 := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have h : expS f - 1 = (PowerSeries.exp R - 1).subst f := by
    rw [expS, ← coe_substAlgHom hs, map_sub, map_one]
  have z : MvPowerSeries.constantCoeff ((PowerSeries.exp R - 1).subst f : R⟦X⟧) = 0 :=
    constantCoeff_subst_eq_zero (show MvPowerSeries.constantCoeff (f : R⟦X⟧) = 0 from hf) _
      (by simp [constantCoeff_exp])
  rw [← h, ← constantCoeff_eq, map_sub, map_one, sub_eq_zero] at z
  exact z

lemma derivative_expS {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    d⁄dX (expS f) = expS f * d⁄dX f := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  rw [expS, derivative_subst hs, derivative_exp]

lemma constantCoeff_logS {F : R⟦X⟧} (hF : constantCoeff F = 1) : constantCoeff (logS F) = 0 :=
  constantCoeff_logOf hF

lemma derivative_logS_mul {F : R⟦X⟧} (hF : constantCoeff F = 1) :
    d⁄dX (logS F) * F = d⁄dX F := by
  have hs : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' (by simp [hF])
  have h1 : (d⁄dX (PowerSeries.log R)).subst (F - 1) * F = 1 := by
    have h := congrArg (substAlgHom hs) (derivative_log_mul_one_add_X (A := R))
    rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hs, add_sub_cancel] at h
    exact h
  rw [logS, logOf_eq, derivative_subst hs, mul_right_comm, h1, one_mul, map_sub,
    Derivation.map_one_eq_zero, sub_zero]

lemma expS_logS {F : R⟦X⟧} (hF : constantCoeff F = 1) : expS (logS F) = F := by
  refine eq_of_derivative (g := d⁄dX (logS F)) ?_ (derivative_expS (constantCoeff_logS hF)) ?_
  · rw [constantCoeff_expS (constantCoeff_logS hF), hF]
  · rw [mul_comm, derivative_logS_mul hF]

lemma logS_eq_of {f F : R⟦X⟧} (hf : constantCoeff f = 0) (hF : constantCoeff F = 1)
    (h : d⁄dX F = F * d⁄dX f) : logS F = f := by
  refine eq_of_derivative_eq (by rw [constantCoeff_logS hF, hf]) ?_
  have h1 := derivative_logS_mul hF
  rw [h, mul_comm] at h1
  have u : IsUnit F := isUnit_iff_constantCoeff.2 (by rw [hF]; exact isUnit_one)
  exact u.mul_left_cancel h1

lemma logS_expS {f : R⟦X⟧} (hf : constantCoeff f = 0) : logS (expS f) = f :=
  logS_eq_of hf (constantCoeff_expS hf) (derivative_expS hf)

lemma expS_add {a b : R⟦X⟧} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    expS (a + b) = expS a * expS b := by
  have hab : constantCoeff (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  refine eq_of_derivative (g := d⁄dX (a + b)) ?_ (derivative_expS hab) ?_
  · rw [map_mul, constantCoeff_expS hab, constantCoeff_expS ha, constantCoeff_expS hb, one_mul]
  · rw [Derivation.leibniz, derivative_expS ha, derivative_expS hb, map_add]
    simp only [smul_eq_mul]
    ring

lemma logS_mul {F G : R⟦X⟧} (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    logS (F * G) = logS F + logS G := by
  have a := constantCoeff_logS hF
  have b := constantCoeff_logS hG
  conv_lhs => rw [← expS_logS hF, ← expS_logS hG, ← expS_add a b]
  exact logS_expS (by rw [map_add, a, b, add_zero])

lemma expS_zero : expS (0 : R⟦X⟧) = 1 := by
  refine eq_of_derivative (g := 0) ?_ ?_ (by simp)
  · rw [constantCoeff_expS (map_zero _), map_one]
  · rw [derivative_expS (map_zero _), map_zero]

/-- the inverse of a series with constant coefficient `1` -/
def invS (F : R⟦X⟧) : R⟦X⟧ := expS (-logS F)

lemma constantCoeff_invS {F : R⟦X⟧} (hF : constantCoeff F = 1) : constantCoeff (invS F) = 1 :=
  constantCoeff_expS (by rw [map_neg, constantCoeff_logS hF, neg_zero])

lemma mul_invS {F : R⟦X⟧} (hF : constantCoeff F = 1) : F * invS F = 1 := by
  have a := constantCoeff_logS hF
  conv_lhs => enter [1]; rw [← expS_logS hF]
  rw [invS, ← expS_add a (by rw [map_neg, a, neg_zero]), add_neg_cancel, expS_zero]

/-! ### naturality -/

variable {R' : Type*} [CommRing R'] [Algebra ℚ R']

lemma derivative_map (φ : R →+* R') (F : R⟦X⟧) :
    d⁄dX (PowerSeries.map φ F) = PowerSeries.map φ (d⁄dX F) := by
  ext n
  simp [coeff_derivative, coeff_map, map_mul, map_add]

lemma constantCoeff_map' (φ : R →+* R') (F : R⟦X⟧) :
    constantCoeff (PowerSeries.map φ F) = φ (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

lemma map_expS (φ : R →+* R') {f : R⟦X⟧} (hf : constantCoeff f = 0) :
    PowerSeries.map φ (expS f) = expS (PowerSeries.map φ f) := by
  have hf' : constantCoeff (PowerSeries.map φ f) = 0 := by rw [constantCoeff_map', hf, map_zero]
  refine eq_of_derivative (g := d⁄dX (PowerSeries.map φ f)) ?_ ?_ (derivative_expS hf')
  · rw [constantCoeff_map', constantCoeff_expS hf, constantCoeff_expS hf', map_one]
  · rw [derivative_map, derivative_map, derivative_expS hf, map_mul]

lemma map_logS (φ : R →+* R') {F : R⟦X⟧} (hF : constantCoeff F = 1) :
    PowerSeries.map φ (logS F) = logS (PowerSeries.map φ F) := by
  refine (logS_eq_of ?_ ?_ ?_).symm
  · rw [constantCoeff_map', constantCoeff_logS hF, map_zero]
  · rw [constantCoeff_map', hF, map_one]
  · rw [derivative_map, derivative_map, ← map_mul, mul_comm, derivative_logS_mul hF]

/-! ### agreement below order `n` -/

lemma dvd_iff {n : ℕ} {F G : R⟦X⟧} : (X : R⟦X⟧) ^ n ∣ F - G ↔ ∀ m < n, coeff m F = coeff m G := by
  rw [X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

lemma dvd_mul_sub {n : ℕ} {a b c : R⟦X⟧} (h : (X : R⟦X⟧) ^ n ∣ b) (ha : (X : R⟦X⟧) ∣ a - c) :
    (X : R⟦X⟧) ^ (n + 1) ∣ b * a - b * c := by
  rw [← mul_sub, pow_succ]
  exact mul_dvd_mul h ha

/-- `expS d = 1 + d` up to order `2n` if `X^n ∣ d` -/
lemma expS_sub_dvd {d : R⟦X⟧} {n : ℕ} (hn : 1 ≤ n) (h : (X : R⟦X⟧) ^ n ∣ d) :
    (X : R⟦X⟧) ^ (n + 1) ∣ expS d - 1 - d := by
  have hd : constantCoeff d = 0 := by
    have := X_dvd_iff.1 ((dvd_pow_self X (by omega : n ≠ 0)).trans h)
    exact this
  have hs : HasSubst d := HasSubst.of_constantCoeff_zero' hd
  have e2 : (X : R⟦X⟧) ^ 2 ∣ PowerSeries.exp R - 1 - X := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m <;> simp [coeff_exp, coeff_one, coeff_X]
  obtain ⟨g, hg⟩ := e2
  have h' := congrArg (substAlgHom hs) hg
  rw [map_sub, map_sub, map_one, map_mul, map_pow, coe_substAlgHom, subst_X hs] at h'
  rw [expS, h']
  refine Dvd.dvd.mul_right ?_ _
  have : (X : R⟦X⟧) ^ (n * 2) ∣ d ^ 2 := by rw [pow_mul]; exact pow_dvd_pow_of_dvd h 2
  exact (pow_dvd_pow X (by omega : n + 1 ≤ n * 2)).trans this

lemma expS_sub_expS_dvd {a b : R⟦X⟧} {n : ℕ} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (h : (X : R⟦X⟧) ^ n ∣ a - b) : (X : R⟦X⟧) ^ (n + 1) ∣ expS a - expS b - (a - b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_add, pow_one, X_dvd_iff]
    simp [constantCoeff_expS ha, constantCoeff_expS hb, ha, hb]
  have hab : constantCoeff (a - b) = 0 := by rw [map_sub, ha, hb, sub_zero]
  have e : expS a = expS b * expS (a - b) := by
    rw [← expS_add hb hab, add_sub_cancel]
  have e' : expS a - expS b - (a - b)
      = expS b * (expS (a - b) - 1 - (a - b)) + ((a - b) * expS b - (a - b) * 1) := by
    rw [e]; ring
  rw [e']
  refine dvd_add ((expS_sub_dvd hn h).mul_left _) (dvd_mul_sub h ?_)
  rw [X_dvd_iff, map_sub, constantCoeff_expS hb, map_one, sub_self]

/-! ### formal fixed points -/

/-- a map which gains one order -/
structure Gains (Φ : R⟦X⟧ → R⟦X⟧) : Prop where
  const : ∀ v, constantCoeff v = 0 → constantCoeff (Φ v) = 0
  gain : ∀ n v w, constantCoeff v = 0 → constantCoeff w = 0 → (X : R⟦X⟧) ^ n ∣ v - w →
    (X : R⟦X⟧) ^ (n + 1) ∣ Φ v - Φ w

def fixS (Φ : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun n => coeff n (Φ^[n + 1] 0)

variable {Φ : R⟦X⟧ → R⟦X⟧}

lemma Gains.iterate_const (h : Gains Φ) (k : ℕ) : constantCoeff (Φ^[k] 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact h.const _ ih

lemma Gains.iterate_dvd (h : Gains Φ) (n k : ℕ) (hk : n ≤ k) :
    (X : R⟦X⟧) ^ n ∣ Φ^[k] 0 - Φ^[n] 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.gain n _ _ (h.iterate_const _) (h.iterate_const _) (ih j (by omega))

lemma Gains.fix_dvd (h : Gains Φ) (n : ℕ) : (X : R⟦X⟧) ^ n ∣ fixS Φ - Φ^[n] 0 := by
  rw [dvd_iff]
  intro m hm
  rw [fixS, coeff_mk]
  exact ((dvd_iff.1 (h.iterate_dvd (m + 1) n hm)) m (by omega)).symm

lemma Gains.fix_const (h : Gains Φ) : constantCoeff (fixS Φ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, fixS, coeff_mk, coeff_zero_eq_constantCoeff_apply]
  exact h.iterate_const _

lemma Gains.fix_eq (h : Gains Φ) : Φ (fixS Φ) = fixS Φ := by
  ext n
  have h1 := h.gain n _ _ h.fix_const (h.iterate_const n) (h.fix_dvd n)
  rw [← Function.iterate_succ_apply' Φ n (0 : R⟦X⟧)] at h1
  rw [(dvd_iff.1 h1) n (by omega), fixS, coeff_mk]

lemma Gains.eq_fix (h : Gains Φ) {v : R⟦X⟧} (hv : constantCoeff v = 0) (e : Φ v = v) :
    v = fixS Φ := by
  have key : ∀ n, (X : R⟦X⟧) ^ n ∣ v - fixS Φ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := h.gain n v (fixS Φ) hv h.fix_const ih
      rwa [e, h.fix_eq] at this
  ext n
  exact (dvd_iff.1 (key (n + 1))) n (by omega)

lemma Gains.comp {Φ Ψ : R⟦X⟧ → R⟦X⟧} (h : Gains Φ) (k : Gains Ψ) : Gains (Φ ∘ Ψ) where
  const v hv := h.const _ (k.const _ hv)
  gain n v w hv hw d :=
    (pow_dvd_pow X (by omega : n + 1 ≤ n + 1 + 1)).trans
      (h.gain _ _ _ (k.const _ hv) (k.const _ hw) (k.gain n v w hv hw d))

end SGF.Fml

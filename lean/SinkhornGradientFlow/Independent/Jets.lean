module
public import Mathlib
public import SinkhornGradientFlow.Independent.FormalSeries

/-!
# Fifty-term asymptotic expansions at `0+`
-/

@[expose] public section
open Set Metric Filter Topology Asymptotics Finset
open scoped ContDiff Nat
noncomputable section
namespace SGF.Jet
open SGF.Fml

/-- the value at `b` of the terms of degree `< 50` -/
def tv (F : PowerSeries ℝ) (b : ℝ) : ℝ := (PowerSeries.trunc 50 F).eval b

def Jet (f : ℝ → ℝ) (F : PowerSeries ℝ) : Prop :=
  (fun b => f b - tv F b) =O[𝓝[>] (0 : ℝ)] fun b => b ^ 50

lemma tv_eq_sum (F : PowerSeries ℝ) (b : ℝ) :
    tv F b = ∑ n ∈ range 50, PowerSeries.coeff n F * b ^ n := by
  rw [tv, Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt F 49)]
  exact sum_congr rfl fun n hn => by
    rw [PowerSeries.coeff_trunc, ite_eq_left (mem_range.1 hn)]

lemma tv_cont (F : PowerSeries ℝ) : Continuous (tv F) := Polynomial.continuous _

lemma tv_bdd (F : PowerSeries ℝ) : tv F =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) :=
  ((tv_cont F).tendsto 0 |>.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

lemma pow50_bdd : (fun b : ℝ => b ^ 50) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) :=
  ((continuous_pow 50).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

lemma Jet.bdd {f F} (h : Jet f F) : f =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
  have := (h.trans pow50_bdd).add (tv_bdd F)
  simpa using this

lemma Jet.congr {f g F} (h : Jet f F) (e : f =ᶠ[𝓝[>] (0 : ℝ)] g) : Jet g F :=
  IsBigO.congr' h (e.mono fun b hb => by simp only [hb]) EventuallyEq.rfl

lemma Jet.congr_coeff {f F G} (h : Jet f F) (e : ∀ n < 50, PowerSeries.coeff n F = PowerSeries.coeff n G) :
    Jet f G := by
  have t : tv F = tv G := by
    funext b
    rw [tv_eq_sum, tv_eq_sum]
    exact sum_congr rfl fun n hn => by rw [e n (mem_range.1 hn)]
  unfold Jet at *
  rwa [t] at h

lemma Jet.add {f g F G} (h1 : Jet f F) (h2 : Jet g G) : Jet (fun b => f b + g b) (F + G) := by
  refine (IsBigO.add h1 h2).congr_left fun b => ?_
  simp only [tv, map_add, Polynomial.eval_add]
  ring

lemma Jet.neg {f F} (h : Jet f F) : Jet (fun b => -f b) (-F) := by
  refine (IsBigO.neg_left h).congr_left fun b => ?_
  simp only [tv, map_neg, Polynomial.eval_neg]
  ring

lemma Jet.sub {f g F G} (h1 : Jet f F) (h2 : Jet g G) : Jet (fun b => f b - g b) (F - G) := by
  have := h1.add h2.neg
  simpa only [sub_eq_add_neg] using this

/-- a polynomial minus its truncation -/
lemma poly_jet (r : Polynomial ℝ) :
    (fun b => r.eval b - tv (r : PowerSeries ℝ) b) =O[𝓝[>] (0 : ℝ)] fun b => b ^ 50 := by
  have d : Polynomial.X ^ 50 ∣ r - PowerSeries.trunc 50 (r : PowerSeries ℝ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro n hn
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hn, Polynomial.coeff_coe, sub_self]
  obtain ⟨s, hs⟩ := d
  have e : (fun b => r.eval b - tv (r : PowerSeries ℝ) b) = fun b => b ^ 50 * s.eval b := by
    funext b
    rw [tv, ← Polynomial.eval_sub, hs, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [e]
  have sb : (fun b => s.eval b) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) :=
    (s.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have := (isBigO_refl (fun b : ℝ => b ^ 50) (𝓝[>] 0)).mul sb
  simpa using this

lemma Jet.mul {f g F G} (h1 : Jet f F) (h2 : Jet g G) : Jet (fun b => f b * g b) (F * G) := by
  have a : (fun b => (f b - tv F b) * g b) =O[𝓝[>] (0 : ℝ)] fun b => b ^ 50 := by
    have := IsBigO.mul h1 h2.bdd
    simpa using this
  have c : (fun b => tv F b * (g b - tv G b)) =O[𝓝[>] (0 : ℝ)] fun b => b ^ 50 := by
    have := (tv_bdd F).mul h2
    simpa using this
  have e : PowerSeries.trunc 50
      (((PowerSeries.trunc 50 F * PowerSeries.trunc 50 G : Polynomial ℝ)) : PowerSeries ℝ)
      = PowerSeries.trunc 50 (F * G) := by
    rw [Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc]
  have p := poly_jet (PowerSeries.trunc 50 F * PowerSeries.trunc 50 G)
  refine ((a.add c).add p).congr_left fun b => ?_
  have : tv (((PowerSeries.trunc 50 F * PowerSeries.trunc 50 G : Polynomial ℝ)) : PowerSeries ℝ) b
      = tv (F * G) b := by rw [tv, tv, e]
  rw [this, Polynomial.eval_mul]
  unfold tv
  ring

lemma jet_C (c : ℝ) : Jet (fun _ => c) (PowerSeries.C c) := by
  have e : ∀ b, tv (PowerSeries.C c) b = c := fun b => by
    rw [tv, PowerSeries.trunc_C, Polynomial.eval_C]
  refine (isBigO_zero _ _).congr_left fun b => ?_
  rw [e, sub_self]

lemma jet_X : Jet (fun b => b) PowerSeries.X := by
  have e : ∀ b, tv PowerSeries.X b = b := fun b => by
    rw [tv, PowerSeries.trunc_X, Polynomial.eval_X]
  refine (isBigO_zero _ _).congr_left fun b => ?_
  rw [e, sub_self]

lemma Jet.pow {f F} (h : Jet f F) (k : ℕ) : Jet (fun b => f b ^ k) (F ^ k) := by
  induction k with
  | zero =>
    have := jet_C 1
    simpa using this
  | succ k ih =>
    have := ih.mul h
    simpa only [pow_succ] using this

lemma Jet.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {F : ι → PowerSeries ℝ}
    (h : ∀ i ∈ s, Jet (f i) (F i)) : Jet (fun b => ∑ i ∈ s, f i b) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := jet_C 0
    simpa using this
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- `f - f(0) = O(b)` if the constant term vanishes -/
lemma Jet.small {f F} (h : Jet f F) (h0 : PowerSeries.constantCoeff F = 0) :
    f =O[𝓝[>] (0 : ℝ)] fun b => b := by
  have p : (fun b : ℝ => b ^ 50) =O[𝓝[>] (0 : ℝ)] fun b => b := by
    have := (isBigO_refl (fun b : ℝ => b) (𝓝[>] 0)).mul
      (((continuous_pow 49).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)
    simpa [← pow_succ'] using this
  have t : tv F =O[𝓝[>] (0 : ℝ)] fun b => b := by
    have d : Polynomial.X ∣ PowerSeries.trunc 50 F := by
      rw [Polynomial.X_dvd_iff, PowerSeries.coeff_trunc, if_pos (by norm_num),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    obtain ⟨s, hs⟩ := d
    have sb : (fun b => s.eval b) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) :=
      (s.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have := (isBigO_refl (fun b : ℝ => b) (𝓝[>] 0)).mul sb
    refine (this.congr_left fun b => ?_).congr_right fun b => mul_one b
    rw [tv, hs, Polynomial.eval_mul, Polynomial.eval_X]
  have := (IsBigO.trans h p).add t
  simpa using this

/-- composition with a function having an expansion at `0` -/
lemma Jet.subst {f F} {phi : ℝ → ℝ} {A : PowerSeries ℝ}
    (hphi : (fun u => phi u - tv A u) =O[𝓝 (0 : ℝ)] fun u => u ^ 50) (h : Jet f F)
    (h0 : PowerSeries.constantCoeff F = 0) : Jet (fun b => phi (f b)) (A.subst F) := by
  have s := h.small h0
  have t0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    s.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have a : (fun b => phi (f b) - tv A (f b)) =O[𝓝[>] (0 : ℝ)] fun b => b ^ 50 :=
    (hphi.comp_tendsto t0).trans (s.pow 50)
  have j : Jet (fun b => ∑ k ∈ range 50, PowerSeries.coeff k A * f b ^ k)
      (∑ k ∈ range 50, PowerSeries.C (PowerSeries.coeff k A) * F ^ k) :=
    Jet.sum _ fun k _ => (jet_C _).mul (h.pow k)
  have e : ∀ n < 50, PowerSeries.coeff n (∑ k ∈ range 50, PowerSeries.C (PowerSeries.coeff k A) * F ^ k)
      = PowerSeries.coeff n (A.subst F) := by
    intro n hn
    have hs : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' h0
    have dv : ∀ k, n < k → PowerSeries.coeff n (F ^ k) = 0 := by
      intro k hk
      have d : (PowerSeries.X : PowerSeries ℝ) ^ k ∣ F ^ k :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 h0) k
      exact PowerSeries.X_pow_dvd_iff.1 d n hk
    rw [PowerSeries.coeff_subst' hs, finsum_eq_sum_of_support_subset (s := range 50), map_sum]
    · exact sum_congr rfl fun k _ => by rw [PowerSeries.coeff_C_mul, smul_eq_mul]
    · intro k hk
      rw [coe_range, Set.mem_Iio]
      by_contra c
      refine hk ?_
      change PowerSeries.coeff k A • PowerSeries.coeff n (F ^ k) = 0
      rw [dv k (by omega), smul_zero]
  have j' := j.congr_coeff e
  refine (a.add j').congr_left fun b => ?_
  rw [tv_eq_sum A]
  ring

/-! ### the three analytic functions -/

lemma exp_an : (fun u : ℝ => Real.exp u - tv (PowerSeries.exp ℝ) u) =O[𝓝 (0 : ℝ)] fun u => u ^ 50 := by
  refine IsBigO.of_bound (Real.exp 1) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with u hu
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hu
  have h := Real.exp_bound hu (n := 50) (by norm_num)
  have e : tv (PowerSeries.exp ℝ) u = ∑ m ∈ range 50, u ^ m / m ! := by
    rw [tv_eq_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [PowerSeries.coeff_exp]
    simp [div_eq_inv_mul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, e, abs_pow]
  refine h.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have c : ((Nat.succ 50 : ℕ) : ℝ) / (((50 : ℕ) ! : ℝ) * ((50 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ ((50 : ℕ) ! : ℝ) := by
      exact_mod_cast Nat.self_le_factorial 50 |>.trans' (by norm_num)
    push_cast at this ⊢
    nlinarith
  exact c.trans (Real.one_le_exp zero_le_one)

lemma log_an : (fun u : ℝ => Real.log (1 + u) - tv (PowerSeries.log ℝ) u)
    =O[𝓝 (0 : ℝ)] fun u => u ^ 50 := by
  have e : ∀ u : ℝ, tv (PowerSeries.log ℝ) u = -∑ i ∈ range 49, (-u) ^ (i + 1) / (i + 1) := by
    intro u
    rw [tv_eq_sum, sum_range_succ', ← sum_neg_distrib]
    rw [PowerSeries.coeff_log, ite_eq_left rfl, zero_mul, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero _), eq_ratCast, neg_pow u]
    push_cast
    ring
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hu
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 49
  rw [sub_neg_eq_add, abs_neg] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, e, abs_pow, sub_neg_eq_add, add_comm]
  refine h.trans ?_
  change |u| ^ 50 / (1 - |u|) ≤ 2 * |u| ^ 50
  rw [div_le_iff₀ (by linarith)]
  have p : 0 ≤ |u| ^ 50 := by positivity
  nlinarith [mul_nonneg p (by linarith : 0 ≤ 1 - 2 * |u|)]

lemma Jet.exp {f F} (h : Jet f F) (h0 : PowerSeries.constantCoeff F = 0) :
    Jet (fun b => Real.exp (f b)) (expS F) := h.subst exp_an h0

lemma Jet.log {f F} (h : Jet f F) (h0 : PowerSeries.constantCoeff F = 1) :
    Jet (fun b => Real.log (f b)) (logS F) := by
  have h1 : Jet (fun b => f b - 1) (F - 1) := by
    have := h.sub (jet_C 1)
    simpa using this
  have c : PowerSeries.constantCoeff (F - 1) = 0 := by rw [map_sub, h0, map_one, sub_self]
  have := h1.subst (phi := fun u => Real.log (1 + u)) log_an c
  refine (this.congr (Eventually.of_forall fun b => ?_))
  change Real.log (1 + (f b - 1)) = Real.log (f b)
  rw [add_sub_cancel]

lemma Jet.inv {f F} (h : Jet f F) (h0 : PowerSeries.constantCoeff F = 1)
    (hf : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < f b) : Jet (fun b => (f b)⁻¹) (invS F) := by
  have c : PowerSeries.constantCoeff (-logS F) = 0 := by
    rw [map_neg, constantCoeff_logS h0, neg_zero]
  refine ((h.log h0).neg.exp c).congr (hf.mono fun b hb => ?_)
  change Real.exp (-Real.log (f b)) = (f b)⁻¹
  rw [Real.exp_neg, Real.exp_log hb]

/-! ### uniqueness and Taylor's theorem -/

lemma poly_zero : ∀ (N : ℕ) (c : ℕ → ℝ),
    (fun b => ∑ n ∈ range N, c n * b ^ n) =O[𝓝[>] (0 : ℝ)] (fun b => b ^ N) → ∀ n < N, c n = 0 := by
  intro N
  induction N with
  | zero => intro c _ n hn; omega
  | succ N ih =>
    intro c h
    have c0 : c 0 = 0 := by
      have t1 : Tendsto (fun b : ℝ => ∑ n ∈ range (N + 1), c n * b ^ n) (𝓝[>] 0) (𝓝 (c 0)) := by
        have cont : Continuous fun b : ℝ => ∑ n ∈ range (N + 1), c n * b ^ n := by fun_prop
        have := cont.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have e : ∑ n ∈ range (N + 1), c n * (0 : ℝ) ^ n = c 0 := by
          rw [sum_range_succ']
          simp
        rwa [e] at this
      have t2 : Tendsto (fun b : ℝ => ∑ n ∈ range (N + 1), c n * b ^ n) (𝓝[>] 0) (𝓝 0) := by
        refine h.trans_tendsto ?_
        have := (continuous_pow (M := ℝ) (N + 1)).tendsto 0 |>.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      exact tendsto_nhds_unique t1 t2
    have h' : (fun b => ∑ n ∈ range N, c (n + 1) * b ^ n) =O[𝓝[>] (0 : ℝ)] fun b => b ^ N := by
      have m := (isBigO_refl (fun b : ℝ => b⁻¹) (𝓝[>] 0)).mul h
      refine m.congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
        rw [sum_range_succ', c0, zero_mul, add_zero, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [pow_succ]
        field_simp
      · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
        rw [pow_succ]
        field_simp
    intro n hn
    rcases n with - | n
    · exact c0
    · exact ih (fun n => c (n + 1)) h' n (by omega)

lemma Jet.unique {f F G} (h1 : Jet f F) (h2 : Jet f G) :
    ∀ n < 50, PowerSeries.coeff n F = PowerSeries.coeff n G := by
  intro n hn
  have h : (fun b => ∑ n ∈ range 50, (PowerSeries.coeff n F - PowerSeries.coeff n G) * b ^ n)
      =O[𝓝[>] (0 : ℝ)] fun b => b ^ 50 := by
    refine (IsBigO.sub h2 h1).congr_left fun b => ?_
    simp only [sub_mul, sum_sub_distrib, ← tv_eq_sum]
    ring
  exact sub_eq_zero.1 (poly_zero 50 _ h n hn)

/-- Taylor's expansion of a smooth function -/
lemma jet_taylor {f : ℝ → ℝ} {β : ℝ} (hβ : 0 < β) (hf : ContDiffOn ℝ ∞ f (Ioo (-β) β)) :
    Jet f (PowerSeries.mk fun n => iteratedDeriv n f 0 / n !) := by
  have h2 : (0 : ℝ) < β / 2 := by positivity
  have sub : Icc (0 : ℝ) (β / 2) ⊆ Ioo (-β) β := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (f := f) (a := 0) (b := β / 2) (n := 49)
    ((hf.mono sub).of_le (WithTop.coe_le_coe.2 le_top))
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT h2] with b hb
  have m : b ∈ Icc (0 : ℝ) (β / 2) := ⟨hb.1.le, hb.2.le⟩
  have h := hC b m
  have e : taylorWithinEval f 49 (Icc 0 (β / 2)) 0 b
      = tv (PowerSeries.mk fun n => iteratedDeriv n f 0 / n !) b := by
    rw [taylor_within_apply, tv_eq_sum]
    refine sum_congr rfl fun n _ => ?_
    have d : iteratedDerivWithin n f (Icc 0 (β / 2)) 0 = iteratedDeriv n f 0 := by
      refine iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h2) ?_
        (Set.left_mem_Icc.2 h2.le)
      exact (hf.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hβ⟩)).of_le
        (WithTop.coe_le_coe.2 le_top)
    rw [d, PowerSeries.coeff_mk, sub_zero, smul_eq_mul]
    ring
  rw [← e, Real.norm_eq_abs (b ^ 50), abs_of_nonneg (pow_nonneg hb.1.le _)]
  simpa using h

/-- the coefficients of a jet of a smooth function are its derivatives -/
lemma Jet.deriv {f F} {β : ℝ} (h : Jet f F) (hβ : 0 < β) (hf : ContDiffOn ℝ ∞ f (Ioo (-β) β))
    {n : ℕ} (hn : n < 50) : iteratedDeriv n f 0 = n ! * PowerSeries.coeff n F := by
  have u := h.unique (jet_taylor hβ hf) n hn
  rw [PowerSeries.coeff_mk] at u
  rw [u]
  field_simp

/-- the remainder is bounded by the fiftieth derivative -/
lemma Jet.bound {f F} {β B b : ℝ} (h : Jet f F) (hf : ContDiffOn ℝ ∞ f (Ioo (-β) β))
    (hb : 0 ≤ b) (hbβ : b < β) (hB : ∀ σ ∈ Icc 0 b, ‖iteratedDeriv 50 f σ‖ ≤ B) :
    |f b - tv F b| ≤ B * b ^ 50 := by
  have hβ : 0 < β := hb.trans_lt hbβ
  have sub : Icc (0 : ℝ) b ⊆ Ioo (-β) β := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hb⟩)
  have z : (0 : ℝ) ∈ Ioo (-β) β := ⟨by linarith, hβ⟩
  have ca : ∀ x ∈ Ioo (-β) β, ∀ k : ℕ, ContDiffAt ℝ k f x := fun x hx k =>
    (hf.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  have tvF : tv F b = ∑ k ∈ range 50, iteratedDeriv k f 0 / k ! * b ^ k := by
    rw [tv_eq_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [h.deriv hβ hf (mem_range.1 hk)]
    field_simp
  rcases eq_or_lt_of_le hb with rfl | hb0
  · have e : tv F 0 = f 0 := by
      rw [tvF, sum_range_succ']
      simp
    rw [e, sub_self, abs_zero]
    positivity
  have d : ∀ k : ℕ, ∀ x ∈ Icc (0 : ℝ) b, iteratedDerivWithin k f (Icc 0 b) x = iteratedDeriv k f x :=
    fun k x hx => iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb0) (ca x (sub hx) k) hx
  have t := taylor_mean_remainder_bound (f := f) (a := 0) (b := b) (n := 49) (C := B) (x := b)
    ((hf.mono sub).of_le (WithTop.coe_le_coe.2 le_top)) (Set.right_mem_Icc.2 hb0.le)
    (fun y hy => by rw [d _ y hy]; exact hB y hy)
  have e : taylorWithinEval f 49 (Icc 0 b) 0 b = tv F b := by
    rw [taylor_within_apply, tvF]
    refine sum_congr rfl fun k _ => ?_
    rw [d k 0 (Set.left_mem_Icc.2 hb0.le), sub_zero, smul_eq_mul]
    ring
  rw [e, sub_zero, Real.norm_eq_abs] at t
  refine t.trans (div_le_self (mul_nonneg B0 (pow_nonneg hb _)) ?_)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero 49)

end SGF.Jet

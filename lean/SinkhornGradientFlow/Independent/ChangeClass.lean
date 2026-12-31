module
public import SinkhornGradientFlow.DefsB.Rest4
public import SinkhornGradientFlow.Independent.ExpansionIdent
public import SinkhornGradientFlow.Independent.PotentialOps

/-!
# Lemma C.3: functions that two targets with matching moments integrate equally
-/

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped ContDiff Nat RealInnerProductSpace ENNReal
noncomputable section
namespace SGF.Change

variable {κ : Type} [Fintype κ]

/-- block coordinates and one more coordinate -/
abbrev Hk (κ : Type) := EuclideanSpace ℝ (κ ⊕ Unit)

def bk (z : Hk κ) : EuclideanSpace ℝ κ := WithLp.toLp 2 fun i => z (.inl i)
def lc (z : Hk κ) : ℝ := z (.inr ())

lemma inner_split (y z : Hk κ) : ⟪y, z⟫ = ⟪bk y, bk z⟫ + lc y * lc z := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  simp [bk, lc, mul_comm]

lemma norm_bk_le (z : Hk κ) : ‖bk z‖ ≤ ‖z‖ := by
  have h := inner_split z z
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (bk z), norm_nonneg z, mul_self_nonneg (lc z)]

lemma abs_lc_le (z : Hk κ) : |lc z| ≤ ‖z‖ := by
  have h := inner_split z z
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖bk z‖]) (norm_nonneg _)

@[fun_prop]
lemma continuous_bk : Continuous (bk : Hk κ → EuclideanSpace ℝ κ) := by
  unfold bk; fun_prop

@[fun_prop]
lemma continuous_lc : Continuous (lc : Hk κ → ℝ) := by
  unfold lc; fun_prop

/-- at most exponential growth -/
def EB (f : ℝ → ℝ) : Prop := ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ h, |f h| ≤ C * Real.exp (K * |h|)

lemma EB.mul {f g : ℝ → ℝ} (hf : EB f) (hg : EB g) : EB fun h => f h * g h := by
  obtain ⟨C, K, C0, K0, h1⟩ := hf
  obtain ⟨D, L, D0, L0, h2⟩ := hg
  refine ⟨C * D, K + L, mul_nonneg C0 D0, add_nonneg K0 L0, fun h => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h1 h) (h2 h) (abs_nonneg _) (mul_nonneg C0 (Real.exp_pos _).le)

lemma EB_const (c : ℝ) : EB fun _ => c :=
  ⟨|c|, 0, abs_nonneg _, le_rfl, fun _ => by simp⟩

/-- monomials in the block coordinates times functions of the last one -/
def Gens (κ : Type) [Fintype κ] (k : ℕ) : Set (Hk κ → ℝ) :=
  {g | ∃ (α : κ →₀ ℕ) (f : ℝ → ℝ), α.degree ≤ k ∧ Measurable f ∧ EB f ∧
    g = fun y => monomialAt α (bk y) * f (lc y)}

def Cl (κ : Type) [Fintype κ] (k : ℕ) : Submodule ℝ (Hk κ → ℝ) := Submodule.span ℝ (Gens κ k)

lemma Cl_gen {k : ℕ} {α : κ →₀ ℕ} {f : ℝ → ℝ} (hα : α.degree ≤ k) (hf : Measurable f)
    (hb : EB f) : (fun y : Hk κ => monomialAt α (bk y) * f (lc y)) ∈ Cl κ k :=
  Submodule.subset_span ⟨α, f, hα, hf, hb, rfl⟩

lemma Cl_mono {k l : ℕ} (h : k ≤ l) : Cl κ k ≤ Cl κ l :=
  Submodule.span_mono fun _ ⟨α, f, a, b, c, d⟩ => ⟨α, f, a.trans h, b, c, d⟩

lemma monomialAt_add (α β : κ →₀ ℕ) (x : EuclideanSpace ℝ κ) :
    monomialAt (α + β) x = monomialAt α x * monomialAt β x := by
  unfold monomialAt
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Finsupp.add_apply, pow_add]

lemma Cl_mul {k l : ℕ} {g g' : Hk κ → ℝ} (h : g ∈ Cl κ k) (h' : g' ∈ Cl κ l) :
    g * g' ∈ Cl κ (k + l) := by
  unfold Cl at h h' ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, f, a, b, c, rfl⟩ := hx
      obtain ⟨β, f', a', b', c', rfl⟩ := hy
      refine Submodule.subset_span ⟨α + β, fun h => f h * f' h, ?_, b.mul b', c.mul c', ?_⟩
      · rw [map_add]; exact add_le_add a a'
      · funext y
        simp only [Pi.mul_apply, monomialAt_add]
        ring
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ ihy ihz => rw [mul_add]; exact add_mem ihy ihz
    | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ ihy ihz => rw [add_mul]; exact add_mem ihy ihz
  | smul c y _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih

lemma Cl_fun {f : ℝ → ℝ} (hf : Measurable f) (hb : EB f) :
    (fun y : Hk κ => f (lc y)) ∈ Cl κ 0 := by
  have h := Cl_gen (κ := κ) (α := 0) (k := 0) (by simp) hf hb
  simpa [monomialAt] using h

lemma Cl_const (c : ℝ) : (fun _ : Hk κ => c) ∈ Cl κ 0 :=
  Cl_fun measurable_const (EB_const c)

lemma Cl_pow {k : ℕ} {g : Hk κ → ℝ} (h : g ∈ Cl κ k) (n : ℕ) : g ^ n ∈ Cl κ (n * k) := by
  induction n with
  | zero => rw [pow_zero, zero_mul]; exact Cl_const 1
  | succ n ih =>
    rw [pow_succ, add_one_mul]
    exact Cl_mul ih h

lemma Cl_inner (u : EuclideanSpace ℝ κ) : (fun y : Hk κ => ⟪u, bk y⟫) ∈ Cl κ 1 := by
  classical
  have e : (fun y : Hk κ => ⟪u, bk y⟫)
      = ∑ i, u i • fun y : Hk κ => monomialAt (Finsupp.single i 1) (bk y) * (1 : ℝ) := by
    funext y
    rw [PiLp.inner_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : monomialAt (Finsupp.single i 1) (bk y) = bk y i := by
      unfold monomialAt
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    simp [h, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Cl_gen (by simp) measurable_const (EB_const 1))

/-! ### equal integrals -/

/-- the two targets agree on monomials of order at most `n` times bounded functions -/
def Agree (n : ℕ) (p p' : Measure (Hk κ)) : Prop :=
  ∀ α : κ →₀ ℕ, α.degree ≤ n → ∀ f : ℝ → ℝ, Measurable f → (∃ K, ∀ h, |f h| ≤ K) →
    ∫ z, monomialAt α (bk z) * f (lc z) ∂p = ∫ z, monomialAt α (bk z) * f (lc z) ∂p'

/-- all exponential moments -/
def ExpM (p : Measure (Hk κ)) : Prop := ∀ m : ℕ, Integrable (fun y => Real.exp ‖y‖ ^ m) p

lemma gen_int {p : Measure (Hk κ)} (hp : ExpM p) {α : κ →₀ ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    (hb : EB f) : Integrable (fun y => monomialAt α (bk y) * f (lc y)) p := by
  obtain ⟨C, K, C0, K0, h⟩ := hb
  have meas : Measurable fun y : Hk κ => monomialAt α (bk y) * f (lc y) :=
    ((SGF.Ident.monomialAt_cont α).comp continuous_bk).measurable.mul
      (hf.comp continuous_lc.measurable)
  refine ((hp ((∑ i, α i) + ⌈K⌉₊)).const_mul C).mono' meas.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have e1 : 1 ≤ Real.exp ‖y‖ := Real.one_le_exp (norm_nonneg _)
  have h1 : |monomialAt α (bk y)| ≤ Real.exp ‖y‖ ^ (∑ i, α i) :=
    (SGF.Ident.abs_monomialAt_le α (bk y)).trans
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (norm_bk_le y)) _)
  have h2 : |f (lc y)| ≤ C * Real.exp ‖y‖ ^ ⌈K⌉₊ := by
    refine (h _).trans (mul_le_mul_of_nonneg_left ?_ C0)
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (mul_le_mul (Nat.le_ceil K) (abs_lc_le y) (abs_nonneg _)
      (Nat.cast_nonneg _))
  rw [Real.norm_eq_abs, abs_mul, pow_add]
  calc _ ≤ Real.exp ‖y‖ ^ (∑ i, α i) * (C * Real.exp ‖y‖ ^ ⌈K⌉₊) :=
        mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
    _ = _ := by ring

lemma gen_eq {n : ℕ} {p p' : Measure (Hk κ)} (hp : ExpM p) (hp' : ExpM p') (h : Agree n p p')
    {α : κ →₀ ℕ} (hα : α.degree ≤ n) {f : ℝ → ℝ} (hf : Measurable f) (hb : EB f) :
    ∫ y, monomialAt α (bk y) * f (lc y) ∂p = ∫ y, monomialAt α (bk y) * f (lc y) ∂p' := by
  set s : ℕ → Set ℝ := fun N => {x | |x| ≤ N} with hs
  have ms : ∀ N, MeasurableSet (s N) := fun N =>
    measurableSet_le measurable_norm measurable_const
  have tn : ∀ (q : Measure (Hk κ)), ExpM q → Tendsto
      (fun N => ∫ y, monomialAt α (bk y) * (s N).indicator f (lc y) ∂q) atTop
      (𝓝 (∫ y, monomialAt α (bk y) * f (lc y) ∂q)) := by
    intro q hq
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖monomialAt α (bk y) * f (lc y)‖) (fun N => ?_) (gen_int hq hf hb).norm
      (fun N => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · exact (((SGF.Ident.monomialAt_cont α).comp continuous_bk).measurable.mul
        ((hf.indicator (ms N)).comp continuous_lc.measurable)).aestronglyMeasurable
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖lc y‖)] with N hN
      have m : lc y ∈ s N := show ‖lc y‖ ≤ (N : ℝ) from (Nat.le_ceil _).trans (by exact_mod_cast hN)
      rw [indicator_of_mem m]
  have eq : ∀ N, ∫ y, monomialAt α (bk y) * (s N).indicator f (lc y) ∂p
      = ∫ y, monomialAt α (bk y) * (s N).indicator f (lc y) ∂p' := by
    intro N
    refine h α hα _ (hf.indicator (ms N)) ?_
    obtain ⟨C, K, C0, K0, hC⟩ := hb
    refine ⟨C * Real.exp (K * N), fun x => ?_⟩
    by_cases m : x ∈ s N
    · rw [indicator_of_mem m]
      exact (hC x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left m K0)) C0)
    · rw [indicator_of_notMem m, abs_zero]
      exact mul_nonneg C0 (Real.exp_pos _).le
  exact tendsto_nhds_unique (tn p hp) ((tn p' hp').congr fun N => (eq N).symm)

lemma Cl_int {n k : ℕ} (hk : k ≤ n) {p p' : Measure (Hk κ)} (hp : ExpM p) (hp' : ExpM p')
    (h : Agree n p p') {g : Hk κ → ℝ} (hg : g ∈ Cl κ k) :
    Integrable g p ∧ Integrable g p' ∧ ∫ y, g y ∂p = ∫ y, g y ∂p' := by
  unfold Cl at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, a, b, c, rfl⟩ := hx
    exact ⟨gen_int hp b c, gen_int hp' b c, gen_eq hp hp' h (a.trans hk) b c⟩
  | zero => exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, by simp⟩
  | add x y _ _ hx hy =>
    refine ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, ?_⟩
    simp only [Pi.add_apply]
    rw [integral_add hx.1 hy.1, integral_add hx.2.1 hy.2.1, hx.2.2, hy.2.2]
  | smul c x _ hx =>
    refine ⟨hx.1.smul c, hx.2.1.smul c, ?_⟩
    simp only [Pi.smul_apply]
    rw [integral_smul, integral_smul, hx.2.2]

end SGF.Change

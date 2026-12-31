module
public import SinkhornGradientFlow.Slow.Defs
public import SinkhornGradientFlow.Slow.Basis
import SinkhornGradientFlow.Slow.Gram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The Gram matrix of the columns: inversion, projection and moment bounds (l. 18006–18027, 18134–18158, 18218–18236)

Shared by the lemmas of the last coordinate. The scalar position `H` is in `L^400`; this covers both `IsLast` and the
positions within a bounded distance of `F`. All constants depend on the data and on a bound of `‖H‖_400` only. -/

public section
open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Nat
noncomputable section
namespace SGF.SlowText

/-! ### Linear systems with a lower bound of the quadratic form -/

section linear
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M M' : Matrix ι ι ℝ} {c : ℝ}

omit [DecidableEq ι] in
theorem abs_le_of_form {x y : ι → ℝ} (hc : 0 < c) (h : c * ∑ i, x i ^ 2 ≤ ∑ i, x i * y i) (i : ι) : |x i| ≤ (∑ j, |y j|) / c := by
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) hne
  have h1 : c * |x k| ^ 2 ≤ |x k| * ∑ j, |y j| := by
    calc c * |x k| ^ 2 ≤ c * ∑ j, x j ^ 2 := by
          rw [sq_abs]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) hc.le
      _ ≤ ∑ j, x j * y j := h
      _ ≤ ∑ j, |x k| * |y j| := Finset.sum_le_sum fun j _ => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hk j (Finset.mem_univ j)) (abs_nonneg _))
      _ = _ := by rw [Finset.mul_sum]
  refine (hk i (Finset.mem_univ i)).trans ?_
  rw [le_div_iff₀ hc]
  rcases (abs_nonneg (x k)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · nlinarith

/-- a lower bound of the form makes the matrix invertible -/
theorem isUnit_det_of_form (hc : 0 < c) (h : ∀ b : ι → ℝ, c * ∑ i, b i ^ 2 ≤ ∑ i, b i * M.mulVec b i) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : M.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
  funext i
  have h1 := abs_le_of_form hc (h (x - y)) i
  rw [h0] at h1
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, zero_div] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

theorem mulVec_inv (hc : 0 < c) (h : ∀ b : ι → ℝ, c * ∑ i, b i ^ 2 ≤ ∑ i, b i * M.mulVec b i) (y : ι → ℝ) : M.mulVec (M⁻¹.mulVec y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_form hc h), Matrix.one_mulVec]

theorem inv_mulVec (hc : 0 < c) (h : ∀ b : ι → ℝ, c * ∑ i, b i ^ 2 ≤ ∑ i, b i * M.mulVec b i) (x : ι → ℝ) : M⁻¹.mulVec (M.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_form hc h), Matrix.one_mulVec]

/-- `|M⁻¹ y| ≤ |y| / c` -/
theorem abs_inv_mulVec_le (hc : 0 < c) (h : ∀ b : ι → ℝ, c * ∑ i, b i ^ 2 ≤ ∑ i, b i * M.mulVec b i) (y : ι → ℝ) (i : ι) :
    |M⁻¹.mulVec y i| ≤ (∑ j, |y j|) / c :=
  abs_le_of_form hc (by have := h (M⁻¹.mulVec y); rwa [mulVec_inv hc h] at this) i

/-- the Euclidean form of the bound -/
theorem sqrt_inv_mulVec_le (hc : 0 < c) (h : ∀ b : ι → ℝ, c * ∑ i, b i ^ 2 ≤ ∑ i, b i * M.mulVec b i) (y : ι → ℝ) :
    √(∑ i, M⁻¹.mulVec y i ^ 2) ≤ √(∑ i, y i ^ 2) / c := by
  have h1 := h (M⁻¹.mulVec y)
  rw [mulVec_inv hc h] at h1
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (M⁻¹.mulVec y) y
  set a := √(∑ i, M⁻¹.mulVec y i ^ 2) with ha
  have h3 : a ^ 2 = ∑ i, M⁻¹.mulVec y i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [le_div_iff₀ hc]
  rcases (Real.sqrt_nonneg (∑ i, M⁻¹.mulVec y i ^ 2)).eq_or_lt with h0 | h0
  · rw [ha, ← h0, zero_mul]; exact Real.sqrt_nonneg _
  · have h0 : 0 < a := h0
    nlinarith

omit [DecidableEq ι] in
/-- `M (x - x') = (y - y') - (M - M') x'` -/
theorem mulVec_sub_solve {x x' y y' : ι → ℝ} (h : M.mulVec x = y) (h' : M'.mulVec x' = y') : M.mulVec (x - x') = (y - y') - (M - M').mulVec x' := by
  rw [Matrix.mulVec_sub, Matrix.sub_mulVec, h, h']; abel

omit [DecidableEq ι] in
/-- the difference of two solutions -/
theorem abs_solve_sub_le (hc : 0 < c) (h : ∀ b : ι → ℝ, c * ∑ i, b i ^ 2 ≤ ∑ i, b i * M.mulVec b i) {x x' y y' : ι → ℝ} (hx : M.mulVec x = y)
    (hx' : M'.mulVec x' = y') (i : ι) : |x i - x' i| ≤ (∑ j, |y j - y' j| + ∑ j, ∑ k, |M j k - M' j k| * |x' k|) / c := by
  have h1 := abs_le_of_form (y := M.mulVec (x - x')) hc (h (x - x')) i
  rw [mulVec_sub_solve hx hx'] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ hc.le)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [Matrix.mulVec, dotProduct]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul, Matrix.sub_apply])

end linear

/-! ### Moments of a function in `L^400` -/

section moments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ℝ}

theorem integrable_abs_pow (hH : MemLp H 400 P) {k : ℕ} (hk : k ≤ 400) : Integrable (fun w => |H w| ^ k) P := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp only [pow_zero]; exact integrable_const 1
  · have h1 : MemLp H (k : ℝ≥0∞) P := hH.mono_exponent (by exact_mod_cast hk)
    exact h1.integrable_norm_pow h0.ne'

theorem integral_abs_pow_le (hH : MemLp H 400 P) {K : ℝ} (hK : 0 ≤ K) (h : eLpNorm H 400 P ≤ ENNReal.ofReal K) {k : ℕ} (hk : k ≤ 400) :
    ∫ w, |H w| ^ k ∂P ≤ K ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · simp
  · have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0.ne'
    have hle : (k : ℝ≥0∞) ≤ 400 := by exact_mod_cast hk
    have h1 : MemLp H (k : ℝ≥0∞) P := hH.mono_exponent hle
    have h2 : eLpNorm H k P ≤ ENNReal.ofReal K := (eLpNorm_le_eLpNorm_of_exponent_le hle).trans h
    rw [h1.eLpNorm_eq_integral_rpow_norm hk0 (ENNReal.natCast_ne_top k), ENNReal.ofReal_le_ofReal_iff hK, ENNReal.toReal_natCast] at h2
    simp only [Real.rpow_natCast, Real.norm_eq_abs] at h2
    have h3 : 0 ≤ ∫ w, |H w| ^ k ∂P := integral_nonneg fun _ => by positivity
    calc ∫ w, |H w| ^ k ∂P = ((∫ w, |H w| ^ k ∂P) ^ ((k : ℝ)⁻¹)) ^ k := by rw [← Real.rpow_natCast, ← Real.rpow_mul h3, inv_mul_cancel₀ (by exact_mod_cast h0.ne'), Real.rpow_one]
      _ ≤ K ^ k := pow_le_pow_left₀ (Real.rpow_nonneg h3 _) h2 k

end moments

/-! ### The columns of a position in `L^400` -/

namespace Data
variable {J e e' : ℕ} [NeZero J] {D : Data J e e'}

/-- one bound for the block monomials of order at most 49 at the sites, times the derivative factor -/
theorem exists_site_bound (D : Data J e e') : ∃ C : ℝ, 1 ≤ C ∧ ∀ α : Ix J e e', Finsupp.degree α ≤ 49 → ∀ ij,
    |D.siteVal (zPart α) ij| ≤ C ∧ |hPart α * D.siteVal (zPart α) ij| ≤ C := by
  classical
  set f : Ix J e e' → (Fin D.S.n × Fin D.S'.n) → ℝ := fun α ij => |D.siteVal (zPart α) ij| + |hPart α * D.siteVal (zPart α) ij| with hf
  have f0 : ∀ α ij, 0 ≤ f α ij := fun _ _ => by positivity
  refine ⟨1 + ∑ α ∈ orders J e e' 0 49, ∑ ij, f α ij, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => f0 _ _), fun α hα ij => ?_⟩
  have h1 : f α ij ≤ ∑ α ∈ orders J e e' 0 49, ∑ ij, f α ij :=
    (Finset.single_le_sum (f := f α) (fun _ _ => f0 _ _) (Finset.mem_univ ij)).trans
      (Finset.single_le_sum (f := fun α => ∑ ij, f α ij) (fun _ _ => Finset.sum_nonneg fun _ _ => f0 _ _) (mem_orders.2 ⟨Nat.zero_le _, hα⟩))
  have h2 : f α ij = |D.siteVal (zPart α) ij| + |hPart α * D.siteVal (zPart α) ij| := rfl
  exact ⟨by linarith [abs_nonneg (hPart α * D.siteVal (zPart α) ij)], by linarith [abs_nonneg (D.siteVal (zPart α) ij)]⟩

variable (Λ : D.Space) (s : D.Selection) {H H' : Λ.Ω → ℝ}

theorem Space.monomialAt_pos (H : Λ.Ω → ℝ) (α : Ix J e e') (w : Λ.Ω) : monomialAt α (Λ.pos H w) = D.siteVal (zPart α) (Λ.lab w).1 * H w ^ hPart α := by
  rw [monomialAt_eq]; rfl

theorem Space.col_eq (H : Λ.Ω → ℝ) (α : Ix J e e') (w : Λ.Ω) : Λ.col H α w = hPart α * D.siteVal (zPart α) (Λ.lab w).1 * H w ^ (hPart α - 1) := rfl

theorem hPart_le (α : Ix J e e') : hPart α ≤ Finsupp.degree α := by rw [degree_eq]; exact Nat.le_add_left _ _

/-- a function of the site pair times a power of `H` -/
theorem Space.aestronglyMeasurable_site (c : (Fin D.S.n × Fin D.S'.n) → ℝ) : AEStronglyMeasurable (fun w => c (Λ.lab w).1) Λ.P :=
  ((measurable_of_countable c).comp_aemeasurable (measurable_fst.comp_aemeasurable Λ.law.aemeasurable)).aestronglyMeasurable

theorem Space.integrable_site_pow (hH : MemLp H 400 Λ.P) (c : (Fin D.S.n × Fin D.S'.n) → ℝ) {k : ℕ} (hk : k ≤ 400) : Integrable (fun w => c (Λ.lab w).1 * H w ^ k) Λ.P := by
  refine ((integrable_abs_pow hH hk).const_mul (∑ ij, |c ij|)).mono' ((Λ.aestronglyMeasurable_site c).mul (hH.aestronglyMeasurable.pow k)) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun ij => |c ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)) (by positivity)

theorem Space.abs_integral_site_pow_le (hH : MemLp H 400 Λ.P) {K : ℝ} (hK : 0 ≤ K) (h : eLpNorm H 400 Λ.P ≤ ENNReal.ofReal K) {c : (Fin D.S.n × Fin D.S'.n) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ ij, |c ij| ≤ C) {k : ℕ} (hk : k ≤ 400) : |∫ w, c (Λ.lab w).1 * H w ^ k ∂Λ.P| ≤ C * K ^ k := by
  calc |∫ w, c (Λ.lab w).1 * H w ^ k ∂Λ.P| ≤ ∫ w, |c (Λ.lab w).1 * H w ^ k| ∂Λ.P := abs_integral_le_integral_abs
    _ ≤ ∫ w, C * |H w| ^ k ∂Λ.P := integral_mono (Λ.integrable_site_pow hH c hk).abs ((integrable_abs_pow hH hk).const_mul C) fun w => by
        change |c (Λ.lab w).1 * H w ^ k| ≤ C * |H w| ^ k
        rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right (hc _) (by positivity)
    _ = C * ∫ w, |H w| ^ k ∂Λ.P := integral_const_mul _ _
    _ ≤ C * K ^ k := mul_le_mul_of_nonneg_left (integral_abs_pow_le hH hK h hk) hC

theorem Space.col_mul_col (H : Λ.Ω → ℝ) (α β : Ix J e e') (w : Λ.Ω) : Λ.col H α w * Λ.col H β w =
    (hPart α * D.siteVal (zPart α) (Λ.lab w).1 * (hPart β * D.siteVal (zPart β) (Λ.lab w).1)) * H w ^ (hPart α - 1 + (hPart β - 1)) := by
  rw [Λ.col_eq, Λ.col_eq, pow_add]; ring

theorem Space.memLp_col (hH : MemLp H 400 Λ.P) {α : Ix J e e'} (hα : Finsupp.degree α ≤ 49) : MemLp (Λ.col H α) 2 Λ.P := by
  refine (memLp_two_iff_integrable_sq ((Λ.aestronglyMeasurable_site fun ij => hPart α * D.siteVal (zPart α) ij).mul (hH.aestronglyMeasurable.pow (hPart α - 1)))).2 ?_
  have h1 := hPart_le α
  refine (Λ.integrable_site_pow hH (fun ij => hPart α * D.siteVal (zPart α) ij * (hPart α * D.siteVal (zPart α) ij)) (k := hPart α - 1 + (hPart α - 1)) (by omega)).congr (ae_of_all _ fun w => ?_)
  change _ = Λ.col H α w ^ 2
  rw [sq, Λ.col_mul_col H]

theorem Space.integrable_col_mul_col (hH : MemLp H 400 Λ.P) {α β : Ix J e e'} (hα : Finsupp.degree α ≤ 49) (hβ : Finsupp.degree β ≤ 49) :
    Integrable (fun w => Λ.col H α w * Λ.col H β w) Λ.P := (Λ.memLp_col hH hα).integrable_mul (Λ.memLp_col hH hβ)

theorem degree_of_idxR (γ : s.idxR) : Finsupp.degree (γ : Ix J e e') ≤ 49 := ((mem_orders.1 (s.mem_idxR.1 γ.2).1).2).trans (by norm_num)

/-! ### The Gram matrix and the projection -/

/-- `C(H)^* C(H) b = M(H) b` -/
theorem Space.colAdj_colMap (hH : MemLp H 400 Λ.P) (b : s.idxR → ℝ) : Λ.colAdj s H (Λ.colMap s H b) = (Λ.gram s H).mulVec b := by
  funext γ
  have h1 : ∀ γ' : s.idxR, Integrable (fun w => Λ.col H γ w * Λ.col H γ' w * b γ') Λ.P := fun γ' =>
    (Λ.integrable_col_mul_col hH (degree_of_idxR s γ) (degree_of_idxR s γ')).mul_const _
  rw [Space.colAdj, Matrix.mulVec, dotProduct]
  simp only [Space.gram, ← integral_mul_const]
  rw [← integral_finsetSum _ fun γ' _ => h1 γ']
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change Λ.col H γ w * Λ.colMap s H b w = _
  rw [Space.colMap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Space.memLp_colMap (hH : MemLp H 400 Λ.P) (b : s.idxR → ℝ) : MemLp (Λ.colMap s H b) 2 Λ.P :=
  memLp_finsetSum _ fun γ _ => (Λ.memLp_col hH (degree_of_idxR s γ)).const_mul (b γ)

/-- `⟨b, C^* g⟩ = ⟨C b, g⟩` -/
theorem Space.sum_mul_colAdj (hH : MemLp H 400 Λ.P) {g : Λ.Ω → ℝ} (hg : MemLp g 2 Λ.P) (b : s.idxR → ℝ) :
    ∑ γ, b γ * Λ.colAdj s H g γ = ∫ w, Λ.colMap s H b w * g w ∂Λ.P := by
  have h1 : ∀ γ : s.idxR, Integrable (fun w => b γ * (Λ.col H γ w * g w)) Λ.P := fun γ => ((Λ.memLp_col hH (degree_of_idxR s γ)).integrable_mul hg).const_mul _
  simp only [Space.colAdj, ← integral_const_mul]
  rw [← integral_finsetSum _ fun γ _ => h1 γ]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  change _ = Λ.colMap s H b w * g w
  rw [Space.colMap, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Space.gram_form (hH : MemLp H 400 Λ.P) (b : s.idxR → ℝ) : ∑ γ, b γ * (Λ.gram s H).mulVec b γ = ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P := by
  rw [← Λ.colAdj_colMap s hH, Λ.sum_mul_colAdj s hH (Λ.memLp_colMap s hH b)]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only [sq])

/-- the lower bound of the Gram matrix in the form used for linear systems -/
theorem Space.form_of_gram (hH : MemLp H 400 Λ.P) {c : ℝ} (hG : ∀ b : s.idxR → ℝ, c * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P) (b : s.idxR → ℝ) :
    c * ∑ γ, b γ ^ 2 ≤ ∑ γ, b γ * (Λ.gram s H).mulVec b γ := (hG b).trans_eq (Λ.gram_form s hH b).symm

variable {c : ℝ}

open Classical in
/-- `C(H)^* P(H) g = C(H)^* g` -/
theorem Space.colAdj_proj (hH : MemLp H 400 Λ.P) (hc : 0 < c) (hG : ∀ b : s.idxR → ℝ, c * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P) (g : Λ.Ω → ℝ) :
    Λ.colAdj s H (Λ.proj s H g) = Λ.colAdj s H g := by
  rw [Space.proj, Λ.colAdj_colMap s hH]
  exact mulVec_inv hc (Λ.form_of_gram s hH hG) _

open Classical in
/-- `P(H) C(H) b = C(H) b` -/
theorem Space.proj_colMap (hH : MemLp H 400 Λ.P) (hc : 0 < c) (hG : ∀ b : s.idxR → ℝ, c * ∑ γ, b γ ^ 2 ≤ ∫ w, Λ.colMap s H b w ^ 2 ∂Λ.P) (b : s.idxR → ℝ) :
    Λ.proj s H (Λ.colMap s H b) = Λ.colMap s H b := by
  rw [Space.proj, Λ.colAdj_colMap s hH]
  exact congrArg (Λ.colMap s H) (inv_mulVec hc (Λ.form_of_gram s hH hG) b)

theorem Space.colMap_add (H : Λ.Ω → ℝ) (b b' : s.idxR → ℝ) (w : Λ.Ω) : Λ.colMap s H (b + b') w = Λ.colMap s H b w + Λ.colMap s H b' w := by
  simp only [Space.colMap, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem Space.colMap_smul (H : Λ.Ω → ℝ) (r : ℝ) (b : s.idxR → ℝ) (w : Λ.Ω) : Λ.colMap s H (r • b) w = r * Λ.colMap s H b w := by
  simp only [Space.colMap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem Space.colAdj_add (hH : MemLp H 400 Λ.P) {g g' : Λ.Ω → ℝ} (hg : MemLp g 2 Λ.P) (hg' : MemLp g' 2 Λ.P) : Λ.colAdj s H (g + g') = Λ.colAdj s H g + Λ.colAdj s H g' := by
  funext γ
  have h1 := (Λ.memLp_col hH (degree_of_idxR s γ)).integrable_mul hg
  have h2 := (Λ.memLp_col hH (degree_of_idxR s γ)).integrable_mul hg'
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) (integral_add h1 h2)
  change Λ.col H γ w * (g w + g' w) = Λ.col H γ w * g w + Λ.col H γ w * g' w
  ring

theorem Space.colAdj_smul (H : Λ.Ω → ℝ) (r : ℝ) (g : Λ.Ω → ℝ) : Λ.colAdj s H (r • g) = r • Λ.colAdj s H g := by
  funext γ
  rw [Pi.smul_apply, smul_eq_mul, Space.colAdj, Space.colAdj, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

open Classical in
theorem Space.proj_add (hH : MemLp H 400 Λ.P) {g g' : Λ.Ω → ℝ} (hg : MemLp g 2 Λ.P) (hg' : MemLp g' 2 Λ.P) (w : Λ.Ω) :
    Λ.proj s H (g + g') w = Λ.proj s H g w + Λ.proj s H g' w := by
  rw [Space.proj, Λ.colAdj_add s hH hg hg', Matrix.mulVec_add, Λ.colMap_add]; rfl

open Classical in
theorem Space.proj_smul (H : Λ.Ω → ℝ) (r : ℝ) (g : Λ.Ω → ℝ) (w : Λ.Ω) : Λ.proj s H (r • g) w = r * Λ.proj s H g w := by
  rw [Space.proj, Λ.colAdj_smul, Matrix.mulVec_smul, Λ.colMap_smul]; rfl

/-! ### Uniform bounds: the constants do not depend on `t`, `Ccut` or the label space -/

theorem top400_nonneg (D : Data J e e') : 0 ≤ D.top400 := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg

variable {Λ s}

theorem IsLast.memLp {cs Ccut t : ℝ} (h : IsLast Λ s cs Ccut t H) : MemLp H 400 Λ.P :=
  memLp_iff_eLpNorm_of_isFiniteMeasure.2 (h.norm400.trans_lt ENNReal.ofReal_lt_top)

theorem IsLast.cutL_nonneg {cs Ccut t : ℝ} (h : IsLast Λ s cs Ccut t H) : 0 ≤ EndText.cutL Ccut t := by
  obtain ⟨w, hw⟩ := h.sup.exists
  have := (abs_nonneg _).trans hw
  linarith

variable (Λ) in
/-- a position within `R` of `F` -/
theorem Space.near_F {R : ℝ} (hR : 0 ≤ R) (hm : AEStronglyMeasurable H Λ.P) (h : ∀ᵐ w ∂Λ.P, |H w - Λ.F w| ≤ R) :
    (∀ᵐ w ∂Λ.P, |H w| ≤ R + ∑ ij, |nodeF D.h D.S D.S' ij|) ∧ MemLp H 400 Λ.P ∧ eLpNorm H 400 Λ.P ≤ ENNReal.ofReal (R + ∑ ij, |nodeF D.h D.S D.S' ij|) := by
  have h0 : ∀ᵐ w ∂Λ.P, |H w| ≤ R + ∑ ij, |nodeF D.h D.S D.S' ij| := h.mono fun w hw => by
    have h1 : |Λ.F w| ≤ ∑ ij, |nodeF D.h D.S D.S' ij| := Finset.single_le_sum (f := fun ij => |nodeF D.h D.S D.S' ij|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (Λ.lab w).1)
    calc |H w| = |(H w - Λ.F w) + Λ.F w| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hw h1)
  have h2 : eLpNorm H 400 Λ.P ≤ ENNReal.ofReal (R + ∑ ij, |nodeF D.h D.S D.S' ij|) := by
    refine (eLpNorm_le_of_ae_bound hm h0).trans_eq ?_
    rw [measure_univ, ENNReal.one_rpow, one_mul]
  exact ⟨h0, memLp_iff_eLpNorm_of_isFiniteMeasure.2 (h2.trans_lt ENNReal.ofReal_lt_top), h2⟩

/-- the moments of the columns and of the monomials of order at most 49 -/
theorem exists_moment_bound (D : Data J e e') {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : D.Space) (H : Λ.Ω → ℝ), MemLp H 400 Λ.P → eLpNorm H 400 Λ.P ≤ ENNReal.ofReal K →
    (∀ α β : Ix J e e', Finsupp.degree α ≤ 49 → Finsupp.degree β ≤ 49 → |∫ w, Λ.col H α w * Λ.col H β w ∂Λ.P| ≤ C) ∧
    ∀ α : Ix J e e', Finsupp.degree α ≤ 49 → √(∫ w, Λ.col H α w ^ 2 ∂Λ.P) ≤ C ∧ |∫ w, monomialAt α (Λ.pos H w) ∂Λ.P| ≤ C := by
  obtain ⟨C₁, h1, hC₁⟩ := exists_site_bound D
  have h0 : 0 ≤ C₁ := zero_le_one.trans h1
  obtain ⟨G, hG, pw⟩ : ∃ G : ℝ, 1 ≤ G ∧ ∀ k ≤ 96, K ^ k ≤ G := by
    have h3 : 1 ≤ 1 + K := le_add_of_nonneg_right hK
    exact ⟨(1 + K) ^ 96, one_le_pow₀ h3, fun k hk => (pow_le_pow_left₀ hK (le_add_of_nonneg_left zero_le_one) _).trans (pow_le_pow_right₀ h3 hk)⟩
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have h11 : C₁ ≤ C₁ * C₁ := le_mul_of_one_le_left h0 h1
  have hC0 : 1 ≤ C₁ * C₁ * G := one_le_mul_of_one_le_of_one_le (h1.trans h11) hG
  refine ⟨C₁ * C₁ * G, zero_le_one.trans hC0, fun Λ H hH hK' => ?_⟩
  have h2 : ∀ α β : Ix J e e', Finsupp.degree α ≤ 49 → Finsupp.degree β ≤ 49 → |∫ w, Λ.col H α w * Λ.col H β w ∂Λ.P| ≤ C₁ * C₁ * G := fun α β hα hβ => by
    simp only [Λ.col_mul_col H]
    have a1 := hPart_le α
    have a2 := hPart_le β
    refine (Λ.abs_integral_site_pow_le hH hK hK' (c := fun ij => hPart α * D.siteVal (zPart α) ij * (hPart β * D.siteVal (zPart β) ij)) (C := C₁ * C₁) (mul_nonneg h0 h0) (fun ij => ?_)
      (k := hPart α - 1 + (hPart β - 1)) (by omega)).trans (mul_le_mul_of_nonneg_left (pw _ (by omega)) (mul_nonneg h0 h0))
    rw [abs_mul]; exact mul_le_mul (hC₁ α hα ij).2 (hC₁ β hβ ij).2 (abs_nonneg _) h0
  refine ⟨h2, fun α hα => ⟨?_, ?_⟩⟩
  · have h3 : ∫ w, Λ.col H α w ^ 2 ∂Λ.P ≤ C₁ * C₁ * G := by simpa only [sq] using (le_abs_self _).trans (h2 α α hα hα)
    exact Real.sqrt_le_iff.2 ⟨zero_le_one.trans hC0, h3.trans (by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans hC0) hC0)⟩
  · simp only [Λ.monomialAt_pos]
    have a1 := hPart_le α
    refine (Λ.abs_integral_site_pow_le hH hK hK' (c := fun ij => D.siteVal (zPart α) ij) (C := C₁) h0 (fun ij => (hC₁ α hα ij).1) (k := hPart α) (by omega)).trans ?_
    exact mul_le_mul h11 (pw _ (by omega)) (pow_nonneg hK _) (mul_nonneg h0 h0)

/-- the columns are at most `C (1+M)^48` where `|H| ≤ M` -/
theorem exists_col_sup (D : Data J e e') : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Λ : D.Space) (H : Λ.Ω → ℝ) (w : Λ.Ω) (M : ℝ), |H w| ≤ M → ∀ α : Ix J e e', Finsupp.degree α ≤ 49 →
    |Λ.col H α w| ≤ C * (1 + M) ^ 48 := by
  obtain ⟨C₁, h1, hC₁⟩ := exists_site_bound D
  refine ⟨C₁, h1, fun Λ H w M hM α hα => ?_⟩
  have M0 : 0 ≤ M := (abs_nonneg _).trans hM
  have a1 := hPart_le α
  rw [Λ.col_eq, abs_mul, abs_pow]
  refine mul_le_mul (hC₁ α hα _).2 ?_ (pow_nonneg (abs_nonneg _) _) (zero_le_one.trans h1)
  exact (pow_le_pow_left₀ (abs_nonneg _) (hM.trans (le_add_of_nonneg_left zero_le_one)) _).trans (pow_le_pow_right₀ (le_add_of_nonneg_right M0) (by omega))

/-- powers of `1 + 2L` are at most `𝒫` -/
theorem exists_pow_le_cP (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Ccut t : ℝ, 0 ≤ EndText.cutL Ccut t → C₁ * (1 + 2 * EndText.cutL Ccut t) ^ n ≤ cP Ccut t C := by
  obtain ⟨B, hB, hB1⟩ : ∃ B : ℝ, B = 2 ^ n ∧ (1 : ℝ) ≤ B := ⟨_, rfl, one_le_pow₀ one_le_two⟩
  have h0 : 0 ≤ C₁ * B := mul_nonneg (zero_le_one.trans hC₁) (zero_le_one.trans hB1)
  refine ⟨max (C₁ * B) n, h0.trans (le_max_left _ _), fun Ccut t hL => ?_⟩
  have h1 : 1 ≤ 1 + EndText.cutL Ccut t := le_add_of_nonneg_right hL
  have h2 : (1 + 2 * EndText.cutL Ccut t) ^ n ≤ B * (1 + EndText.cutL Ccut t) ^ n := by
    rw [hB, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have h3 : (1 + EndText.cutL Ccut t) ^ n ≤ (1 + EndText.cutL Ccut t) ^ (max (C₁ * B) (n : ℝ)) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _)
  calc C₁ * (1 + 2 * EndText.cutL Ccut t) ^ n ≤ C₁ * (B * (1 + EndText.cutL Ccut t) ^ n) := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hC₁)
    _ = C₁ * B * (1 + EndText.cutL Ccut t) ^ n := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul (le_max_left _ _) h3 (pow_nonneg (zero_le_one.trans h1) _) (h0.trans (le_max_left _ _))

/-- in the region before first contact the columns are at most `𝒫` -/
theorem exists_col_cP (D : Data J e e') : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : D.Selection) (cs Ccut t : ℝ) (Λ : D.Space) (H : Λ.Ω → ℝ), IsLast Λ s cs Ccut t H →
    ∀ α : Ix J e e', Finsupp.degree α ≤ 49 → ∀ᵐ w ∂Λ.P, |Λ.col H α w| ≤ cP Ccut t C := by
  obtain ⟨C₁, h1, hC₁⟩ := exists_col_sup D
  obtain ⟨C, hC, h2⟩ := exists_pow_le_cP C₁ h1 48
  refine ⟨C, hC, fun s cs Ccut t Λ H hH α hα => ?_⟩
  filter_upwards [hH.sup] with w hw
  exact (hC₁ Λ H w _ hw α hα).trans (h2 Ccut t hH.cutL_nonneg)

end Data

end SGF.SlowText

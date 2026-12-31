module
public import SinkhornGradientFlow.Independent.BridgeDefs
public import SinkhornGradientFlow.Determinants.RepeatedEntries
public import SinkhornGradientFlow.Determinants.DividedDifference
public import SinkhornGradientFlow.Determinants.SmoothKernel
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Calculus.LocalExtr.Rolle

/-! # The divided heat determinants as the endpoints merge

For N246, `coalescing_limit` (manuscript l. 11445–11460): the limit of `det [g_s(z_i - y_j)] / Δ(Y)` and a
Gaussian bound for it -/

@[expose] public section
open MeasureTheory ProbabilityTheory TauCeti Real Polynomial Filter Topology Set SGF
open scoped ENNReal NNReal Nat unitInterval
noncomputable section
namespace SGF.BridgeText

variable {l : ℕ}

/-- **Mean value theorem for divided differences.** A copy of `SGF.exists_divDiff_eq`
(`Determinants/DividedDifference.lean`), which that module does not export -/
theorem exists_divDiff_value {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℝ} {n : ℕ}
    (hs : s.card = n + 1) (hv : InjOn v s) {t : Set ℝ} [t.OrdConnected] (ht : ∀ i ∈ s, v i ∈ t)
    {F : ℕ → ℝ → ℝ} (hF : ∀ k < n, ∀ x ∈ t, HasDerivAt (F k) (F (k + 1) x) x) :
    ∃ ξ ∈ t, divDiff s v (F 0) = F n ξ / n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs
    exact ⟨v i, ht i (by simp), by simp [divDiff]⟩
  set P := Lagrange.interpolate s v fun i => F 0 (v i) with hP
  have hdeg : P.degree < s.card := Lagrange.degree_interpolate_lt _ hv
  have hev : ∀ i ∈ s, P.eval (v i) = F 0 (v i) := fun i hi =>
    Lagrange.eval_interpolate_at_node _ hv hi
  have hc : divDiff s v (F 0) = P.coeff n := by
    have := Lagrange.coeff_eq_sum hv hdeg
    rw [hs, Nat.add_sub_cancel] at this
    rw [this, divDiff]
    exact Finset.sum_congr rfl fun i hi => by rw [hev i hi]
  obtain ⟨Z', hZt, hZ0, hcard⟩ := TauCeti.exists_card_le_card_add_of_hasDerivAt (t := t)
    (F := fun k x => F k x - (Polynomial.derivative^[k] P).eval x) (k := n) (Z := s.image v)
    (fun x hx => ((hF 0 hn x hx).continuousAt.sub (Polynomial.hasDerivAt _ _).continuousAt).continuousWithinAt)
    (fun k hk x hx => by
      have := (hF k hk x (interior_subset hx)).sub
        ((Polynomial.derivative^[k] P).hasDerivAt x)
      rwa [← Function.iterate_succ_apply' Polynomial.derivative k P] at this)
    (by simpa using ht) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      simp [hev i hi])
  rw [Finset.card_image_of_injOn hv, hs] at hcard
  obtain ⟨ξ, hξ⟩ := Finset.card_pos.1 (show 0 < Z'.card by omega)
  refine ⟨ξ, hZt ξ hξ, ?_⟩
  have h1 : F n ξ = (Polynomial.derivative^[n] P).eval ξ := sub_eq_zero.1 (hZ0 ξ hξ)
  have hnat : P.natDegree ≤ n := by
    rw [hs] at hdeg
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun N hN => (Polynomial.degree_lt_iff_coeff_zero P (n + 1)).1 hdeg N hN
  have h2 : (Polynomial.derivative^[n] P).natDegree = 0 := by
    have := Polynomial.natDegree_iterate_derivative P n
    omega
  rw [h1, Polynomial.eq_C_of_natDegree_eq_zero h2, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hc, nsmul_eq_mul]
  field_simp

/-- the derivatives of the heat kernel in the endpoint -/
theorem iteratedDeriv_heat {s : ℝ} (hs : 0 < s) (j : ℕ) (x y : ℝ) :
    iteratedDeriv j (fun y => heatKernel s (x - y)) y =
      heatKernel s (x - y) * ((√s)⁻¹ ^ j * aeval ((x - y) / √s) (hermite j)) := by
  have r : (0 : ℝ) < √s := sqrt_pos.2 hs
  set h : ℝ → ℝ := fun u => exp (-(u ^ 2 / 2)) with hh
  have e : (fun y => heatKernel s (x - y)) = fun y => (√(2 * π * s))⁻¹ * h ((√s)⁻¹ * (y - x)) := by
    funext y
    have : -(x - y) ^ 2 / (2 * s) = -(((√s)⁻¹ * (y - x)) ^ 2 / 2) := by
      rw [mul_pow, inv_pow, sq_sqrt hs.le]
      field_simp
      ring
    simp only [heatKernel, hh, this]
  have hc : ContDiff ℝ j h := by rw [hh]; fun_prop
  have d : iteratedDeriv j (fun y => h ((√s)⁻¹ * (y - x))) y =
      (√s)⁻¹ ^ j * iteratedDeriv j h ((√s)⁻¹ * (y - x)) := by
    have t := iteratedDeriv_comp_sub_const j (fun z => h ((√s)⁻¹ * z)) x
    rw [show (fun y => h ((√s)⁻¹ * (y - x))) = fun z => (fun z => h ((√s)⁻¹ * z)) (z - x) from rfl, t]
    exact congrFun (iteratedDeriv_comp_const_mul (n := j) (f := h) hc (√s)⁻¹) (y - x)
  have H : iteratedDeriv j h ((√s)⁻¹ * (y - x)) =
      (-1 : ℝ) ^ j * aeval ((√s)⁻¹ * (y - x)) (hermite j) * h ((√s)⁻¹ * (y - x)) := by
    rw [iteratedDeriv_eq_iterate]
    exact deriv_gaussian_eq_hermite_mul_gaussian j _
  have neg : (-1 : ℝ) ^ j * aeval ((√s)⁻¹ * (y - x)) (hermite j) = aeval ((x - y) / √s) (hermite j) := by
    have p (n : ℕ) (u : ℝ) : aeval (-u) (hermite n) = (-1 : ℝ) ^ n * aeval u (hermite n) := by
      have a := hermite_eq_deriv_gaussian n (-u)
      have b := hermite_eq_deriv_gaussian n u
      have even : (fun y : ℝ => exp (-(y ^ 2 / 2))) = fun y => exp (-((-y) ^ 2 / 2)) := by
        funext y
        rw [neg_sq]
      have c : deriv^[n] (fun y : ℝ => exp (-(y ^ 2 / 2))) (-u) =
          (-1 : ℝ) ^ n * deriv^[n] (fun y : ℝ => exp (-(y ^ 2 / 2))) u := by
        have k := iteratedDeriv_comp_neg n (fun y : ℝ => exp (-(y ^ 2 / 2))) u
        rw [← even, iteratedDeriv_eq_iterate, smul_eq_mul] at k
        have sq1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [k, ← mul_assoc, sq1, one_mul]
      rw [a, b, c, neg_sq]
      ring
    have q : (x - y) / √s = -((√s)⁻¹ * (y - x)) := by
      rw [div_eq_inv_mul]
      ring
    rw [q, p]
  rw [e, iteratedDeriv_const_mul_field, d, H, neg]
  have e' := congrFun e y
  rw [e']
  ring

theorem vander_eq_prod_Iio (z : Fin l → ℝ) : vander z = ∏ j, ∏ i ∈ Finset.Iio j, (z j - z i) := by
  unfold vander
  exact Finset.prod_comm' fun i j => by simp

theorem vander_scale (z : Fin l → ℝ) (b c : ℝ) :
    vander (fun i => c * (z i - b)) = vander z * ∏ j : Fin l, c ^ (j : ℕ) := by
  rw [vander_eq_prod_Iio, vander_eq_prod_Iio, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e (i : Fin l) : c * (z j - b) - c * (z i - b) = (z j - z i) * c := by ring
  simp only [e, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]

theorem vander_pos {Y : Fin l → ℝ} (h : StrictMono Y) : 0 < vander Y :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj => sub_pos.2 (h (Finset.mem_Ioi.1 hj))

theorem continuous_vander : Continuous (vander (l := l)) := by
  unfold vander
  fun_prop

theorem entryOrder_injective {X : Fin l → ℝ} (h : Function.Injective X) (i : Fin l) : entryOrder X i = 0 := by
  rw [entryOrder, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun j _ c => c.1.ne (h c.2)

theorem groupDiff_injective {X : Fin l → ℝ} (h : Function.Injective X) (x : Fin l → ℝ) : groupDiff X x = 1 := by
  rw [groupDiff]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Finset.filter_eq_empty_iff.2 fun j _ c => c.1.ne (h c.2), Finset.prod_empty]

theorem entryOrder_const (b : ℝ) (j : Fin l) : entryOrder (fun _ => b) j = (j : ℕ) := by
  rw [entryOrder, ← Fin.card_Iio j]
  congr 1
  ext h
  simp

theorem groupDiff_const (b : ℝ) (Y : Fin l → ℝ) : groupDiff (fun _ => b) Y = vander Y := by
  rw [groupDiff, vander_eq_prod_Iio]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr ?_ fun _ _ => rfl
  ext h
  simp

/-- the Gaussian heat matrix -/
def heatMat (s : ℝ) (z Y : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ := .of fun i j => heatKernel s (z i - Y j)

/-- the limit of one divided determinant -/
def heatLim (s b : ℝ) (z : Fin l → ℝ) : ℝ :=
  vander z * (∏ i, heatKernel s (z i - b)) / ∏ j : Fin l, ((Nat.factorial j : ℝ) * s ^ (j : ℕ))

theorem contDiff_heat (s : ℝ) (N : ℕ) : ContDiff ℝ N fun p : ℝ × ℝ => heatKernel s (p.1 - p.2) := by
  unfold heatKernel
  fun_prop

/-- **l. 11445-11455** -/
theorem tendsto_heat_div {s : ℝ} (hs : 0 < s) (b : ℝ) (z : Fin l → ℝ) :
    Tendsto (fun Y => (heatMat s z Y).det / vander Y) (𝓝[{Y | StrictMono Y}] fun _ => b) (𝓝 (heatLim s b z)) := by
  by_cases hz : Function.Injective z
  swap
  · obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.1 hz
    have v : vander z = 0 := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact Finset.prod_eq_zero (Finset.mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_Ioi.2 h) (by rw [e, sub_self]))
      · exact Finset.prod_eq_zero (Finset.mem_univ j)
          (Finset.prod_eq_zero (Finset.mem_Ioi.2 h) (by rw [e, sub_self]))
    have d (Y : Fin l → ℝ) : (heatMat s z Y).det = 0 :=
      Matrix.det_zero_of_row_eq ne (funext fun m => by simp [heatMat, e])
    simp only [d, zero_div, heatLim, v, zero_mul]
    exact tendsto_const_nhds
  set J : ℝ → ℝ → ℝ := fun x y => heatKernel s (x - y) with hJ
  have hG (i j : Fin l) : MixedDerivAt (mixedDeriv J) (entryOrder z i) (entryOrder (fun _ : Fin l => b) j) (z i) b :=
    mixedDerivAt_of_contDiff (contDiff_heat s _) _ _
  have h := tendsto_det_div (l := 𝓝[{Y : Fin l → ℝ | StrictMono Y}] fun _ => b) (G := mixedDeriv J)
    (X := z) (Y := fun _ => b) hG (x := fun _ => z) (y := fun Y => Y) tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) (.of_forall fun _ i j ne e => (ne (hz e)).elim)
    (eventually_mem_nhdsWithin.mono fun Y hY i j ne _ => (show StrictMono Y from hY).injective.ne ne)
  simp only [mixedDeriv_zero_zero, groupDiff_injective hz, one_mul, groupDiff_const, entryOrder_injective hz,
    entryOrder_const, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one] at h
  have e : (Matrix.of fun i j : Fin l => mixedDeriv J 0 (j : ℕ) (z i) b).det /
      ∏ j : Fin l, ((j : ℕ)! : ℝ) = heatLim s b z := by
    have r : (0 : ℝ) < √s := sqrt_pos.2 hs
    set u : Fin l → ℝ := fun i => (√s)⁻¹ * (z i - b) with hu
    set P : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun i j => aeval (u i) (hermite j) with hP
    have M : (Matrix.of fun i j : Fin l => mixedDeriv J 0 (j : ℕ) (z i) b) =
        Matrix.diagonal (fun i => heatKernel s (z i - b)) * P * Matrix.diagonal (fun j : Fin l => (√s)⁻¹ ^ (j : ℕ)) := by
      ext i j
      have v : (z i - b) / √s = u i := by rw [hu, div_eq_inv_mul]
      simp only [Matrix.of_apply, mixedDeriv_zero_left, hJ, iteratedDeriv_heat hs, v, hP,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
      ring
    have dP : P.det = vander u := by
      have k := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde u
        (fun j : Fin l => (hermite j).map (algebraMap ℤ ℝ))
        (fun j => by rw [(hermite_monic j).natDegree_map, natDegree_hermite])
        (fun j => (hermite_monic j).map _)
      simp only [eval_map_algebraMap] at k
      exact k.symm.trans (Matrix.det_vandermonde u)
    have sq : (∏ j : Fin l, (√s)⁻¹ ^ (j : ℕ)) * ∏ j : Fin l, (√s)⁻¹ ^ (j : ℕ) = (∏ j : Fin l, s ^ (j : ℕ))⁻¹ := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← mul_pow, ← mul_inv, mul_self_sqrt hs.le, inv_pow]
    rw [M, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, dP, hu, vander_scale,
      heatLim, Finset.prod_mul_distrib]
    have f : (∏ j : Fin l, ((j : ℕ)! : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have g : (∏ j : Fin l, s ^ (j : ℕ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ hs.ne'
    rw [show (∏ i, heatKernel s (z i - b)) * (vander z * ∏ j : Fin l, (√s)⁻¹ ^ (j : ℕ)) *
        ∏ j : Fin l, (√s)⁻¹ ^ (j : ℕ) = (∏ i, heatKernel s (z i - b)) * vander z *
        ((∏ j : Fin l, (√s)⁻¹ ^ (j : ℕ)) * ∏ j : Fin l, (√s)⁻¹ ^ (j : ℕ)) by ring, sq]
    field_simp
  rw [← e]
  exact h

/-- a Hermite polynomial against a Gaussian factor is bounded -/
theorem exists_hermite_bound (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |aeval u (hermite j)| * exp (-(u ^ 2 / 4)) ≤ M := by
  set p : ℝ[X] := (hermite j).map (algebraMap ℤ ℝ) with hp
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k| * (1 + k ! * 4 ^ k),
    Finset.sum_nonneg fun _ _ => by positivity, fun u => ?_⟩
  have e : aeval u (hermite j) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * u ^ k := by
    rw [← eval_map_algebraMap, ← hp, eval_eq_sum_range]
  have mono (k : ℕ) : |u| ^ k * exp (-(u ^ 2 / 4)) ≤ 1 + k ! * 4 ^ k := by
    have e1 : exp (-(u ^ 2 / 4)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have a : |u| ^ k ≤ 1 + (u ^ 2) ^ k := by
      rcases le_total |u| 1 with h | h
      · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
      · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        rw [← sq_abs u, ← pow_mul]
        exact pow_le_pow_right₀ h (by lia)
    have b : (u ^ 2) ^ k * exp (-(u ^ 2 / 4)) ≤ k ! * 4 ^ k := by
      have h := pow_div_factorial_le_exp (u ^ 2 / 4) (by positivity) k
      have f : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
      rw [div_le_iff₀ f, div_pow, div_le_iff₀ (by positivity)] at h
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      refine h.trans_eq ?_
      ring
    calc |u| ^ k * exp (-(u ^ 2 / 4)) ≤ (1 + (u ^ 2) ^ k) * exp (-(u ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right a (exp_pos _).le
      _ = exp (-(u ^ 2 / 4)) + (u ^ 2) ^ k * exp (-(u ^ 2 / 4)) := by ring
      _ ≤ 1 + k ! * 4 ^ k := add_le_add e1 b
  rw [e]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul, abs_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mono k) (abs_nonneg _)

/-- **l. 11456-11460**: the divided determinants are dominated by a Gaussian -/
theorem exists_heat_div_bound (l : ℕ) {s : ℝ} (hs : 0 < s) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z Y : Fin l → ℝ),
    StrictMono Y → (∀ j, |Y j - b| ≤ 1) →
      |(heatMat s z Y).det / vander Y| ≤ C * ∏ i, exp (-(z i - b) ^ 2 / (8 * s)) := by
  have r : (0 : ℝ) < √s := sqrt_pos.2 hs
  have c0 : (0 : ℝ) < (√(2 * π * s))⁻¹ := by
    have : (0 : ℝ) < 2 * π * s := by positivity
    positivity
  choose M M0 hM using exists_hermite_bound
  set K : ℕ → ℝ := fun j => (√(2 * π * s))⁻¹ * ((√s)⁻¹ ^ j * M j) * exp (1 / (4 * s)) / j ! with hK
  have K0 (j : ℕ) : 0 ≤ K j := by
    have := M0 j
    simp only [hK]
    positivity
  refine ⟨l ! * ∏ j : Fin l, K j, mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => K0 _), fun z Y hY bY => ?_⟩
  set A : Matrix (Fin l) (Fin l) ℝ := Matrix.of fun i j =>
    divDiff (Finset.univ.filter fun h => h ≤ j) Y fun y => heatKernel s (z i - y) with hA
  have id : (heatMat s z Y).det / vander Y = A.det := by
    have inj : Function.Injective fun i : Fin l => ((i : ℕ) : ℝ) :=
      fun a c h => Fin.ext (Nat.cast_injective h)
    have h := det_div_groupDiff (fun x y => heatKernel s (x - y)) (fun i : Fin l => ((i : ℕ) : ℝ))
      (fun _ => b) z Y
    rw [groupDiff_injective inj, one_mul, groupDiff_const] at h
    refine h.trans ?_
    congr 1
    ext i j
    have e1 : (Finset.univ.filter fun h : Fin l => h ≤ i ∧ ((h : ℕ) : ℝ) = ((i : ℕ) : ℝ)) = {i} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => inj h.2, fun h => h ▸ ⟨le_rfl, rfl⟩⟩
    have e2 : (Finset.univ.filter fun h : Fin l => h ≤ j ∧ b = b) = Finset.univ.filter fun h => h ≤ j := by
      simp only [and_true]
    simp only [Matrix.of_apply, hA, e1]
    simp [divDiff]
  have entry (i j : Fin l) : |A i j| ≤ K j * exp (-(z i - b) ^ 2 / (8 * s)) := by
    have card : (Finset.univ.filter fun h : Fin l => h ≤ j).card = (j : ℕ) + 1 := by
      rw [show (Finset.univ.filter fun h : Fin l => h ≤ j) = Finset.Iic j by ext a; simp, Fin.card_Iic]
    obtain ⟨ξ, hξ, e⟩ := exists_divDiff_value (s := Finset.univ.filter fun h => h ≤ j) (v := Y) card
      hY.injective.injOn (t := Icc (b - 1) (b + 1))
      (fun m _ => by
        have := abs_le.1 (bY m)
        exact ⟨by linarith, by linarith⟩)
      (F := fun k => iteratedDeriv k fun y => heatKernel s (z i - y))
      (fun k _ x _ => by
        have c : ContDiff ℝ (k + 1 : ℕ) fun y => heatKernel s (z i - y) := by
          unfold heatKernel
          fun_prop
        have d := c.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)
        rw [iteratedDeriv_succ]
        exact (d x).hasDerivAt)
    rw [iteratedDeriv_zero] at e
    simp only [hA, Matrix.of_apply]
    rw [e, iteratedDeriv_heat hs]
    have f : (0 : ℝ) < (j : ℕ)! := by exact_mod_cast Nat.factorial_pos j
    rw [abs_div, abs_of_pos f, hK]
    dsimp only
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ f.le
    set u : ℝ := (z i - ξ) / √s with hu
    have u2 : u ^ 2 = (z i - ξ) ^ 2 / s := by rw [hu, div_pow, sq_sqrt hs.le]
    have split : heatKernel s (z i - ξ) = (√(2 * π * s))⁻¹ * (exp (-(u ^ 2 / 4)) * exp (-(u ^ 2 / 4))) := by
      rw [heatKernel, ← exp_add]
      congr 2
      rw [u2]
      field_simp
      ring
    have far : exp (-(u ^ 2 / 4)) ≤ exp (1 / (4 * s)) * exp (-(z i - b) ^ 2 / (8 * s)) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have q : (ξ - b) ^ 2 ≤ 1 := by
        have h1 := hξ.1
        have h2 := hξ.2
        nlinarith
      have tri : (z i - b) ^ 2 / 2 - 1 ≤ (z i - ξ) ^ 2 := by nlinarith [sq_nonneg (z i - b - 2 * (ξ - b))]
      rw [u2]
      have goal : 1 / (4 * s) + -(z i - b) ^ 2 / (8 * s) - -((z i - ξ) ^ 2 / s / 4) =
          ((z i - ξ) ^ 2 - ((z i - b) ^ 2 / 2 - 1)) / (4 * s) := by
        field_simp
        ring
      have nn : 0 ≤ ((z i - ξ) ^ 2 - ((z i - b) ^ 2 / 2 - 1)) / (4 * s) :=
        div_nonneg (sub_nonneg.2 tri) (by positivity)
      linarith
    have he := hM j u
    have pw : (0 : ℝ) ≤ (√s)⁻¹ ^ (j : ℕ) := by positivity
    calc |heatKernel s (z i - ξ) * ((√s)⁻¹ ^ (j : ℕ) * aeval u (hermite j))|
        = (√(2 * π * s))⁻¹ * ((√s)⁻¹ ^ (j : ℕ) * (|aeval u (hermite j)| * exp (-(u ^ 2 / 4)))) *
            exp (-(u ^ 2 / 4)) := by
          rw [split]
          simp only [abs_mul, abs_of_pos c0, abs_of_pos (exp_pos _), abs_of_nonneg pw]
          ring
      _ ≤ (√(2 * π * s))⁻¹ * ((√s)⁻¹ ^ (j : ℕ) * M j) *
            (exp (1 / (4 * s)) * exp (-(z i - b) ^ 2 / (8 * s))) := by
          have m0 := M0 j
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he pw) c0.le) far
            (exp_pos _).le (mul_nonneg c0.le (mul_nonneg pw m0))
      _ = _ := by ring
  rw [id, Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each (sd : Equiv.Perm (Fin l)) : |Equiv.Perm.sign sd • ∏ i, A (sd i) i| ≤
      (∏ j : Fin l, K j) * ∏ i, exp (-(z i - b) ^ 2 / (8 * s)) := by
    have sg : |Equiv.Perm.sign sd • ∏ i, A (sd i) i| = ∏ i, |A (sd i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign sd) with h | h <;> simp [h, Finset.abs_prod]
    rw [sg, ← Equiv.prod_comp sd (fun i => exp (-(z i - b) ^ 2 / (8 * s))), ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => entry _ _
  refine (Finset.sum_le_sum fun sd _ => each sd).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem integrable_gauss_prod (l : ℕ) {s : ℝ} (hs : 0 < s) (b : ℝ) :
    Integrable fun z : Fin l → ℝ => ∏ i, exp (-(z i - b) ^ 2 / (8 * s)) := by
  have h : Integrable fun x : ℝ => exp (-(x - b) ^ 2 / (8 * s)) := by
    have g := (integrable_exp_neg_mul_sq (b := (8 * s)⁻¹) (inv_pos.2 (by positivity))).comp_sub_right b
    refine g.congr (.of_forall fun x => ?_)
    simp only
    congr 1
    field_simp
  exact Integrable.fintype_prod fun _ => h

end SGF.BridgeText

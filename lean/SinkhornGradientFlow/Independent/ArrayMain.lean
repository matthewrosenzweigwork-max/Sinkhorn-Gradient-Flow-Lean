module

public import SinkhornGradientFlow.Independent.ArrayAssemble
public import SinkhornGradientFlow.Independent.ArrayFamily

/-! # Lemma `ng:lem:code-array` (line 15969): the sites exist -/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti Filter Topology Set SGF Finset Matrix
open scoped ENNReal NNReal InnerProductSpace ContDiff RealInnerProductSpace Nat

noncomputable section

namespace SGF.CodeArr

/-- **the array**: for large transverse dimension and small `η` there are sites forming a code whose
moments of degree at most `32` are close to Gaussian -/
theorem exists_array {J e : ℕ} [NeZero J] (hJ : 2 ≤ J) {v : ZMod J → E (J - 1)} (hv : IsCodeFrame J v)
    (e0 : 0 < e) {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (g : Λ → Fin 5 → ℝ)
    (mom' : ∀ n ≤ 32, ((5 : ℝ) ^ Fintype.card Λ)⁻¹ * ∑ U : Λ → Fin 5, (∑ r, g r (U r)) ^ n = gmom n)
    {p : ℕ} [Fact p.Prime] (p28 : 28 ≤ p) (pe : 28 * p ≤ e)
    (count : J * 24 ^ (J - 1) * 2 * (5 * 5 ^ 25 * Fintype.card Λ ^ 25) * e ^ 25 ≤ p ^ 26)
    (ζ : ℝ) (ζ0 : 0 < ζ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η, 0 < η → η < η₀ → ∃ S : SiteArray J e, S.IsCode v η ∧
      ∀ α : (Fin (J - 1) ⊕ Fin e) →₀ ℕ, α.degree ≤ 32 →
        |∑ i, S.a i * monomialAt α (S.x i) - mom α (fun _ => 1)| ≤ ζ := by
  classical
  obtain ⟨B, B0, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ a : Fin (J - 1) → Fin 33, ∏ b, gmom (a b) ≤ B := by
    have nn : ∀ a : Fin (J - 1) → Fin 33, 0 ≤ ∏ b, gmom (a b) := fun a => prod_nonneg fun b _ => gmom_nonneg _
    have := sum_nonneg fun a (_ : a ∈ (univ : Finset (Fin (J - 1) → Fin 33))) => nn a
    refine ⟨1 + ∑ a : Fin (J - 1) → Fin 33, ∏ b, gmom (a b), by linarith, fun a => ?_⟩
    have := single_le_sum (f := fun a : Fin (J - 1) → Fin 33 => ∏ b, gmom (a b)) (fun a _ => nn a) (mem_univ a)
    linarith
  -- stage one
  obtain ⟨n, cn, pw, w0, pw0, full, low, close⟩ :=
    exists_reference g mom' e e0 (ζ / (2 * B)) (div_pos ζ0 (mul_pos two_pos B0))
  obtain ⟨μ, μ0, μ1, gwpos⟩ := exists_gw_pos
  obtain ⟨i0⟩ : Nonempty (Fin (J - 1)) := ⟨⟨0, by omega⟩⟩
  have At0 : ∀ q : Fin n × Bool, 0 < pw q.1 / 2 := fun q => half_pos (pw0 _)
  have small : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ c b, |η * v c b| < μ := by
    refine eventually_all.2 fun c => eventually_all.2 fun b => ?_
    have h : Continuous fun η : ℝ => |η * v c b| := (continuous_id.mul continuous_const).abs
    have : Tendsto (fun η : ℝ => |η * v c b|) (𝓝 0) (𝓝 0) := by simpa using h.tendsto 0
    exact this.eventually_lt_const μ0
  have near := eventually_ref v (smom pw w0) ζ ζ0 B B0 hB close
  obtain ⟨η₀, η00, hη⟩ := Metric.eventually_nhds_iff.1 (small.and near)
  refine ⟨η₀, η00, fun η η0 ηη => ?_⟩
  obtain ⟨sm, nr⟩ := hη (show dist η 0 < η₀ by rwa [Real.dist_eq, sub_zero, abs_of_pos η0])
  have wsm : ∀ c b, |η * v c b| < 1 := fun c b => (sm c b).trans_le μ1
  -- the conditions on the positions
  have c1 : ∀ᶠ Z in 𝓝 (fun _ : ZMod J × Half i0 => pm w0), ∀ (h : ZMod J × Half i0) q,
      0 < (datOf i0 v η (pm w0) (fun q => pw q.1 / 2) Z).A h q := by
    refine eventually_all.2 fun h => eventually_all.2 fun q =>
      (continuousAt_A i0 v η full h q).eventually_const_lt ?_
    exact lt_of_lt_of_eq (At0 q) (congrFun (datOf_A_ref i0 v η (pm w0) (fun q => pw q.1 / 2) h) q).symm
  have c2 : ∀ᶠ Z in 𝓝 (fun _ : ZMod J × Half i0 => pm w0), ∀ h : ZMod J × Half i0,
      (Phi ex24 (Z h) * (Phi ex24 (Z h))ᵀ).det ≠ 0 := by
    refine eventually_all.2 fun h => ?_
    have c : Continuous fun Z : ZMod J × Half i0 → Fin n × Bool → Fin e → ℝ => Phi ex24 (Z h) :=
      (continuous_Phi ex24).comp (continuous_apply h)
    exact (c.matrix_mul c.matrix_transpose).matrix_det.continuousAt.eventually_ne full
  have c3 : ∀ᶠ Z in 𝓝 (fun _ : ZMod J × Half i0 => pm w0), ∀ α : Fin (J - 1) ⊕ Fin e → Fin 33,
      |totalOf i0 v η (pm w0) (fun q => pw q.1 / 2) Z (Finsupp.equivFunOnFinite.symm fun s => (α s : ℕ))
        - refOf v (smom pw w0) η α| < ζ / 4 := by
    refine eventually_all.2 fun α => ?_
    refine (((continuousAt_total i0 v η full _).sub continuousAt_const).abs).eventually_lt_const ?_
    change |totalOf i0 v η (pm w0) (fun q => pw q.1 / 2) (fun _ => pm w0)
      (Finsupp.equivFunOnFinite.symm fun s => (α s : ℕ)) - refOf v (smom pw w0) η α| < ζ / 4
    rw [total_ref pw w0 wsm, sub_self, abs_zero]; linarith
  have Fj0 : Data.jetPoly (datOf i0 v η (pm w0) (fun q => pw q.1 / 2) fun _ => pm w0) ≠ 0 := by
    refine jetPoly_ne_zero _ p28 pe ?_
    change Fintype.card ((ZMod J × Half i0) × (Fin n × Bool)) ≤ p ^ 26
    refine le_trans ?_ count
    have half : Fintype.card (Half i0) ≤ 24 ^ (J - 1) :=
      (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    have e1 : (5 * (e * Fintype.card Λ)) ^ 25 = 5 ^ 25 * Fintype.card Λ ^ 25 * e ^ 25 := by
      rw [mul_pow, mul_pow]; ring
    rw [e1] at cn
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin,
      Fintype.card_bool]
    calc J * Fintype.card (Half i0) * (n * 2)
        ≤ J * 24 ^ (J - 1) * (5 * (5 ^ 25 * Fintype.card Λ ^ 25 * e ^ 25) * 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ half) (Nat.mul_le_mul_right _ cn)
      _ = J * 24 ^ (J - 1) * 2 * (5 * 5 ^ 25 * Fintype.card Λ ^ 25) * e ^ 25 := by ring
  have curry : Continuous fun x : (ZMod J × Half i0) × (Fin n × Bool) × Fin e → ℝ => fun g q l => x (g, q, l) :=
    continuous_pi fun g => continuous_pi fun q => continuous_pi fun l => continuous_apply _
  have Un := curry.continuousAt.preimage_mem_nhds
    (x := fun t : (ZMod J × Half i0) × (Fin n × Bool) × Fin e => pm w0 t.2.1 t.2.2) (c1.and (c2.and c3))
  obtain ⟨x, xU, hx⟩ := exists_near_eval_ne (mul_ne_zero (injPoly_ne_zero i0 e0) Fj0) _ Un
  obtain ⟨h1, h2, h3⟩ := xU
  have Zinj := injective_of_injPoly (i0 := i0) (x := x) fun h =>
    hx ((map_mul _ _ _).trans (by rw [h, zero_mul]))
  have hxj : MvPolynomial.eval x
      (datOf i0 v η (pm w0) (fun q => pw q.1 / 2) fun _ => pm w0).jetPoly ≠ 0 := fun h =>
    hx ((map_mul _ _ _).trans (by rw [h, mul_zero]))
  obtain ⟨D, hD⟩ : ∃ D, D = datOf i0 v η (pm w0) (fun q => pw q.1 / 2) fun g q l => x (g, q, l) := ⟨_, rfl⟩
  have jets : Function.Surjective (jetMat fun r : D.Grp × (Fin n × Bool) => fun s => D.y r.1 r.2 s).mulVec := by
    subst hD
    have e' : (fun r : (ZMod J × Half i0) × (Fin n × Bool) => fun s =>
          (datOf i0 v η (pm w0) (fun q => pw q.1 / 2) fun g q l => x (g, q, l)).y r.1 r.2 s)
        = Data.ysub (datOf i0 v η (pm w0) (fun q => pw q.1 / 2) fun _ => pm w0) x := by
      funext r s
      rcases s with b | l <;> rfl
    refine e' ▸ surjective_of_det fun d => hxj ?_
    exact (Data.eval_jetPoly (D := datOf i0 v η (pm w0) (fun q => pw q.1 / 2) fun _ => pm w0) x).trans d
  have good : D.Good (smom pw w0) := by
    subst hD
    exact
      { small := wsm
        wpos := fun c b k => gwpos _ (sm c b) k
        Apos := h1
        full := fun g => surjective_of_det (h2 g)
        mom := fun g β hβ => by
          have le : ∀ l, β l < 25 := fun l =>
            Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)).trans hβ)
          obtain ⟨κ, hκ⟩ : ∃ κ : Idx24 e, ex24 κ = β := ⟨⟨fun l => ⟨β l, le l⟩, hβ⟩, rfl⟩
          have s := congrFun (solveW_moments (h2 g) (fun q => pw q.1 / 2) (Phi ex24 (pm w0) *ᵥ fun q => pw q.1 / 2)) κ
          have a : ∀ (z : Fin n × Bool → Fin e → ℝ) (A : Fin n × Bool → ℝ),
              (Phi ex24 z *ᵥ A) κ = ∑ q, A q * ∏ l, z q l ^ β l := fun z A => by
            rw [← hκ]; exact sum_congr rfl fun q _ => mul_comm _ _
          rw [a, a, sum_pm] at s
          exact s
        odd := fun β hβ => smom_odd _ _ hβ
        low := low }
  have Dv : D.v = v := by rw [hD]; rfl
  have Dη : D.η = η := by rw [hD]; rfl
  have DZ : ∀ g : D.Grp, Function.Injective (D.Z g) := by
    subst hD
    exact Zinj
  refine ⟨D.arr, ?_, fun α hα => ?_⟩
  · have := isCode_arr hJ D good (Dv ▸ hv) (Dη ▸ η0) DZ jets
    rwa [Dv, Dη] at this
  · have le : ∀ s, α s < 33 := fun s => Nat.lt_succ_of_le ((Finsupp.le_degree s α).trans hα)
    obtain ⟨a, ha⟩ : ∃ a : Fin (J - 1) ⊕ Fin e → Fin 33, α = Finsupp.equivFunOnFinite.symm fun s => (a s : ℕ) :=
      ⟨fun s => ⟨α s, le s⟩, Finsupp.ext fun s => rfl⟩
    have as : ∀ s, (a s : ℕ) = α s := fun s => by rw [ha]; rfl
    have sa : ∑ s, (a s : ℕ) ≤ 32 := by
      simp only [as]
      rw [← Finsupp.degree_eq_sum]; exact hα
    have t1 := h3 a
    have t2 := nr a sa
    have mm : mom α (fun _ => 1) = ∏ s, gmom (a s) := by
      rw [mom_one]; exact prod_congr rfl fun s _ => by rw [as]
    have tt : ∑ i, D.arr.a i * monomialAt α (D.arr.x i)
        = totalOf i0 v η (pm w0) (fun q => pw q.1 / 2) (fun g q l => x (g, q, l)) α := by
      subst hD; rfl
    rw [tt, mm]
    rw [← ha] at t1
    have := abs_sub_le (totalOf i0 v η (pm w0) (fun q => pw q.1 / 2) (fun g q l => x (g, q, l)) α)
      (refOf v (smom pw w0) η a) (∏ s, gmom (a s))
    linarith

end SGF.CodeArr

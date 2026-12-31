module
public import SinkhornGradientFlow.Functional.Lojasiewicz.BlowUp
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local monomialization of real analytic functions

Every nonzero germ of a real analytic function on `ℝ ^ n` becomes a monomial times a nonvanishing
function after composition with each map of a suitable finite covering family. The proof is by
induction on the dimension and on the order in the last variable, with the Weierstrass preparation
theorem, a translation removing the second coefficient, power substitutions, and the blow-up step.
Preparation for the Lojasiewicz gradient inequality used at l. 8270 of the manuscript.
-/

public section

open Filter Topology Set TauCeti

namespace SGF.Lojasiewicz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

theorem not_eventuallyEq_zero_prod {κ : Type*} (s : Finset κ) {f : κ → E → ℝ}
    (hf : ∀ k ∈ s, AnalyticAt ℝ (f k) 0) (hf0 : ∀ k ∈ s, ¬ f k =ᶠ[𝓝 0] 0) :
    ¬ (fun x => ∏ k ∈ s, f k x) =ᶠ[𝓝 0] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro h; simpa using h.self_of_nhds
  | insert k s hk ih =>
    intro h
    simp only [Finset.prod_insert hk] at h
    rcases eventuallyEq_zero_or (hf k (by simp)) (Finset.analyticAt_fun_prod s fun j hj =>
      hf j (by simp [hj])) h with h | h
    · exact hf0 k (by simp) h
    · exact ih (fun j hj => hf j (by simp [hj])) (fun j hj => hf0 j (by simp [hj])) h

theorem Mono.of_prod {κ : Type*} [Fintype κ] {f : κ → (ι → ℝ) → ℝ}
    (hf : ∀ k, AnalyticAt ℝ (f k) 0) (h : Mono fun x => ∏ k, f k x) (k : κ) : Mono (f k) := by
  classical
  refine Mono.of_mul (b := fun x => ∏ j ∈ Finset.univ.erase k, f j x) (hf k)
    (Finset.analyticAt_fun_prod _ fun j _ => hf j) ?_
  have e : (fun x => f k x * ∏ j ∈ Finset.univ.erase k, f j x) = fun x => ∏ j, f j x :=
    funext fun x => Finset.mul_prod_erase _ (fun j => f j x) (Finset.mem_univ k)
  rwa [e]

theorem mon_powMap (β : ι → ℕ) (k : ℕ) (s : ι → SignType) (y : ι → ℝ) :
    mon β (powMap k s y) = mon β (fun i => (s i : ℝ)) * mon (k • β) y := by
  simp only [mon, powMap, mul_pow, Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul, pow_mul]

/-- A Weierstrass polynomial without second coefficient whose coefficients and their relevant
differences are zero or monomials times nonvanishing functions. -/
theorem unif_poly_of_mono {d N : ℕ} (hN0 : N ≠ 0) (hN : ∀ i : Fin d, d - (i : ℕ) ∣ N) (hd : 0 < d) (hV : UnifBelow ι d) {c : Fin d → (ι → ℝ) → ℝ}
    (hc0 : ∀ i, c i 0 = 0) (hlast : ∀ i : Fin d, (i : ℕ) + 1 = d → c i =ᶠ[𝓝 0] 0)
    (hm : ∀ i, c i =ᶠ[𝓝 0] 0 ∨ Mono (c i))
    (hΔ : ∀ i j, (fun x => c i x ^ (N / (d - (i : ℕ))) -
      c j x ^ (N / (d - (j : ℕ)))) =ᶠ[𝓝 0] 0 ∨
        Mono fun x => c i x ^ (N / (d - (i : ℕ))) -
          c j x ^ (N / (d - (j : ℕ))))
    (α : ι → ℕ) {u : (ι → ℝ) × ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hu0 : u 0 ≠ 0) :
    Unif (Mono₂ (ι := ι)) fun p => mon α p.1 *
      (u p * (p.2 ^ d + ∑ i : Fin d, c i p.1 * p.2 ^ (i : ℕ))) := by
  classical
  have hfst : Tendsto (Prod.fst : (ι → ℝ) × ℝ → ι → ℝ) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  by_cases hall : ∀ i, c i =ᶠ[𝓝 0] 0
  · refine ⟨{id}, covers_id, ?_⟩
    rintro _ rfl
    refine ⟨α, d, u, hu, hu0, ?_⟩
    filter_upwards [hfst.eventually (eventually_all.2 hall)] with p hp
    simp only [Function.comp_apply, id_eq]
    rw [Finset.sum_eq_zero fun i _ => by rw [hp i, Pi.zero_apply, zero_mul]]
    ring
  push Not at hall
  set e : Fin d → ℕ := fun i => N / (d - (i : ℕ)) with he
  have hed (i : Fin d) : e i * (d - (i : ℕ)) = N :=
    Nat.div_mul_cancel (hN i)
  have he0 (i : Fin d) : e i ≠ 0 := fun h => hN0 (by rw [← hed i, h, zero_mul])
  set I : Finset (Fin d) := Finset.univ.filter fun i => ¬ c i =ᶠ[𝓝 0] 0 with hI
  have hdata : ∀ i, ∃ (β : ι → ℕ) (v : (ι → ℝ) → ℝ), AnalyticAt ℝ v 0 ∧
      (i ∈ I → v 0 ≠ 0) ∧ (i ∉ I → v = 0) ∧ c i =ᶠ[𝓝 0] fun x => mon β x * v x := by
    intro i
    by_cases hi : c i =ᶠ[𝓝 0] 0
    · refine ⟨0, 0, analyticAt_const, fun h => absurd hi (by simpa [hI] using h), fun _ => rfl, ?_⟩
      filter_upwards [hi] with x hx
      simp [hx]
    · obtain ⟨β, v, hv, hv0, h⟩ := (hm i).resolve_left hi
      exact ⟨β, v, hv, fun _ => hv0, fun h => absurd (by simpa [hI] using hi) h, h⟩
  choose β v hv hvI hvn hcβ using hdata
  have hIne : I.Nonempty := by
    obtain ⟨i, hi⟩ := hall
    exact ⟨i, by simpa [hI] using hi⟩
  -- comparability
  have hcomp : ∀ i ∈ I, ∀ j ∈ I, e i • β i ≤ e j • β j ∨ e j • β j ≤ e i • β i := by
    intro i hi j hj
    have heq : (fun x => c i x ^ e i - c j x ^ e j) =ᶠ[𝓝 0]
        fun x => mon (e i • β i) x * v i x ^ e i - mon (e j • β j) x * v j x ^ e j := by
      filter_upwards [hcβ i, hcβ j] with x h1 h2
      rw [h1, h2, mul_pow, mul_pow, mon_nsmul, mon_nsmul]
    refine le_or_le_of_sub ((hv i).pow (e i)) (pow_ne_zero _ (hvI i hi)) ((hv j).pow (e j))
      (pow_ne_zero _ (hvI j hj)) ((hΔ i j).imp heq.symm.trans (Mono.congr _ _ heq))
  obtain ⟨i₀, hi₀, hmin⟩ : ∃ i₀ ∈ I, ∀ i ∈ I, e i₀ • β i₀ ≤ e i • β i := by
    obtain ⟨i₀, hi₀⟩ := I.exists_minimalFor (fun i => e i • β i) hIne
    exact ⟨i₀, hi₀.1, fun i hi => (hcomp i₀ hi₀.1 i hi).elim id fun h => hi₀.2 hi h⟩
  set γ : ι → ℕ := e i₀ • β i₀ with hγ
  have hγ0 : γ ≠ 0 := by
    intro h
    have hβ : β i₀ = 0 := by
      funext j
      have := congrFun h j
      simpa [hγ, he0 i₀] using this
    have h1 := (hcβ i₀).self_of_nhds
    simp only [hc0, hβ, mon_zero, one_mul] at h1
    exact hvI i₀ hi₀ h1.symm
  have hle (i : Fin d) (hi : i ∈ I) : (d - (i : ℕ)) • γ ≤ N • β i := by
    intro j
    have := hmin i hi j
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    calc _ ≤ (d - (i : ℕ)) * (e i * β i j) := Nat.mul_le_mul_left _ this
      _ = _ := by rw [← hed i]; ring
  -- power substitution
  refine ((covers_powMap (ι := ι) hN0).prodMap (G := ℝ)).trans_unif ?_
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have hsm (β : ι → ℕ) : mon β (fun i => (s i : ℝ)) ≠ 0 := mon_ne_zero β fun i => by
    have := hs i
    rcases h : s i with _ | _ | _
    · exact absurd h this
    · simp
    · simp
  obtain ⟨hpa, hp0⟩ := (covers_powMap (ι := ι) hN0).1 _ ⟨s, hs, rfl⟩
  set c' : Fin d → (ι → ℝ) → ℝ := fun i y => mon (β i) (fun i => (s i : ℝ)) *
    (mon (N • β i - (d - (i : ℕ)) • γ) y * v i (powMap N s y)) with hc'
  have hc'a (i : Fin d) : AnalyticAt ℝ (c' i) 0 :=
    analyticAt_const.mul ((analyticAt_mon _ _).mul ((hv i).comp_of_eq hpa hp0))
  have hcc (i : Fin d) : (fun y => c i (powMap N s y)) =ᶠ[𝓝 0]
      fun y => mon γ y ^ (d - (i : ℕ)) * c' i y := by
    have ht : Tendsto (powMap N s) (𝓝 0) (𝓝 0) := by
      simpa [hp0] using hpa.continuousAt.tendsto
    filter_upwards [ht.eventually (hcβ i)] with y hy
    rw [hy]
    by_cases hi : i ∈ I
    · have e1 : N • β i = (N • β i - (d - (i : ℕ)) • γ) + (d - (i : ℕ)) • γ :=
        funext fun j => (Nat.sub_add_cancel (hle i hi j)).symm
      have e2 : mon (N • β i) y =
          mon (N • β i - (d - (i : ℕ)) • γ) y * mon γ y ^ (d - (i : ℕ)) := by
        rw [← mon_nsmul, ← mon_add, ← e1]
      rw [mon_powMap, e2]
      simp only [hc']
      ring
    · simp [hc', hvn i hi]
  have hpm0 : Prod.map (powMap N s) (id : ℝ → ℝ) 0 = 0 := by simp [Prod.map, hp0]
  have hua : AnalyticAt ℝ (fun p : (ι → ℝ) × ℝ => mon α (fun i => (s i : ℝ)) *
      u (Prod.map (powMap N s) id p)) 0 := by
    refine analyticAt_const.mul (hu.comp_of_eq ?_ hpm0)
    exact (hpa.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  refine Unif.congr Mono₂.congr ?_ (unif_blow hd hV hc'a ?_ ⟨i₀, ?_⟩ γ hγ0 (N • α)
    hua (mul_ne_zero (hsm α) (by rw [hpm0]; exact hu0)))
  · filter_upwards [hfst.eventually (eventually_all.2 hcc)] with p hp
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, mon_powMap]
    rw [Finset.sum_congr rfl fun i _ => by rw [← hp i]]
    ring
  · intro i hi
    have : i ∉ I := by simpa [hI] using hlast i hi
    simp [hc', hvn i this]
  · have h1 : N • β i₀ - (d - (i₀ : ℕ)) • γ = 0 := by
      funext j
      simp only [hγ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hed i₀]
      exact Nat.sub_eq_zero_of_le (by rw [← mul_assoc, mul_comm (d - (i₀ : ℕ))])
    simp only [hc', h1, mon_zero, one_mul, hp0]
    exact mul_ne_zero (hsm _) (hvI i₀ hi₀)

/-- The hypothesis of the induction on the dimension. -/
@[expose] def UnifAll (ι : Type*) [Fintype ι] : Prop :=
  ∀ f : (ι → ℝ) → ℝ, AnalyticAt ℝ f 0 → ¬ f =ᶠ[𝓝 0] 0 → Unif (Mono (ι := ι)) f

theorem unif_poly (hU : UnifAll ι) {d : ℕ} (hd : 0 < d) (hV : UnifBelow ι d)
    {c : Fin d → (ι → ℝ) → ℝ} (hc : ∀ i, AnalyticAt ℝ (c i) 0) (hc0 : ∀ i, c i 0 = 0)
    (hlast : ∀ i : Fin d, (i : ℕ) + 1 = d → c i =ᶠ[𝓝 0] 0)
    (α : ι → ℕ) {u : (ι → ℝ) × ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hu0 : u 0 ≠ 0) :
    Unif (Mono₂ (ι := ι)) fun p => mon α p.1 *
      (u p * (p.2 ^ d + ∑ i : Fin d, c i p.1 * p.2 ^ (i : ℕ))) := by
  classical
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ i : Fin d, d - (i : ℕ) ∣ N :=
    ⟨d.factorial, d.factorial_ne_zero, fun i =>
      Nat.dvd_factorial (by have := i.2; omega) (by omega)⟩
  set Δ : Fin d → Fin d → (ι → ℝ) → ℝ := fun i j x => c i x ^ (N / (d - (i : ℕ))) -
    c j x ^ (N / (d - (j : ℕ))) with hΔ
  have hΔa (i j) : AnalyticAt ℝ (Δ i j) 0 := ((hc i).pow _).sub ((hc j).pow _)
  -- all functions to be monomialized; those that vanish are replaced by `1`
  set F : Option (Fin d ⊕ Fin d × Fin d) → (ι → ℝ) → ℝ := fun k => match k with
    | none => mon α
    | some (.inl i) => c i
    | some (.inr (i, j)) => Δ i j with hF
  have hFa (k) : AnalyticAt ℝ (F k) 0 := by
    rcases k with _ | i | ⟨i, j⟩
    · exact analyticAt_mon α 0
    · exact hc i
    · exact hΔa i j
  set F' : Option (Fin d ⊕ Fin d × Fin d) → (ι → ℝ) → ℝ := fun k =>
    if F k =ᶠ[𝓝 0] 0 then fun _ => 1 else F k with hF'
  have hF'a (k) : AnalyticAt ℝ (F' k) 0 := by
    simp only [hF']; split_ifs
    · exact analyticAt_const
    · exact hFa k
  have hF'0 (k) : ¬ F' k =ᶠ[𝓝 0] 0 := by
    simp only [hF']; split_ifs with h
    · intro h; simpa using h.self_of_nhds
    · exact h
  obtain ⟨S, hS, hM⟩ := hU (fun x => ∏ k, F' k x) (Finset.analyticAt_fun_prod _ fun k _ => hF'a k)
    (not_eventuallyEq_zero_prod _ (fun k _ => hF'a k) fun k _ => hF'0 k)
  refine (hS.prodMap (G := ℝ)).trans_unif ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨hφa, hφ0⟩ := hS.1 φ hφ
  have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using hφa.continuousAt.tendsto
  have hFm (k) : F k ∘ φ =ᶠ[𝓝 0] 0 ∨ Mono (F k ∘ φ) := by
    by_cases h : F k =ᶠ[𝓝 0] 0
    · exact Or.inl (hφt.eventually h)
    · right
      have := Mono.of_prod (f := fun k => F' k ∘ φ) (fun k => (hF'a k).comp_of_eq hφa hφ0)
        (hM φ hφ) k
      simpa only [hF', ite_eq_right h] using this
  obtain ⟨α', w, hw, hw0, hαw⟩ : Mono (mon α ∘ φ) := by
    refine (hFm none).resolve_left fun h => ?_
    have h1 := hM φ hφ
    have h2 := Mono.of_prod (f := fun k => F' k ∘ φ) (fun k => (hF'a k).comp_of_eq hφa hφ0) h1 none
    have h3 : F' none = mon α := by
      simp only [hF']; rw [ite_eq_right]; exact not_mon_eventuallyEq_zero α
    rw [h3] at h2
    obtain ⟨a, w, hw, hw0, haw⟩ := h2
    exact not_mon_mul_eventuallyEq_zero a hw hw0 (haw.symm.trans h)
  have hpm : AnalyticAt ℝ (Prod.map φ (id : ℝ → ℝ)) 0 :=
    (hφa.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have hpm0 : Prod.map φ (id : ℝ → ℝ) 0 = 0 := by simp [Prod.map, hφ0]
  refine Unif.congr Mono₂.congr ?_ (unif_poly_of_mono hN0 hN hd hV (c := fun i => c i ∘ φ)
    (fun i => by simp [hφ0, hc0])
    (fun i hi => hφt.eventually (hlast i hi)) (fun i => hFm (some (.inl i)))
    (fun i j => hFm (some (.inr (i, j)))) α'
    (u := fun p => w p.1 * u (Prod.map φ id p))
    ((hw.comp_of_eq analyticAt_fst rfl).mul (hu.comp_of_eq hpm hpm0))
    (mul_ne_zero hw0 (by rw [hpm0]; exact hu0)))
  have hfst : Tendsto (Prod.fst : (ι → ℝ) × ℝ → ι → ℝ) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto' _ _ rfl
  filter_upwards [hfst.eventually hαw] with p hp
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq] at hp ⊢
  rw [hp]
  ring

/-- Functions of finite order in the last variable. -/
theorem unif_regular (hU : UnifAll ι) (d : ℕ) (α : ι → ℕ) (g : (ι → ℝ) × ℝ → ℝ)
    (hg : AnalyticAt ℝ g 0) (hord : analyticOrderAt (fun t : ℝ => g (0, t)) 0 = (d : ℕ∞)) :
    Unif (Mono₂ (ι := ι)) fun p => mon α p.1 * g p := by
  induction d using Nat.strong_induction_on generalizing α g with
  | _ d ih =>
  have hV : UnifBelow ι d := fun d' hd' α g hg h => ih d' hd' α g hg h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨{id}, covers_id, ?_⟩
    rintro _ rfl
    have hg1 : AnalyticAt ℝ (fun t : ℝ => g (0, t)) 0 :=
      hg.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    exact ⟨α, 0, g, hg, hg1.analyticOrderAt_eq_zero.1 (by simpa using hord), .of_forall fun p => by simp⟩
  obtain ⟨c, u, hc, hc0, hu, hu0, hfac⟩ :=
    AnalyticAt.exists_weierstrassPreparation_real (x₀ := (0 : ι → ℝ)) (t₀ := (0 : ℝ)) hg hord
  set l : Fin d := ⟨d - 1, by omega⟩ with hl
  set a : (ι → ℝ) → ℝ := fun x => -(c l x) / d with ha
  have haa : AnalyticAt ℝ a 0 := (hc l).neg.div_const
  have ha0 : a 0 = 0 := by simp [ha, hc0]
  set c' : Fin d → (ι → ℝ) → ℝ := fun i x => Polynomial.translateCoeff (a x) (fun j => c j x) i
    with hc'
  have hc'a (i) : AnalyticAt ℝ (c' i) 0 := by
    simp only [hc', translateCoeff_formula]
    refine ((haa.pow _).mul analyticAt_const).add (Finset.analyticAt_fun_sum _ fun k _ => ?_)
    exact (hc k).mul ((haa.pow _).mul analyticAt_const)
  have hc'0 (i) : c' i 0 = 0 := by simp [hc', ha0, hc0]
  have hlast (i : Fin d) (hi : (i : ℕ) + 1 = d) : c' i =ᶠ[𝓝 0] 0 := by
    refine .of_forall fun x => ?_
    have : i = l := Fin.ext (by simp [hl]; omega)
    subst this
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [hc']
    rw [translateCoeff_last _ _ _ hi]
    simp only [ha, Pi.zero_apply]
    field_simp
    ring
  -- the translation
  set τ : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ := fun p => (p.1, p.2 + a p.1) with hτ
  have hτa : AnalyticAt ℝ τ 0 :=
    analyticAt_fst.prod (analyticAt_snd.add (haa.comp_of_eq analyticAt_fst rfl))
  have hτ0 : τ 0 = 0 := by simp [hτ, ha0]
  have hcov : Covers ({τ} : Set ((ι → ℝ) × ℝ → (ι → ℝ) × ℝ)) := by
    refine covers_singleton hτa hτ0 (ψ := fun p => (p.1, p.2 - a p.1)) ?_ (by simp [ha0])
      (.of_forall fun p => by simp [hτ])
    exact (analyticAt_fst.prod (analyticAt_snd.sub (haa.comp_of_eq analyticAt_fst rfl))).continuousAt
  refine hcov.trans_unif ?_
  rintro _ rfl
  refine Unif.congr Mono₂.congr ?_ (unif_poly hU hd hV hc'a hc'0 hlast α
    (hu.comp_of_eq hτa hτ0) (by change u (τ 0) ≠ 0; rw [hτ0]; exact hu0))
  have ht : Tendsto τ (𝓝 0) (𝓝 0) := by simpa [hτ0] using hτa.continuousAt.tendsto
  filter_upwards [ht.eventually hfac] with p hp
  simp only [Function.comp_apply]
  rw [hp]
  have h1 : (Polynomial.monicOfCoeff fun i => c i (τ p).1).eval ((τ p).2 - 0) =
      p.2 ^ d + ∑ i : Fin d, c' i p.1 * p.2 ^ (i : ℕ) := by
    rw [sub_zero]
    simp only [hτ, hc']
    rw [← Polynomial.eval_monicOfCoeff_translateCoeff, Polynomial.eval_monicOfCoeff]
  rw [h1]
  simp only [hτ]
  ring

/-- **Local monomialization.** -/
theorem unifAll_fin (n : ℕ) : UnifAll (Fin n) := by
  induction n with
  | zero =>
    intro f hf hf0
    refine ⟨{id}, covers_id, ?_⟩
    rintro _ rfl
    refine ⟨0, f, hf, fun h => hf0 (.of_forall fun x => ?_), .of_forall fun x => by simp [mon]⟩
    rw [Subsingleton.elim x 0, h]; rfl
  | succ n ih =>
    intro f hf hf0
    rw [hf.eventuallyEq_zero_iff_forall_eventuallyEq_zero_comp_add_smul] at hf0
    push Not at hf0
    obtain ⟨v, hv⟩ := hf0
    simp only [zero_add] at hv
    by_cases hf00 : f 0 = 0
    swap
    · refine ⟨{id}, covers_id, ?_⟩
      rintro _ rfl
      exact ⟨0, f, hf, hf00, .of_forall fun x => by simp⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hv (.of_forall fun t => by simp [hf00])
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
    -- a linear change of variables with `v` as the last direction
    set L₀ : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      { toFun := fun p => k.insertNth 0 p.1 + p.2 • v
        map_add' := fun p q => by
          funext j
          refine Fin.succAboveCases k ?_ (fun j => ?_) j <;> simp <;> ring
        map_smul' := fun r p => by
          funext j
          refine Fin.succAboveCases k ?_ (fun j => ?_) j <;> simp <;> ring } with hL₀
    have hinj : Function.Injective L₀ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, t⟩ h
      have h1 : t = 0 := by
        have := congrFun h k
        simpa [hL₀, show v k ≠ 0 from hk] using this
      subst h1
      refine Prod.ext (funext fun j => ?_) rfl
      have := congrFun h (k.succAbove j)
      simpa [hL₀] using this
    set L : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      (LinearEquiv.ofInjectiveOfFinrankEq L₀ hinj (by simp)).toContinuousLinearEquiv with hL
    have hLa (t : ℝ) : L (0, t) = t • v := by
      change L₀ (0, t) = t • v
      funext j
      refine Fin.succAboveCases k ?_ (fun j => ?_) j <;> simp [hL₀]
    have hg : AnalyticAt ℝ (f ∘ L) 0 := hf.comp_of_eq (L.analyticAt 0) (map_zero L)
    have hg1 : AnalyticAt ℝ (fun t : ℝ => (f ∘ L) (0, t)) 0 :=
      hg.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1
      (show analyticOrderAt (fun t : ℝ => (f ∘ L) (0, t)) 0 ≠ ⊤ by
        rw [Ne, analyticOrderAt_eq_top]
        intro h
        refine hv ?_
        filter_upwards [h] with t ht
        simpa [hLa] using ht)
    have h2 := unif_regular ih d 0 (f ∘ L) hg hd.symm
    simp only [mon_zero, one_mul] at h2
    -- return to coordinates on `Fin (n + 1) → ℝ`
    obtain ⟨S, hS, hM⟩ := (covers_equiv L).trans_unif (M := Mono₂ (ι := Fin n)) (f := f)
      (by rintro _ rfl; exact h2)
    refine hS.trans_unif fun φ hφ => ?_
    obtain ⟨α, b, w, hw, hw0, h3⟩ := hM φ hφ
    set J : (Fin (n + 1) → ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
      ((Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ).symm.trans
        (ContinuousLinearEquiv.prodComm ℝ ℝ (Fin n → ℝ))) with hJ
    refine ⟨{⇑J}, covers_equiv J, ?_⟩
    rintro _ rfl
    refine ⟨Fin.cons b α, w ∘ J, hw.comp_of_eq (J.analyticAt 0) (map_zero J), by simpa using hw0, ?_⟩
    filter_upwards [(J.continuous.tendsto' 0 0 (map_zero J)).eventually h3] with x hx
    have h4 : mon (Fin.cons b α : Fin (n + 1) → ℕ) x = mon α (J x).1 * (J x).2 ^ b := by
      have e1 : (J x).2 = x 0 := rfl
      have e2 : (J x).1 = fun i => x i.succ := rfl
      rw [e1, e2, mon, Fin.prod_univ_succ]
      simp [mon, mul_comm]
    simp only [Function.comp_apply] at hx ⊢
    rw [hx, h4]

end SGF.Lojasiewicz

module
public import SinkhornGradientFlow.Functional.Lojasiewicz.Covering
import TauCeti.Analysis.Analytic.Hadamard
import TauCeti.Analysis.Analytic.Uniqueness

/-!
# Monomials times nonvanishing analytic functions

Divisibility properties of analytic germs on `ι → ℝ` which are a monomial times a nonvanishing
function. Preparation for the Lojasiewicz gradient inequality used at l. 8270 of the manuscript.
-/

@[expose] public section

open Filter Topology Set

namespace SGF.Lojasiewicz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The monomial `∏ x i ^ α i`. -/
def mon (α : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, x i ^ α i

/-- A monomial times a nonvanishing analytic function near `0`. -/
def Mono (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (α : ι → ℕ) (u : (ι → ℝ) → ℝ), AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧ f =ᶠ[𝓝 0] fun x => mon α x * u x

/-- The same on `(ι → ℝ) × ℝ`. -/
def Mono₂ (f : (ι → ℝ) × ℝ → ℝ) : Prop :=
  ∃ (α : ι → ℕ) (b : ℕ) (u : (ι → ℝ) × ℝ → ℝ), AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
    f =ᶠ[𝓝 0] fun p => mon α p.1 * p.2 ^ b * u p

theorem Mono.congr (f g : (ι → ℝ) → ℝ) (h : f =ᶠ[𝓝 0] g) : Mono f → Mono g :=
  fun ⟨α, u, hu, hu0, hf⟩ => ⟨α, u, hu, hu0, h.symm.trans hf⟩

theorem Mono₂.congr (f g : (ι → ℝ) × ℝ → ℝ) (h : f =ᶠ[𝓝 0] g) : Mono₂ f → Mono₂ g :=
  fun ⟨α, b, u, hu, hu0, hf⟩ => ⟨α, b, u, hu, hu0, h.symm.trans hf⟩

theorem mon_add (α β : ι → ℕ) (x : ι → ℝ) : mon (α + β) x = mon α x * mon β x := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

theorem mon_nsmul (k : ℕ) (α : ι → ℕ) (x : ι → ℝ) : mon (k • α) x = mon α x ^ k := by
  simp only [mon, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, pow_mul]

@[simp] theorem mon_zero (x : ι → ℝ) : mon (0 : ι → ℕ) x = 1 := by simp [mon]

theorem analyticAt_mon (α : ι → ℕ) (x : ι → ℝ) : AnalyticAt ℝ (mon α) x := by
  unfold mon
  exact Finset.analyticAt_fun_prod _ fun i _ => (analyticAt_apply i x).pow (α i)

theorem mon_eq_zero {α : ι → ℕ} {i : ι} (hi : α i ≠ 0) {x : ι → ℝ} (hx : x i = 0) :
    mon α x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx, zero_pow hi])

theorem mon_apply_zero {α : ι → ℕ} (hα : α ≠ 0) : mon α (0 : ι → ℝ) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
  exact mon_eq_zero hi rfl

theorem mon_ne_zero (α : ι → ℕ) {x : ι → ℝ} (hx : ∀ i, x i ≠ 0) : mon α x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)

theorem mon_congr {α : ι → ℕ} {x y : ι → ℝ} (h : ∀ i, α i ≠ 0 → x i = y i) :
    mon α x = mon α y :=
  Finset.prod_congr rfl fun i _ => by
    by_cases hi : α i = 0
    · simp [hi]
    · rw [h i hi]

section DecidableEq

variable [DecidableEq ι]

theorem mon_single (i : ι) (k : ℕ) (x : ι → ℝ) : mon (Pi.single i k) x = x i ^ k := by
  rw [mon, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem exists_eq_single_add {α : ι → ℕ} {i : ι} (hi : α i ≠ 0) :
    ∃ α' : ι → ℕ, α = Pi.single i 1 + α' :=
  ⟨α - Pi.single i 1, by
    funext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj]⟩

end DecidableEq

/-- Analytic germs have no zero divisors. -/
theorem eventuallyEq_zero_or {f g : E → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : (fun x => f x * g x) =ᶠ[𝓝 0] 0) : f =ᶠ[𝓝 0] 0 ∨ g =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and h))
  have hb := Metric.ball_mem_nhds (0 : E) hr
  have hf' : AnalyticOnNhd ℝ f (Metric.ball 0 r) := fun x hx => (h1 x hx).1
  have hg' : AnalyticOnNhd ℝ g (Metric.ball 0 r) := fun x hx => (h1 x hx).2.1
  exact (hf'.eqOn_zero_or_eqOn_zero_of_mul_eq_zero hg' (convex_ball _ _).isPreconnected
    Metric.isOpen_ball fun x hx => (h1 x hx).2.2).imp (·.eventuallyEq_of_mem hb)
      (·.eventuallyEq_of_mem hb)

theorem not_eventuallyEq_zero_of_ne {u : E → ℝ} (hu0 : u 0 ≠ 0) : ¬ u =ᶠ[𝓝 0] 0 :=
  fun h => hu0 h.self_of_nhds

theorem not_mon_eventuallyEq_zero (α : ι → ℕ) : ¬ mon (ι := ι) α =ᶠ[𝓝 0] 0 := by
  intro h
  have h1 : Tendsto (fun t : ℝ => fun _ : ι => t) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 _ rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h1.eventually h).and self_mem_nhdsWithin).exists
  exact mon_ne_zero α (fun _ => ht0) ht

theorem not_mon_mul_eventuallyEq_zero (α : ι → ℕ) {u : (ι → ℝ) → ℝ} (hu : AnalyticAt ℝ u 0)
    (hu0 : u 0 ≠ 0) : ¬ (fun x => mon α x * u x) =ᶠ[𝓝 0] 0 := fun h =>
  (eventuallyEq_zero_or (analyticAt_mon α 0) hu h).elim (not_mon_eventuallyEq_zero α)
    (not_eventuallyEq_zero_of_ne hu0)

theorem eventuallyEq_of_mul_left {m f g : E → ℝ} (hm : AnalyticAt ℝ m 0) (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (hm0 : ¬ m =ᶠ[𝓝 0] 0)
    (h : (fun x => m x * f x) =ᶠ[𝓝 0] fun x => m x * g x) : f =ᶠ[𝓝 0] g := by
  have h1 : (fun x => m x * (f x - g x)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [h] with x hx
    simp [mul_sub, hx]
  filter_upwards [(eventuallyEq_zero_or hm (hf.sub hg) h1).resolve_left hm0] with x hx
  exact sub_eq_zero.1 hx

section DecidableEq

variable [DecidableEq ι]

theorem analyticAt_update_zero (i : ι) (x : ι → ℝ) :
    AnalyticAt ℝ (fun x : ι → ℝ => Function.update x i 0) x := by
  refine analyticAt_pi_iff.2 fun j => ?_
  by_cases hj : j = i
  · subst hj; simpa using analyticAt_const
  · simpa [hj] using analyticAt_apply j x

/-- An analytic function vanishing on `x i = 0` is divisible by `x i`. -/
theorem exists_eq_coord_mul {f : (ι → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) (i : ι)
    (h : (fun x => f (Function.update x i 0)) =ᶠ[𝓝 0] 0) :
    ∃ g, AnalyticAt ℝ g 0 ∧ f =ᶠ[𝓝 0] fun x => x i * g x := by
  have hd : fderiv ℝ (fun x : ι → ℝ => x i) 0 = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).fderiv
  obtain ⟨g, hg, h1⟩ := hf.exists_eventuallyEq_smul (analyticAt_apply i 0)
    (by
      rw [hd]; intro h0
      simpa using congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h0)
    (by
      filter_upwards [h] with x hx hxi
      have : Function.update x i 0 = x := by rw [← hxi, Function.update_eq_self]
      simpa [this] using hx)
  exact ⟨g, hg, h1⟩

/-- A factor of a monomial times a nonvanishing function is of the same form. -/
theorem Mono.of_mul {a b : (ι → ℝ) → ℝ} (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (h : Mono fun x => a x * b x) : Mono a := by
  obtain ⟨α, u, hu, hu0, h⟩ := h
  induction hn : ∑ i, α i generalizing α a b with
  | zero =>
    have hα : α = 0 := by
      funext i; exact (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
    subst hα
    have h1 := h.self_of_nhds
    simp only [mon_zero, one_mul] at h1
    exact ⟨0, a, ha, fun h0 => hu0 (by rw [← h1, h0, zero_mul]), .of_forall fun x => by simp⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc; push Not at hc; simp [hc] at hn
    obtain ⟨α', rfl⟩ := exists_eq_single_add hi
    have hn' : ∑ j, α' j = n := by
      simp only [Pi.add_apply, Finset.sum_add_distrib] at hn
      rw [Finset.sum_pi_single' i 1 Finset.univ] at hn
      simp at hn; omega
    have hx0 : Function.update (0 : ι → ℝ) i 0 = 0 := by simp
    have hup := analyticAt_update_zero i 0
    have hv : (fun x => a (Function.update x i 0) * b (Function.update x i 0)) =ᶠ[𝓝 0] 0 := by
      have := hup.continuousAt.tendsto
      rw [hx0] at this
      filter_upwards [this.eventually h] with x hx
      rw [hx, mon_eq_zero hi (by simp), zero_mul]; rfl
    have hcoord : ¬ (fun x : ι → ℝ => x i) =ᶠ[𝓝 0] 0 := by
      have := not_mon_eventuallyEq_zero (Pi.single i 1 : ι → ℕ)
      simpa [funext (mon_single i 1)] using this
    rcases eventuallyEq_zero_or (ha.comp_of_eq hup hx0) (hb.comp_of_eq hup hx0) hv with h0 | h0
    · obtain ⟨a', ha', haa⟩ := exists_eq_coord_mul ha i h0
      have h2 : (fun x => a' x * b x) =ᶠ[𝓝 0] fun x => mon α' x * u x := by
        refine eventuallyEq_of_mul_left (analyticAt_apply i 0) (ha'.mul hb)
          ((analyticAt_mon _ _).mul hu) hcoord ?_
        filter_upwards [h, haa] with x hx hax
        rw [← mul_assoc, ← hax, hx, mon_add, mon_single, pow_one, mul_assoc]
      obtain ⟨β, v, hv, hv0, h3⟩ := ih ha' hb α' h2 hn'
      refine ⟨Pi.single i 1 + β, v, hv, hv0, ?_⟩
      filter_upwards [haa, h3] with x hx hx3
      rw [hx, hx3, mon_add, mon_single, pow_one, mul_assoc]
    · obtain ⟨b', hb', hbb⟩ := exists_eq_coord_mul hb i h0
      have h2 : (fun x => a x * b' x) =ᶠ[𝓝 0] fun x => mon α' x * u x := by
        refine eventuallyEq_of_mul_left (analyticAt_apply i 0) (ha.mul hb')
          ((analyticAt_mon _ _).mul hu) hcoord ?_
        filter_upwards [h, hbb] with x hx hbx
        rw [mul_left_comm, ← hbx, hx, mon_add, mon_single, pow_one, mul_assoc]
      exact ih ha hb' α' h2 hn'

/-- If the difference of two monomials times nonvanishing functions is zero or of the same form,
then one of the monomials divides the other. -/
theorem le_or_le_of_sub {a b : ι → ℕ} {u v : (ι → ℝ) → ℝ} (hu : AnalyticAt ℝ u 0) (hu0 : u 0 ≠ 0)
    (hv : AnalyticAt ℝ v 0) (hv0 : v 0 ≠ 0)
    (h : (fun x => mon a x * u x - mon b x * v x) =ᶠ[𝓝 0] 0 ∨
      Mono fun x => mon a x * u x - mon b x * v x) : a ≤ b ∨ b ≤ a := by
  by_contra hc
  push Not at hc
  simp only [Pi.le_def, not_forall, not_le] at hc
  obtain ⟨⟨j, hj⟩, k, hk⟩ := hc
  set m : ι → ℕ := a ⊓ b with hm
  set a' := a - m with ha'
  set b' := b - m with hb'
  have haa : a = m + a' := by funext i; simp [ha', hm]
  have hbb : b = m + b' := by funext i; simp [hb', hm]
  have hdisj (i : ι) : a' i = 0 ∨ b' i = 0 := by simp [ha', hb', hm]; omega
  have haj : a' j ≠ 0 := by simp [ha', hm]; omega
  have hbk : b' k ≠ 0 := by simp [hb', hm]; omega
  set B : (ι → ℝ) → ℝ := fun x => mon a' x * u x - mon b' x * v x with hB
  have hBa : AnalyticAt ℝ B 0 := ((analyticAt_mon _ _).mul hu).sub ((analyticAt_mon _ _).mul hv)
  have hD : (fun x => mon a x * u x - mon b x * v x) = fun x => B x * mon m x := by
    funext x; rw [haa, hbb, mon_add, mon_add]; simp only [hB]; ring
  have hB0 : B 0 = 0 := by
    simp only [hB]
    rw [mon_eq_zero haj rfl, mon_eq_zero hbk rfl]; simp
  obtain ⟨i, hi⟩ : ∃ i, (fun x => B (Function.update x i 0)) =ᶠ[𝓝 0] 0 := by
    have hup (i : ι) : Tendsto (fun x : ι → ℝ => Function.update x i 0) (𝓝 0) (𝓝 0) := by
      simpa using (analyticAt_update_zero i 0).continuousAt.tendsto
    rw [hD] at h
    rcases h with h | h
    · exact ⟨j, (hup j).eventually ((eventuallyEq_zero_or hBa (analyticAt_mon m 0) h).resolve_right
        (not_mon_eventuallyEq_zero m))⟩
    · obtain ⟨c, w, -, hw0, hBw⟩ := h.of_mul hBa (analyticAt_mon m 0)
      have hc0 : c ≠ 0 := by
        rintro rfl
        have := hBw.self_of_nhds
        rw [hB0] at this
        simp at this; exact hw0 this.symm
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hc0
      refine ⟨i, ?_⟩
      filter_upwards [(hup i).eventually hBw] with x hx
      rw [hx, mon_eq_zero hi (by simp), zero_mul]; rfl
  -- the monomial not involving `x i` survives when a variable of the other one is set to zero
  have key : ∀ (α β : ι → ℕ) (f g : (ι → ℝ) → ℝ), AnalyticAt ℝ f 0 → f 0 ≠ 0 → ∀ l, β l ≠ 0 →
      α l = 0 → α i = 0 →
      ¬ (fun x => mon α (Function.update x i 0) * f (Function.update x i 0) -
        mon β (Function.update x i 0) * g (Function.update x i 0)) =ᶠ[𝓝 0] 0 := by
    intro α β f g hf hf0 l hl hαl hαi h0
    have hx1 : Function.update (0 : ι → ℝ) i 0 = 0 := by simp
    have hx2 : Function.update (0 : ι → ℝ) l 0 = 0 := by simp
    set π : (ι → ℝ) → ι → ℝ := fun x => Function.update (Function.update x l 0) i 0 with hπ
    have hπa : AnalyticAt ℝ π 0 := by
      exact AnalyticAt.comp (g := fun x : ι → ℝ => Function.update x i 0)
        (f := fun x : ι → ℝ => Function.update x l 0) (analyticAt_update_zero i _)
        (analyticAt_update_zero l 0)
    have hπ0 : π 0 = 0 := by simp only [hπ]; rw [hx2, hx1]
    refine not_mon_mul_eventuallyEq_zero α (hf.comp_of_eq hπa hπ0) (by simpa [hπ0] using hf0) ?_
    have ht : Tendsto (fun x : ι → ℝ => Function.update x l 0) (𝓝 0) (𝓝 0) := by
      simpa using (analyticAt_update_zero l 0).continuousAt.tendsto
    filter_upwards [ht.eventually h0] with x hx
    have h1 : mon β (π x) = 0 := by
      refine mon_eq_zero hl ?_
      by_cases hli : l = i
      · subst hli; simp [hπ]
      · simp [hπ, hli]
    have h2 : mon α (π x) = mon α x := by
      refine mon_congr fun n hn => ?_
      have hni : n ≠ i := by rintro rfl; exact hn hαi
      have hnl : n ≠ l := by rintro rfl; exact hn hαl
      simp [hπ, hni, hnl]
    change mon α (π x) * f (π x) - mon β (π x) * g (π x) = 0 at hx
    rw [h1, h2, zero_mul, sub_zero] at hx
    exact hx
  rcases hdisj i with h0 | h0
  · exact key a' b' u v hu hu0 k hbk ((hdisj k).resolve_right hbk) h0 hi
  · refine key b' a' v u hv hv0 j haj ((hdisj j).resolve_left haj) h0 ?_
    filter_upwards [hi] with x hx
    simp only [hB, Pi.zero_apply] at hx ⊢
    linarith

end DecidableEq

end SGF.Lojasiewicz

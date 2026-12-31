# Errata and deviations

This page lists where the Lean statements and proofs differ from the printed text, and why. An *erratum* is a printed assertion that is false as it stands. A *deviation* is a difference that is not an error of the source: a convention made explicit, a reading of text that leaves a choice open, or another argument for the same statement.

The source is the TeX file of M. Rosenzweig's paper, [Hexagon 2612.09622](https://hexagonmath.org/2612.09622v1), version 1: [`paper/tex/Sinkhorn_Final_20261227_1219_MST.tex`](../paper/tex/Sinkhorn_Final_20261227_1219_MST.tex); lines (l.) are those of this file. Differences are named result by result in the [correspondence table](CORRESPONDENCE.md).

| | Number |
|---|---|
| Errata | 1 (last sentence of Proposition C.11; nothing else in the manuscript depends on it) |
| Numbered results with an added hypothesis | 1 (the same sentence), and `d ≥ 1` in nine results |
| Remarks on a citation | 1 |

These are the results of the formal proofs and of readings by AI agents. They are not a review by independent human experts.

## Erratum

**Proposition C.11, last sentence (l. 17584–17586).** The proposition considers solutions of the block equation with an error `e`. It assumes that the positions are locally bounded in `L^∞`, and that `‖e(u)‖_∞ ≤ t^50`. It then says that the conclusion holds "even when the error bound is only assumed up to first contact with the stated boundaries".

Read literally, this is false. Positions that are only bounded in `L^∞` need not be continuous in `L^∞`, so there may be no first contact: the bounds can fail at every time after 0, and then nothing is assumed about the error. The counterexample enlarges the label space by a uniform variable `y`; a label with value `y` moves at speed `1/y` during the time `y`. Its proof in Lean is [`not_firstContactAsPrinted`](../lean/SinkhornGradientFlow/Erratum/FirstContact.lean).

*Correction.* The error, like the positions, is assumed locally bounded in `L^∞`: bounded on `[0,u]` for each `u < T`, by a bound that does not enter the constants. At l. 17574–17575 one can write "with locally bounded positions and errors in `L^∞`". With this the statement is proved: [`slow_confinement`](../lean/SinkhornGradientFlow/Slow/SlowConfinement.lean). The author approved the corrected statement.

*What is not affected.* The main assertion, where the bound `t^50` holds at all times, is contained in the Lean theorem as printed, since the added hypothesis is then automatic. The only application, in the proof of Proposition 7.1 (l. 18622–18710), satisfies it.

## Remark on a citation

**l. 18388.** The vanishing of the moments with a bounded function `g(H)` is attributed to Lemma C.7. The lemma lists only the conditional moments of order one and two and the moments through degree 49; the stronger fact is shown in its proof (l. 16643). Lean states it separately as `code_target_cond`. The mathematics is not affected.

## Conventions in the statements

1. **Dimension.** Theorems 2.3, 2.5, 2.12 and 2.13 and the results 4.1, 5.3, 5.4, 5.5 and 7.3 assume `d ≥ 1`. The printed statements do not say this. For example, 2.3, 5.3, 5.4, 5.5 and the last clause of 2.5 are false for `d = 0`.
2. **Failure probabilities** (2.6, 2.7, 2.10, 2.12, 5.2, B.2). A bound for the probability of failure is a bound for the outer measure of the failure event. So no measurability is assumed, and for a measurable event the statement is the usual one.
3. **Flows.** A flow is a function on ℝ that is constrained only for `t ≥ 0`.
4. **Conditional means and potentials** are given the value 0 where the defining integral diverges. Core fact F4 shows that this does not happen where they are used.
5. **Norms.** In Mathlib `eLpNorm` is `∞` for a function that is not almost everywhere strongly measurable. A finite bound therefore includes measurability.
6. **Universes.** The space `V` and the label spaces are in the lowest universe, except in 2.1. No law is lost.

## Readings of single results

* **2.1.** Uniqueness is stated among all solutions of the integral equation, not only the continuously differentiable ones.
* **2.9.** Lean also states that the particle solutions in continuous time exist, as the text presupposes.
* **2.12.** The bound `h ≤ 1` is not assumed, which is stronger. The constants `b` and `h₀` may depend on `c`.
* **2.13.** The upper limit is a `limsup` of real numbers. In Lean such a `limsup` is 0 for a function that is unbounded above, so this clause alone would not exclude an unbounded distance. [`isBoundedUnder_dist_flow`](../lean/SinkhornGradientFlow/Nested/BoundedOrbit.lean) proves that the distance is bounded. **The two theorems together are the printed bound**, and they are stated in the same Comparator group. The upper and lower limits in 3.4, 3.6 and 7.3 are taken in the extended reals.
* **3.1, 3.5.** The lower bound in 3.1 is stated for every pair of symmetric self potentials, which exists by F3. The payoff in 3.5 is defined through the entropic cost; F9 shows that it is the supremum of the text.
* **4.2.** "May increase initially" is stated as a positive right derivative of `W₂²/2` at time 0.
* **5.2.** The groups and the set of particles may depend on `N` and on the outcome, but not on `M`, `ε`, the steps or the time. The range of coefficients is symmetric about `ε_*`.
* **5.3.** Stated for the flow with the coefficient `ε_*`. The text does not say whether the interval of coefficients in Theorem 5.2 is included.
* **5.5.** `J` is a natural number; the text has a real `J ≥ 0`, which is equivalent by rounding up.
* **6.2.** The claims are stated for the cross term `A(q_X, γ₁)`, the term treated in the printed proof.
* **7.1.** There are exactly `C` curves on `[0,1]`; constant curves are allowed.
* **8.1, 8.3.** The bound in 8.1 is stated in `[0,∞]`, so an infinite cost makes it void, as in the text. "o(1)" in 8.3 means: for every `δ > 0`, at most `δ` for all small `ε`.
* **A.2.** At repeated points the mixed derivatives are taken in `y` first, then in `x`; the text fixes no order.
* **B.2.** The number of samples from which the event is likely may depend on the target. The printed proof is uniform in the target; this is proved separately as `ranks_propagate_uniform`.
* **C.3.** The first bound assumes `δ > 0`, where the text says "at most `δ ≤ 1`". The case `δ = 0` follows by a limit.
* **C.5.** One clause more than printed: the bound of l. 17676, which the text obtains inside the proof and C.11 uses.
* **C.10.** The text does not define `A(y)`; Lean says that some `A` exists.

## Differences in proofs

The statements are those of the text. The steps of the printed proofs that Lean does not follow are listed, with line numbers, in [replaced steps](REPLACED-STEPS.md). **They are not proved as printed.** The main cases:

* **2.1.** Absolute continuity is proved by another argument. The Jacobian formula of the text is proved as well (row N060).
* **3.5.** The self payoff is differentiated by the implicit function theorem on the finite system, and its Hessian is bounded from above by a dual function along the line.
* **4.2.** The proof transports the initial law, where the text uses quantile functions of `q_t`.
* **5.5 and 8.3.** The Lean proofs use other arrays than the text: another period, a ball or a longer box, sharp cutoffs, other weights. The displays for the array of the text have their own proofs (N138–N143, N153, N216–N219).
* **7.1.** `Λ` is `max(1000, Λ₀)`, where the text takes a large constant. The curves are the orbits of the sites, filled up with constant curves.
* **8.1.** A pointwise weighted Cauchy–Schwarz inequality with a slack that tends to 0 replaces Minkowski's inequality on the path space.
* **8.2.** The proof uses another kernel; the kernel of the text is N213.
* **A.1, A.3.** The linear equation for `z_τ` (N237) is not used.
* **A.2.** The proof takes another route. The path measures, the coalescence estimate and the comparison of the text are proved on their own (N242–N247).
* **B.2.** The particles are compared with the population of the same target. The remark at l. 13493, that all estimates hold for `C¹` potentials with slopes in `[1/2, 2]`, is therefore not needed; the estimates for that class are proved separately (`Independent/Loose*`).
* **C.10.** l. 17239: the cutoff is the Gaussian mollification of an indicator function. l. 17377–17398: the truncated start is set to zero outside a ball. l. 17400–17459: the tilted averages are compared directly, and a differential inequality for the averaged squared distance replaces the first contact. l. 17515–17540: the resampling takes place in cells of fixed width.

## What is not claimed

* **Two rows of the table assert nothing.** N032 (l. 2035, persistence with comparable variances) is a question that the text leaves open, N327 is a heading.
* **No example is known for N157** (l. 8135–8160: a density orbit on the line that does not converge, and its set of limits at infinity). The theorem is proved; whether such an orbit exists is not decided.
* **Hypotheses may be hard to satisfy.** A proved statement does not show that its hypotheses can be met. The examples of the paper are constructed in Lean where the paper constructs them. For other statements this was judged by reading.
* **Theorems of other papers** are not formalized under their own names. Where the manuscript quotes a theorem that a proof needs, it is proved here, in Mathlib or in Tau Ceti. Attributions, history and motivation in the text have no counterpart.

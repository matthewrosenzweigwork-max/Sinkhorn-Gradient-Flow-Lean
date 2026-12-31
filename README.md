# Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn divergence

**Matthew Rosenzweig**

This repository contains the paper

> *Convergence and nonconvergence of the Wasserstein gradient flow of the Sinkhorn divergence*, [Hexagon 2612.09622](https://hexagonmath.org/2612.09622v1), version 1, December 27, 2026 ([TeX](paper/tex/Sinkhorn_Final_20261227_1219_MST.tex))

and a formalization of its results in Lean 4, with [Mathlib](https://github.com/leanprover-community/mathlib4) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

## The results

For probability measures $q,p$ on $\mathbb R^d$ with finite second moments and $\varepsilon>0$, let

$$C_\varepsilon(q,p)=\min_{\pi\in\Pi(q,p)}\Big(\tfrac12\int|x-y|^2\,d\pi+\varepsilon\,\mathrm{KL}(\pi\mid q\otimes p)\Big),\qquad S_\varepsilon(q,p)=C_\varepsilon(q,p)-\tfrac12C_\varepsilon(q,q)-\tfrac12C_\varepsilon(p,p).$$

The paper studies the Wasserstein gradient flow $q_t$ of the Sinkhorn divergence $S_\varepsilon(\cdot,p)$ and its approximation by gradient descent for $N$ particles, with $M$ fixed samples of the target $p$.

- **The flow (2.1, 2.2).** For a uniformly log-concave target there is a unique global solution. If it converges to the target, the particle iteration with steps at most $1/(5+4\log(2N))$ approximates it uniformly in time as $N,M\to\infty$, almost surely for samples from the initial law and the target.
- **Gaussian targets (2.3, 2.4).** Every initial density of finite second moment converges to a nondegenerate Gaussian target in $W_2$. For initial laws of bounded relative entropy the uniform rate is $(1+\log t)^{-1/2}$, and this is sharp for the standard Gaussian. Between the standard Gaussian and suitable product densities in high dimension $d$, in either direction, the total variation distance to the target stays close to one up to time $e^{cd^{1/3}}$.
- **Failure of convergence (2.5–2.7).** In dimensions $d\ge3$, under a condition on the regularization, arbitrarily small smooth perturbations of a Gaussian target destroy the property. For a dense $G_\delta$ set of smooth targets with $mI\preceq D^2U\preceq LI$, and for a single real analytic target, there are open balls of initial laws arbitrarily near the target whose evolutions stay away from it. Yet the target is Lyapunov stable.
- **One dimension (2.8–2.10).** The target $p\propto e^{-U}$ on the line has $U\in C^2$ and $0<m\le U''\le L$.
  - For the one-dimensional target class of Theorem 2.8, if the full flow from an atomless initial law converges weakly, it converges to the target in $W_2$. It is not known whether the flow always has a limit, even for initial densities.
  - Let finitely supported $p_M$ approximate the target in $W_2$ with a uniform Gaussian moment. Then the particles converge for each fixed $N$ and $M$, from $N$ distinct starting points, in continuous time and for every constant step $0<h<L_N^{-1}$ with $L_N=5+4\log(2N)$. As $N,M\to\infty$ their terminal empirical laws tend to the target in $W_2$, uniformly in the starting points and in $h$.
  - Let the initial law be the standard Gaussian, the target centered with $\tfrac12\le U''\le2$, and $0<\varepsilon\le\min(1,\mathrm{Var}(p))$. Then the iteration with constant step $0<h\le1$ stays within $C\sqrt\varepsilon$ of the unregularized iteration in $W_2$, with an absolute constant $C$, uniformly in the iteration index and in $h$. This holds deterministically for the population iteration. For the empirical iteration it holds with probability tending to one as $N,M\to\infty$, at each fixed admissible $\varepsilon$.
- **Gaussian initial law (2.11, 2.12).** In high dimension and for large $\varepsilon$ there are targets whose Hessian bounds have ratio at most $1+\delta$, with variances of order $\varepsilon$, from which the flow and the particles started at the standard Gaussian stay separated for all time. For centered analytic targets of comparable variance ($\tfrac12I\preceq D^2U\preceq2I$, $\tfrac12I\preceq\mathrm{Cov}(p)\preceq2I$, $\varepsilon\le\min(1,\lambda_{\min}(\mathrm{Cov}(p)))$) and small steps $h$, a discrepancy larger than an explicit maximum over stationary laws does not persist from the $K$-th iterate on, for $K\le e^{b/(2h)}$, up to a probability tending to zero. Whether a smaller one can persist is open.
- **The regularization parameter (2.13–2.15).** For targets with $mI\preceq D^2U\preceq LI$, $m\varepsilon$ small, and absolutely continuous initial laws, the long-time error in $W_2$ is at most $C(d,L/m)\sqrt{\varepsilon/(1+\log(1/(m\varepsilon)))}$. For $d\ge3$ and $m<L$ this dependence on $\varepsilon$ is sharp. A single target with $C^k$ potential attains the lower bound along a subsequence of any given sequence $\varepsilon_j\to0$, with a constant depending on $k$. If the parameter $\varepsilon(t)>0$ is nonincreasing and tends to zero, at any rate and possibly with jumps, and the target has a Gaussian moment, then from every absolutely continuous initial law of finite second moment the unique characteristic solution converges to the target in $W_2$. The target need not be log-concave or have a density.

## The formalization

All 60 numbered results of the paper (15 theorems, 9 propositions, 30 lemmas, 3 corollaries, 3 remarks) are stated and proved in Lean, and also the claims of 389 further places in the text, the proofs and the appendices (a few repeat each other or a numbered result). The only axioms are the three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

- **One printed sentence is false as it stands** and is proved with an additional hypothesis: the last sentence of Proposition C.11. The counterexample is proved too. No other result of the paper is affected.
- **No result is assumed.** Results from the literature that the proofs need are proved in Mathlib, in Tau Ceti or here.
- **The proofs do not always follow the printed ones.** Steps that Lean replaces by another argument are listed; they are not proved as printed.

| Question | Document |
|---|---|
| Which Lean theorem states a given result? | [Correspondence](docs/CORRESPONDENCE.md) |
| How do the Lean statements differ from the printed ones? What is not claimed? | [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md) |
| Which steps of printed proofs were replaced? | [Replaced steps](docs/REPLACED-STEPS.md) |
| What was checked, how, and what do the checks not show? | [Verification](docs/VERIFICATION.md) |

| Directory | Content |
|---|---|
| [`lean/SinkhornGradientFlowComparator`](lean/SinkhornGradientFlowComparator) | The statements, in files that import only Mathlib and Tau Ceti. **Start here** to read what is proved. |
| [`lean/SinkhornGradientFlow`](lean/SinkhornGradientFlow) | The library with the proofs, ordered by topic. |
| [`docs`](docs) | The documents named above. |
| [`paper`](paper) | The manuscript, unchanged. |

The statements are in the following groups, in the order of the paper. Each group is one `Challenge.lean` with the definitions that it needs. The table counts each mapped declaration once; the files repeat definitions, and a theorem where a definition needs it.

<!-- groups -->
| Group | Content | Mapped declarations | Theorems | Definitions |
|---|---|---|---|---|
| [`Flow1`](lean/SinkhornGradientFlowComparator/Flow1/Challenge.lean) | The Sinkhorn gradient flow and its approximation by particles: Theorem 2.1, Lemma 3.1, Lemma 3.3, Lemma 3.4, Proposition 3.5, Proposition 3.6 | 83 | 80 | 44 |
| [`Flow2`](lean/SinkhornGradientFlowComparator/Flow2/Challenge.lean) | The Sinkhorn gradient flow and its approximation by particles: Theorem 2.2, Lemma 3.2 | 49 | 57 | 77 |
| [`Gaussian1`](lean/SinkhornGradientFlowComparator/Gaussian1/Challenge.lean) | Convergence of the Sinkhorn gradient flow to Gaussian targets: Theorem 2.3, Proposition 2.4, Proposition 4.1, Remark 4.2, Lemma 4.3 | 65 | 60 | 66 |
| [`Gaussian2`](lean/SinkhornGradientFlowComparator/Gaussian2/Challenge.lean) | Convergence of the Sinkhorn gradient flow to Gaussian targets: steps of the proofs around Theorem 2.3 | 27 | 34 | 68 |
| [`Failure1`](lean/SinkhornGradientFlowComparator/Failure1/Challenge.lean) | Lyapunov stability and failure of convergence for the Sinkhorn gradient flow: Theorem 2.5 | 84 | 74 | 52 |
| [`Failure2`](lean/SinkhornGradientFlowComparator/Failure2/Challenge.lean) | Lyapunov stability and failure of convergence for the Sinkhorn gradient flow: Theorem 2.6, Theorem 2.7, Proposition 5.5, Lemma 5.9, Lemma 5.10, Lemma 5.11 | 47 | 50 | 91 |
| [`Failure3`](lean/SinkhornGradientFlowComparator/Failure3/Challenge.lean) | Lyapunov stability and failure of convergence for the Sinkhorn gradient flow: Lemma 5.1, Corollary 5.3, Corollary 5.4 | 40 | 46 | 80 |
| [`Failure4`](lean/SinkhornGradientFlowComparator/Failure4/Challenge.lean) | Lyapunov stability and failure of convergence for the Sinkhorn gradient flow: Theorem 5.2 | 21 | 27 | 117 |
| [`Failure5`](lean/SinkhornGradientFlowComparator/Failure5/Challenge.lean) | Lyapunov stability and failure of convergence for the Sinkhorn gradient flow: Lemma 5.6, Lemma 5.8 | 22 | 22 | 76 |
| [`Failure6`](lean/SinkhornGradientFlowComparator/Failure6/Challenge.lean) | Lyapunov stability and failure of convergence for the Sinkhorn gradient flow: Lemma 5.7 | 15 | 22 | 109 |
| [`Failure7`](lean/SinkhornGradientFlowComparator/Failure7/Challenge.lean) | Lyapunov stability and failure of convergence for the Sinkhorn gradient flow: steps of the proofs around Proposition 5.5 | 11 | 16 | 128 |
| [`Line1`](lean/SinkhornGradientFlowComparator/Line1/Challenge.lean) | The Sinkhorn gradient flow on the line: Theorem 2.8, Lemma 6.1, Lemma A.1, Lemma A.3 | 60 | 57 | 70 |
| [`Line2`](lean/SinkhornGradientFlowComparator/Line2/Challenge.lean) | The Sinkhorn gradient flow on the line: Theorem 2.9, Remark 6.2, Lemma A.2 | 41 | 45 | 67 |
| [`Ranks1`](lean/SinkhornGradientFlowComparator/Ranks1/Challenge.lean) | Particle steps up to one for the Sinkhorn divergence on the line: Theorem 2.10, Remark 6.3, Lemma B.1 | 68 | 68 | 47 |
| [`Ranks2`](lean/SinkhornGradientFlowComparator/Ranks2/Challenge.lean) | Particle steps up to one for the Sinkhorn divergence on the line: Proposition B.2 | 72 | 64 | 70 |
| [`Ranks3`](lean/SinkhornGradientFlowComparator/Ranks3/Challenge.lean) | Particle steps up to one for the Sinkhorn divergence on the line: steps of the proofs around Theorem 2.10 | 40 | 43 | 87 |
| [`Ranks4`](lean/SinkhornGradientFlowComparator/Ranks4/Challenge.lean) | Particle steps up to one for the Sinkhorn divergence on the line: steps of the proofs around Theorem 2.10 | 47 | 53 | 83 |
| [`Ranks5`](lean/SinkhornGradientFlowComparator/Ranks5/Challenge.lean) | Particle steps up to one for the Sinkhorn divergence on the line: steps of the proofs around Theorem 2.10 | 29 | 35 | 92 |
| [`Initial1`](lean/SinkhornGradientFlowComparator/Initial1/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: Theorem 2.11, Theorem 2.12, Proposition 7.1, Lemma C.1, Lemma C.4 | 62 | 64 | 55 |
| [`Initial2`](lean/SinkhornGradientFlowComparator/Initial2/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: Corollary 7.2 | 41 | 49 | 78 |
| [`Initial3`](lean/SinkhornGradientFlowComparator/Initial3/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: Proposition 7.3 | 30 | 34 | 92 |
| [`Initial4`](lean/SinkhornGradientFlowComparator/Initial4/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: Lemma C.2, Lemma C.5, Lemma C.7, Lemma C.9, Lemma C.10 | 19 | 22 | 89 |
| [`Initial5`](lean/SinkhornGradientFlowComparator/Initial5/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: Lemma C.3, Lemma C.6, Lemma C.8, Proposition C.11 | 17 | 17 | 100 |
| [`Initial6`](lean/SinkhornGradientFlowComparator/Initial6/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: steps of the proofs around Proposition 7.1 | 9 | 17 | 129 |
| [`Initial7`](lean/SinkhornGradientFlowComparator/Initial7/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: steps of the proofs around Proposition 7.1 | 19 | 24 | 104 |
| [`Initial8`](lean/SinkhornGradientFlowComparator/Initial8/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: steps of the proofs around Proposition 7.1 | 13 | 18 | 130 |
| [`Initial9`](lean/SinkhornGradientFlowComparator/Initial9/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: steps of the proofs around Proposition 7.1 | 3 | 9 | 110 |
| [`Initial10`](lean/SinkhornGradientFlowComparator/Initial10/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: steps of the proofs around Proposition 7.1 | 9 | 15 | 138 |
| [`Initial11`](lean/SinkhornGradientFlowComparator/Initial11/Challenge.lean) | The Sinkhorn gradient flow from Gaussian initial laws: steps of the proofs around Proposition 7.1 | 2 | 8 | 68 |
| [`Regularization1`](lean/SinkhornGradientFlowComparator/Regularization1/Challenge.lean) | Dependence of the Sinkhorn gradient flow on the regularization parameter: Theorem 2.13, Theorem 2.14, Theorem 2.15, Lemma 8.1, Lemma 8.2 | 64 | 65 | 72 |
| [`Regularization2`](lean/SinkhornGradientFlowComparator/Regularization2/Challenge.lean) | Dependence of the Sinkhorn gradient flow on the regularization parameter: Lemma 8.3 | 43 | 54 | 99 |
| [`Regularization3`](lean/SinkhornGradientFlowComparator/Regularization3/Challenge.lean) | Dependence of the Sinkhorn gradient flow on the regularization parameter: steps of the proofs around Theorem 2.13 | 21 | 27 | 109 |
| [`Regularization4`](lean/SinkhornGradientFlowComparator/Regularization4/Challenge.lean) | Dependence of the Sinkhorn gradient flow on the regularization parameter: steps of the proofs around Theorem 2.13 | 13 | 19 | 116 |
| [`Regularization5`](lean/SinkhornGradientFlowComparator/Regularization5/Challenge.lean) | Dependence of the Sinkhorn gradient flow on the regularization parameter: steps of the proofs around Theorem 2.13 | 12 | 18 | 94 |
<!-- /groups -->

"Lines" in the comments are lines of the TeX file.

## Building and checking

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake exe cache get
lake build SinkhornGradientFlow
```

This downloads Mathlib in compiled form and compiles the needed part of Tau Ceti (about 2,000 modules) and the project (about 1,350 modules). On Linux the limit `vm.max_map_count` may have to be raised, for instance to 1048576. The checks:

```bash
python3 scripts/check-sources.py   # text only: no sorry; the declarations in the Challenges and the approved statements are those of the library, word for word
lake build SinkhornGradientFlowComparator
python3 scripts/check-axioms.py    # the axioms of every compared theorem
scripts/verify-comparator.sh       # lake comparator with all kernels of the toolchain (Linux, needs bubblewrap)
```

`lake comparator` checks that the library proves the statements in `Challenge.lean`, including all definitions behind them, and has the proofs checked by Lean's kernel and by the independent kernels that come with the toolchain. In ten of the 34 groups one of these, `lean4lean`, needs a higher recursion limit than its default; the script sets it (see [Verification](docs/VERIFICATION.md#checks-of-the-files-in-this-repository)). Whether a statement expresses the claim in the paper is a separate question, which only a reader can decide.

## Use of AI

The title page of the paper says that the author directed the work and that OpenAI's Astra-6.3 wrote the paper. The Lean code and the documentation in this repository were written by AI agents in Claude Code, also under the author's direction. Statements and proofs were reviewed by other instances of the same kind of model, which had not written them. The author approved the statements of the numbered results and the definitions behind them. This is not a review by independent human experts. The proofs do not rest on trust in these models, since Lean's kernel checks them; that the statements say what the paper says does rest on the reviews and on the author's approval.

## License

Copyright 2026 Matthew Rosenzweig. The Lean code, the scripts and the documentation are licensed under the [Apache License 2.0](LICENSE). The manuscript in [`paper`](paper) is not covered by it, and this repository grants no license to it; see [`paper/README.md`](paper/README.md), also for the separate license of the record on Hexagon.

Four files contain code adapted from Tau Ceti, also under the Apache License 2.0; see [`lean/third_party`](lean/third_party/README.md). The project depends on Mathlib and Tau Ceti and on the packages which they use (Batteries, Aesop, Qq, ProofWidgets, Plausible, ImportGraph, LeanSearchClient), all under the Apache License 2.0, and on lean4-cli (MIT). The build downloads them; they are not contained in this repository.

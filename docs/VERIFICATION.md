# Verification

What was checked, on which files, and what these checks do not show.

## How the statements were made

The statements of the 60 numbered results, eleven core facts and the definitions behind them were written first. AI agents that had not written them compared them with the paper. The author then approved the exact text. Two statements were changed later, each with the author's approval: in Theorem 2.5 the last clause is for real times, as printed (the first version had integer times); in Proposition C.11 the error is assumed locally bounded ([errata](ERRATA-AND-DEVIATIONS.md#erratum)).

The statements of the further claims were written during the work and compared with the paper by agents that had not written them. The author did not approve these one by one. Each proof was reviewed by an agent that had not written it. In part of the work the reviewer of a proof had written the statement; such statements have a second review by another agent.

The completed library was verified on December 28, 2026, before this repository was prepared, with Lean 4.37.0 on Linux:

| Check | Result |
|---|---|
| Build from source of the project and of the part of Tau Ceti that it uses | all 1,346 and 2,029 modules, no `sorry`, no axiom of its own |
| Comparison of 80 theorems (the 60 results, the core facts and nine existence statements behind definitions) with the approved text, by `con-ron`; proofs by `nanoda` | 80 of 80 |
| `leanchecker` (replay by Lean's kernel) | 1,345 modules (all except the root file, which only imports) |
| Axioms | 1,345 modules, only `propext`, `Classical.choice`, `Quot.sound` |
| `nanoda` and `con-ron` on all public theorems with everything that they use, including Mathlib | about 130,000 declarations accepted |

These reviews are not documented in this repository, and neither are the logs of these runs. The runs concern the library before the changes listed next. The checks of the files in this repository are described [below](#checks-of-the-files-in-this-repository) and can be repeated.

## What was changed for this repository

- **Comments.** References to working files were removed. The code outside comments is the same, character for character, in all 1,346 files, apart from the four words named next.
- **Visibility in four places.** `Slow/ProfileFlow.lean` imports `Slow/DecaySource.lean` publicly, and the definitions `PTwo.mapIso`, `idLp` and `HasRetained` are marked `@[expose]`. Both are needed for the option described next. No name, statement or value changed.
- **One option.** The library is built with `backward.proofsInPublic`. Without it Lean moves a proof written with `by` inside a definition or a statement into an auxiliary theorem whose private name contains the name of the file. Such a definition or statement in a `Challenge.lean` would then differ from the one in the library, although the text is the same. The option is set in `lakefile.toml`, and again in each `Challenge.lean`, because the Palomar registry compiles that file without the settings of the project. It changes only where these proofs are stored. The kernel checks them all the same.
- **One file more.** [`Erratum/FirstContact.lean`](../lean/SinkhornGradientFlow/Erratum/FirstContact.lean) has the counterexample to the printed last sentence of Proposition C.11. Its proof was checked before, outside the library. The root file `SinkhornGradientFlow.lean` does not import it.
- **The Challenges** in `SinkhornGradientFlowComparator` were made for this repository.

Because of the option the library was built and checked again as a whole.

## Checks of the files in this repository

<!-- results -->
On December 30 and 31, 2026, with Lean 4.37.0 on Linux:

| Check | Result |
|---|---|
| `lake comparator`, statements: the 1,313 theorem entries of the 34 groups (1,139 different theorems) and every definition behind them agree with the library | 34 of 34 groups |
| `lake comparator`, axioms: only `propext`, `Classical.choice`, `Quot.sound` | 34 of 34 groups |
| Proofs, with `--paranoid`: Lean's kernel, Lean's kernel with stricter settings, `nanoda`, `con-ron`, `con-leche` | 34 of 34 groups, each accepted by all five |
| Proofs, `lean4lean` | 24 groups at its default limits, 10 groups with a higher recursion limit |
| `leanchecker`: replay by Lean's kernel | 1,346 modules (all except the root file, which only imports) |
| Axioms of everything in the library, through all that it uses | 22,289 constants, including those that Lean generates, in 1,347 modules, only the three axioms above |

**About `lean4lean`.** In 10 groups (`Flow2`, `Initial1`, `Initial2`, `Initial5`, `Initial6`, `Initial7`, `Initial8`, `Initial9`, `Initial10`, `Initial11`) `lean4lean` first stopped with "deep recursion detected" at `SGF.EndText.Setup.exists_tolerance`, whose proof contains the number `t ^ 30000`. It did not find an error, but it did not finish either, so `lake comparator --paranoid` rejects these groups as a whole. They were run a second time with `lean4lean --config:recDepth=100000` and a stack of 1 GB, and then it accepted them. These settings change how far it computes, not what it accepts. `scripts/verify-comparator.sh` uses them for these groups.
<!-- /results -->

## The files in `SinkhornGradientFlowComparator`

Each `Challenge.lean` contains the definitions that its theorems need, word for word as in the library and in the same order, and the statements with `sorry` in place of the proofs (two lemmas in `Failure7`, `SGF.Arr.dg_apply` and `SGF.Arr.dgL_apply`, keep their proof `rfl`, because Lean uses such lemmas in another way when it writes the small proofs inside the definitions after them). It imports only Mathlib and Tau Ceti. `Solution.lean` only imports the library. So `lake comparator` compares the statements directly with those of the library, under the same names.

A Challenge contains one line of code that runs, several times: `run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}`. Lean stores small proofs inside a definition, for instance that `2` is at least two, as helper theorems, and uses such a theorem again for later definitions of the same file. The library consists of many files and a Challenge of one, so the names of the helper theorems would differ although the text is the same. The line empties the list of helper theorems that can be used again. It stands where the definitions of the next file of the library begin. Two kinds of lines in front of single declarations have the same purpose:

- `set_option bootstrap.genMatcherCode false in` gives a second recursive definition in a Challenge its own helper function for `match`, as in its own file of the library;
- `attribute [-instance] … in` hides instances that the file of the library does not know or finds later: `SGF.fact12`, which repeats an instance of Mathlib, `SGF.instIsProbabilityMeasureProdOptimalPlan_1`, which repeats one of the library, and the instances of Mathlib `IsModuleTopology.toContinuousSMul`, `LocallyConvexSpace.toPolynormableSpace` and `InnerProductSpace.toNormedSpace`. In one declaration, `attribute [local instance 1001] PolynormableSpace.continuousSMul in` puts an instance first. Lean then writes the same one of two equivalent instances into the statement or into a small proof inside a definition.

These lines have no influence on the meaning of a definition or statement, and for the theorems nothing depends on trust in them: `lake comparator` compares the results, and without the lines it rejects the Challenge. The mark `@[no_expose]` in a Challenge says, as in the library, that the body of a definition is not visible in other files.

Two things are added in the Challenges: a comment above each theorem that says where the claim stands in the paper, and docstrings for definitions that have none in the library.

Together the files contain every declaration that the [correspondence table](CORRESPONDENCE.md) names. A group whose theorems are steps of a proof states the numbered result to which they lead once more.

`scripts/check-sources.py` checks the text of all this without Lean: each declaration of a Challenge is one of the library; every link of the correspondence table leads to the named declaration; each name of the table is in the group that the table gives. It also compares the approved definitions and statements with the hashes in [`scripts/approved.json`](../lean/scripts/approved.json). These hashes were computed from the approved text, not from the files of this repository; the one exception is `code_rank`, where the library leaves out the type of an implicit argument that Lean infers.

This check reads the text of declarations. It does not compare the commands around them, such as `variable` or `open`, which can change what a declaration means. `lake comparator` does: it compares the elaborated theorems of a group and every definition that they use. Some definitions in a Challenge are used by no theorem of that group. They stand there because the correspondence table names them or because another definition of the group needs them, and are compared as text only, unless a theorem of another group uses them.

## What these checks do not show

- **Fidelity.** No program can check that a Lean statement expresses the claim of the paper. That rests on the reviews by AI agents and, for the numbered results, on the approval by the author. All these agents are instances of the same kind of language model, so a misreading that they share would not show. There was no review by independent human experts.
- **The steps of the printed proofs.** They are covered only as far as the correspondence table says. The [replaced steps](REPLACED-STEPS.md) are not proved as printed.
- **Examples of the hypotheses.** For many statements that the hypotheses can be met was judged by reading only.
- **The dependencies.** Mathlib was used in the compiled form that its project distributes. The kernels check every declaration of Mathlib and Tau Ceti that the theorems need. `leanchecker` was run on the modules of this project only.
- **Independence of the kernels.** The kernels of `lake comparator` read the same exported file. An error in the export could affect all of them.

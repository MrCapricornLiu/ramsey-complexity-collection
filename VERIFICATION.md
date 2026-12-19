# What Lean checks

Each paper ends with **Formal statements and scope**. Start there to see which Lean declarations express the claims, which conclusions follow by combining several declarations and which arguments are given in the text alone. For C1–C6, C5K and C5R, the [theorem index](verification/INDEX.md) links directly to the named propositions and their proofs, and the [appendix name index](verification/NAMES.md) also includes definitions and auxiliary results cited by short names. For C0, see the [C0 proof index](verification/C0/INDEX.md) and [C0 verification report](verification/C0/VERIFICATION.md).

## Guide by paper

Links in the middle column lead to representative Lean statements. The appendices describe how the individual statements fit together.

| Paper | Main formal results | Where to read the remaining arguments |
| --- | --- | --- |
| [C0](papers/C0/paper.pdf) | [Simultaneous finite and limiting bounds](formal/Ramsey/Paper/Results.lean#L16-L72) for [all vertex labelings](formal/Ramsey/Paper/Statement.lean#L37-L45), [multipartite degree](formal/Ramsey/Scale/Upper.lean#L34-L42), [general CNF bounds](formal/Ramsey/Paper/ClauseBounds.lean#L121-L188) and [edge-change resilience](verification/C0/resilience/Resilience.lean#L146-L197) | [Appendix B](papers/C0/source/verification.tex) and the [C0 verification report](verification/C0/VERIFICATION.md) cover the general clique-size extension, asymptotic notation, examples and Appendix A comparisons proved in the text. |
| [C1](papers/C1/paper.pdf) | [Regular resolution trees](formal/Ramsey/TreeProfile/Goal.lean#L42-L44), the [large-budget bounds](formal/Ramsey/Palette/MaximumChallenge.lean#L58-L61) and the [lower](formal/Ramsey/Expansion/Goal.lean#L19-L26) and [upper](formal/Ramsey/Capacity/Goal.lean#L19-L24) degree bounds for small budgets | [Appendix B](papers/C1/source/verification.tex) identifies the small-budget affine arguments, the common witness comparison and evaluation-time claims proved in the text. |
| [C2](papers/C2/paper.pdf) | [Ordered positions](formal/Ramsey/Unary/Targets.lean#L78-L82), [fixed lists](formal/Ramsey/Unary/AdditionsGoal.lean#L15-L21), support counts at half density ([lower bound](formal/Ramsey/Unary/EditGoal.lean#L27-L33), [level size](formal/Ramsey/Unary/AdditionsGoal.lean#L23-L31)), [compilation to sequences](formal/Ramsey/Unary/CompilationGoal.lean#L21-L26) and [actual operands](formal/Ramsey/Unary/ActualGoal.lean#L65-L69) | [Appendix A](papers/C2/source/verification.tex) explains the field-size convention, the block presentation and the alternative pigeonhole argument. |
| [C3](papers/C3/paper.pdf) | The [induced-cost lower bound](formal/Ramsey/Transversal/DenseGoal.lean#L29-L33) and [matching constructions](formal/Ramsey/Transversal/UpperGoal.lean#L64-L68), the [minimum clause fraction](formal/Ramsey/ReserveJanson/MinimumGoal.lean#L53-L55) and [stability](formal/Ramsey/ReserveJanson/StabilityGoal.lean#L60-L62) for the binary Ramsey application with $3m$ positions | [Appendix A](papers/C3/source/verification.tex) explains the endpoint at $\eta=1$. The unrestricted-length total-cost theorem uses additional extension, restriction and stability arguments in the text. |
| [C4](papers/C4/paper.pdf) | The [shared-line construction](formal/Ramsey/CellDag/Goal.lean#L27-L30), [decision trees](formal/Ramsey/CellTree/Goal.lean#L25-L28), [local degree bounds](formal/Ramsey/Window/Challenge.lean#L48-L50) and [low-degree leaf lower bounds](formal/Ramsey/Prune/Goal.lean#L53-L56) | [Appendix E](papers/C4/source/verification.tex) describes the precise encodings, how to infer the asymptotic ratio from the numerical inequalities and the alternative erasure argument. |
| [C5](papers/C5/paper.pdf) | The [strict-input separation](formal/Ramsey/Excess/Goal.lean#L23-L25) on Ramsey formulas, the [detection problem](formal/Ramsey/Excess/PatternGoal.lean#L26-L30) and the [cost formula](formal/Ramsey/Critical/Challenge.lean#L39-L44) | [Appendix B](papers/C5/source/verification.tex) distinguishes the verified clause bounds from the general constructions for arbitrary inputs and weakened initial lines. |
| [C5K](papers/C5K/paper.pdf) | The [two lower bounds](formal/Ramsey/CliqueScale/Goal.lean#L17-L20), including the common constant and the [construction](formal/Ramsey/CliqueLift/Goal.lean#L53-L57) for all sufficiently large numbers of colors | [Appendix A](papers/C5K/source/verification.tex) relates the integer parameters in Lean to the more general calculation with real parameters. |
| [C5R](papers/C5R/paper.pdf) | The [uniform multicolor lower bound](formal/Ramsey/Triangular/Goal.lean#L21-L25), including the choice of a threshold independent of the number of colors | [Appendix B](papers/C5R/source/exact.tex#L65) details the multilayer formalization. Appendix A gives the deletion calculation and the comparison with earlier bounds. |
| [C6](papers/C6/paper.pdf) | Row spaces, rank patterns, [operand bounds](formal/Ramsey/AdaptiveCode/StrengthGoal.lean#L41-L47) and [finite-field semantic proofs](formal/Ramsey/AdaptiveCode/EquationGoal.lean#L39-L49), with several binary specializations | [Appendix C](papers/C6/source/verification.tex) identifies the binary reductions combining separate encodings with one-sided edits, the additional obstructions and the comparisons proved in the text. |

## Verification profiles

A profile is a choice of Lean imports and checks. Its `pairs.tsv` lists the proof name on the left and a separately defined closed proposition on the right. `inspect.txt` supplies additional names for inspection. The links in the table lead to these pairs and to the corresponding records.

| Used by | Profile | Pairs | Purpose |
| --- | --- | ---: | --- |
| C1, C4, C5, C6 | [extended](verification/extended/pairs.tsv) · [record](verification/extended/proof/) | 65 | Shared binary Ramsey results and supporting statements from the broader development |
| C1 | [sensitivity](verification/sensitivity/pairs.tsv) · [record](verification/sensitivity/proof/) | 7 | Relabeling budgets, trees and degree |
| C2 | [cliqueNext](verification/cliqueNext/pairs.tsv) · [record](verification/cliqueNext/proof/) | 22 | List, order, edit and half-density results |
| C2 | [compiler](verification/compiler/pairs.tsv) · [record](verification/compiler/proof/) | 2 | Conversion to proof sequences |
| C2 | [actual](verification/actual/pairs.tsv) · [record](verification/actual/proof/) | 3 | Supports found in multiplication operands |
| C3 | [lists](verification/lists/pairs.tsv) · [record](verification/lists/proof/) | 22 | Induced costs for transversals |
| C3 | [totalCost](verification/totalCost/pairs.tsv) · [record](verification/totalCost/proof/) | 101 | Binary Ramsey instance, stability and proof consequences |
| C4 | [cellTree](verification/cellTree/pairs.tsv) · [record](verification/cellTree/proof/) | 4 | Tree constructions |
| C4 | [cellDag](verification/cellDag/pairs.tsv) · [record](verification/cellDag/proof/) | 14 | Constructions with line reuse |
| C4 | [prune](verification/prune/pairs.tsv) · [record](verification/prune/proof/) | 6 | Lower bounds on leaves and depth |
| C5 | [charge](verification/charge/pairs.tsv) · [record](verification/charge/proof/) | 8 | Detection, interpolation and separation |
| C5K | [paletteLift](verification/paletteLift/pairs.tsv) · [record](verification/paletteLift/proof/) | 4 | Clique sizes four and six |
| C5R | [multicolourClean](verification/multicolourClean/pairs.tsv) · [record](verification/multicolourClean/proof/) | 4 | Uniform diagonal bound |
| C6 | [filters](verification/filters/pairs.tsv) · [record](verification/filters/proof/) | 24 | Graph-dependent encodings |

The [record table](verification/records.tsv) counts 286 entries. The pair for `Ramsey.Palette.Maximum.tradeoff` occurs twice, leaving 285 distinct pairs. The union includes 1,858 inspected names and 1,267 shared Lean modules, excluding the top-level import root. The counts include intermediate lemmas, encodings and supporting results. Several statements can contribute to one theorem.

## C0 standalone records

C0 shares 102 core Lean modules and the same Lean 4.35.0 / mathlib lock with the 14 joint profiles, adds nine paper-specific modules in [formal/Ramsey/Paper/](formal/Ramsey/Paper/) and four edge-change modules in [verification/C0/resilience/](verification/C0/resilience/), and keeps its own archived verification bundle under [verification/C0/](verification/C0/). Its core build checks nine theorem–goal pairs across 109 local modules (1,323 distinct declarations and 356 audited names), plus one pair and 73 declarations for Corollary 7.3. See the [C0 verification report](verification/C0/VERIFICATION.md), the [C0 proof index](verification/C0/INDEX.md), and the [offline checker](verification/C0/check.py).

## Joint verification

The [joint replay record](verification/combined.txt) covers a fresh build of the 14 profiles for C1–C6, C5K and C5R. Counting the import root gives 1,268 modules. The inventory contains 16,427 distinct local declarations, including definitions and automatically generated auxiliary declarations. The record gives the exact type checks, the digest of the export containing all local declarations and their dependencies, and the outcome of each kernel run. The [reproduction guide](REPRODUCE.md) explains how to regenerate it with the combined inspector. The two-build comparisons below concern the individual profiles.

## Reading a record

The [combined root](formal/Ramsey.lean) imports the union of the profile roots. Individual builds instead take their `Ramsey.lean` and `Negative.lean` from the selected profile and the other files from [formal](formal/). Each profile has a `source.sha256` manifest over that layout. The negative control adds a premise to a proof in a separate module. It is excluded from the combined root and the positive exports.

Each `proof/` directory contains records from two builds, A and B. Each started with no local project objects and used the same locked package cache. One build of `extended` resumed after an interruption in the same clean staging directory. The default checks for `sensitivity` and `cliqueNext` were rerun after interruptions. The records contain the completed checks.

1. [Types.lean](verification/Types.lean) checks that each theorem has the exact named proposition as its type, with the proposition defined in another module. It also tries an extra premise and a different target. See `types.txt`.
2. [Inventory.lean](verification/Inventory.lean), [Signatures.lean](verification/Signatures.lean) and `Audit.lean` inspect the compiled declarations, their types and axiom dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See `inspection.txt` and `axioms.txt`.
3. [exports.py](verification/exports.py) checks the exported declaration kinds, coverage and axioms. The comparator rejects the changed theorem in `Negative.lean`. The explicit export passes Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default. See `A-replay.log` and `B-replay.log`. The deliberate rejection inside each run has exit code 1.
4. `A-compare.log` records the byte comparison of twelve artifacts, including the full proof exports, and the cross-build comparator run. `B-default.log` records a separate `lake check` with no explicit export. The two builds use the same mathematical source.
5. `summary.json` records the file hashes, including those for the large exports, raw signatures and declaration inventories that are regenerated locally. `verified.sha256` covers the distributed records and profile inputs. Local directory and launcher names in logs are replaced with placeholders.

The [offline checker](verification/check.py) checks consistency between the supplied records and sources. The [reproduction guide](REPRODUCE.md) gives separate commands for running Lean and the kernels. Assessing the mathematical interpretation of a statement requires reading its definitions and hypotheses. The records do not establish priority or certify the surrounding prose.

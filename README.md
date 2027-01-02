# A sharp bound for power domination in cubic graphs of girth at least five

**Peiwei Wu, Qian Peng**

Sole corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Preprint and Lean archive, Zenodo v1.0.1](https://doi.org/10.5281/zenodo.25698416) · [All versions](https://doi.org/10.5281/zenodo.25696642) · [Statement module](PowerChallenge.lean) · [Proof entry point](PowerSolution.lean)

A seed observes itself and all its neighbors. An observed vertex with exactly one unobserved neighbor can then force that neighbor. The power domination number γ_P(G) is the smallest number of seeds that eventually observe every vertex.

For a finite connected simple cubic graph of girth at least five on n vertices, **6γ_P(G) ≤ n + 2**. The construction finds at most ⌊(n + 2)/6⌋ seeds for every ordering of the vertices. For each integer ℓ ≥ 2 there is a graph in this class with n = 12ℓ − 2 and γ_P(G) = 2ℓ. Already at ℓ = 2 the two copies of J joined by a bridge need four seeds on 22 vertices. These equalities force the additive two, and the ratios tend to 1/6.

**What the time bound measures.** The bound `(PD.Work.compute G vs).ticks ≤ 160(n+1)^6` applies only to the eager work counter for materialized tables. Two universal tests in `PD.Scan.check` inside `PD.algorithm` can enumerate all 2^n vertex subsets. The theorem gives no polynomial time bound for that reference search and covers neither compiled runtime nor the paper's optimized `O(n^3)` implementation.

## Six Comparator targets

[Comparator](comparator.json) selects the four numbered results below in manuscript order, followed by two proofs about the graph J. The statement module gives all definitions and leaves these six proofs open.

| Source in v1.0.1 | Declaration | What the statement guarantees |
| --- | --- | --- |
| Theorem 1, §§1, 6–7 | [`PD.sharp_bound`](Power/Numbered.lean#L95) | For every graph as above, the minimum obeys the bound. For any duplicate-free, exhaustive vertex list, `Work.compute` returns a power dominating set within the size bound and satisfies the tick bound. The second conjunct gives the exact minimum for an example at every ℓ ≥ 2. |
| Proposition 2, §§2 and 6 | [`PD.component_bound`](Power/Graph.lean#L65) | In the same graph class, for **every** sound initial observation set O and residual component D, some additional S ⊆ D observes D and satisfies 6·card(S) ≤ card(D) + 2. |
| Lemma 3, §3 | [`PD.finish`](Power/Finish.lean#L124) | In a sound state, let F be a fort of four unobserved vertices. One unobserved seed in N[F] makes all of N[F] interior if at most three ports are unobserved, or if exactly four are unobserved **and the four labels form an independent set**. |
| Lemma 4, §4 | [`PD.exit_lemma`](Power/Numbered.lean#L71) | Let D be a residual component of a sound state. Assume the relative bound for every strictly smaller component at every sound state of the same graph. It follows for D if D contains the four labels of a fort with exactly one unobserved port, or an entirely unobserved copy of J. |
| Figure 1, §4 | [`PD.piece_symm`](Power/Sharp.lean#L30) | For any two of the eleven indices, if y occurs in `nbr x`, then x occurs in `nbr y`. |
| Figure 1, §4 | [`PD.piece_loopless`](Power/Sharp.lean#L36) | For every index x in `Fin 11`, x is absent from `nbr x`. |

The four numbered results use a finite vertex type `V : Type`. A Mathlib `SimpleGraph` is undirected and loopless. `Cubic` specifies the exact three neighbors of every vertex. `High` rules out triangles and requires a repeated opposite vertex on every closed walk of length four, excluding precisely the simple four-cycles at that length. The first two results require connectedness, including nonemptiness. The two local lemmas retain cubicity and girth without requiring connectedness.

The first conjunct of Theorem 1 assumes decidable vertex equality and adjacency. The proof library also gives [`PD.universal_bound`](Power/Graph.lean#L70) without a supplied adjacency decision. Proposition 2 and Lemma 3 take decidable equality. Lemma 4 needs neither decision as input. The equality clause is existential, with finite vertices and decidable equality. It gives no classification of extremizers. The examples use bridges, and sharpness within the planar or bridgeless subclasses remains outside the claim.

## Reading the graph definitions

- [`Seen` and `gamma`](Power/Basic.lean) encode finite forcing derivations and the least feasible natural number. All vertices together witness feasibility. A force to an already observed vertex changes nothing. `seen_closed` and `seen_le` give the least closed set, `gamma_spec` and `gamma_le` give attainment and minimality, and `cubic_iff` relates the neighbor condition to degree-three regularity.
- [`Sound`](Power/Fort.lean) means closure under forcing and an observed neighbor for each observed vertex. The empty set qualifies. [`R`](Power/Residual.lean) connects distinct unobserved vertices joined by an edge or sharing an observed neighbor. A component is a minimal nonempty unobserved set closed under R. [`component_iff`](Power/Graph.lean#L17) identifies it with a reachability class starting at an unobserved vertex. Observed vertices are isolated in the graph on the full type. If all vertices are observed there is no such component.
- A fort is a nonempty set F such that each outside vertex adjacent to F has at least two neighbors in F. Its vertices are the labels, its outside neighbors are the ports, and N[F] contains both. Interior means observed with every neighbor observed. The independent-vertex hypothesis `PD.Independent G F` in the four-missing-port case of Lemma 3 concerns adjacency **between labels**. It imposes no restriction on port-to-port edges or on the output seed set.
- In Lemma 4 the one missing port is adjacent to a label in D, so residual closure puts it in D too. [`CopyIn`](Power/Numbered.lean#L14) requires an injective edge-preserving map into D. In [Figure 1's graph J](Power/Sharp.lean#L15), indices 0 through 10 denote h, w, x, a, c, b, d, t, v, y, z. All vertices except h already have degree three. Cubicity therefore leaves only h available for attachment. The two Figure 1 targets supply the symmetry and looplessness fields of `PD.piece`.

The independence condition in Lemma 3 matters already on 22 vertices. Start with no observations and take the labels a, b, c, d in one copy of J. All four ports are missing and the edges ab and cd join labels. Making N[F] interior would observe the whole copy, including h, x and v. [One seed cannot do this](Power/Sharp.lean#L84) even with h given for free.

## Construction and cost

Use computable instances of `Fintype V`, `DecidableEq V` and `DecidableRel G.Adj`, and supply a list `vs` containing every vertex once. For `o := PD.Work.compute G vs`, read the answer from `o.value.seeds`. The output need not minimize the seed count. The proof does not assume an oracle for choosing seeds.

[`Work.make`](Power/Work.lean#L51) materializes the list at each arity from the preceding list. Memoization here means local reuse of those values. There is no global cache guarantee. Repetitions count, so arity k gives exactly (n + 1)^k entries. The split search uses k = 2, and [`Work.checkE`](Power/Work.lean#L103) uses k = 4 with `anyRow` and `every`. The model charges every row, including failed tests and rows after the first success. A tick can pay for a fixed finite vertex-table query with counting, a scan entry or a control operation. For instance, a forcing round can inspect targets, sources and alternative neighbors within one table update.

The library theorem [`Work.polynomial_time`](Power/Work.lean#L241) proves equality of the returned `Output` with the [reference algorithm](Power/Main.lean#L39) and bounds ticks by `Work.budget n`. [`work_bound`](Power/Numbered.lean#L89) gives the displayed polynomial. The separate [4n + 1 bound](Power/Main.lean#L42) counts combined solver and run calls. Equality of seeds and call counts transfers no bound on the cost of a call.

In [`Scan.check`](Power/Search.lean#L69), the list restricts which sets matter logically. The two universal tests ask whether every eligible fort has at least four missing ports and whether, after a gain of six, each surviving fort has a missing port. Both can range over the entire type `Finset V`. In [`Work.checkE`](Power/Work.lean#L103), `every` and `anyRow` scan the materialized list. The counter gives no bound on machine instructions, memory, compiler sharing or elapsed seconds. The paper's §6 implementation uses a separate argument based on listing candidates in radius-two neighborhoods.

## How the proof uses the paper

The proof of the relative bound [inducts on fuel](Power/Algorithm.lean#L152) sufficient for the region size. A split charges the residual cut against the gain. Each remaining component accounts for at least two crossing incidences. Otherwise the solver keeps the remaining region together and pulls [disjoint fort packings](Power/Packing.lean#L75) backwards through each step. Within a run, the [two units of slack](Power/Rule.lean#L49) are available only while the observed set is empty. Seed selection never computes a maximum packing.

[Finite cases](Power/Strategy.lean) and [their graph interpretation](Power/Finish.lean) prove Lemma 3. To repair a problematic six-vertex gain, the proof [tries port t](Power/Choice.lean#L232) before [changing to a label](Power/Repair.lean#L259). The [exceptional core](Power/Pieces.lean#L160) supplies a split at the initial state. For sharpness, [rooted graphs are joined by a bridge](Power/Join.lean#L116). The lower bound uses proper forcing-closed supersets for the eleven possible single seeds with h already given. The two-seed construction avoids forcing from h. This proves equality independently of the universal estimate. The exact least-closure interpretation of every Table 1 row, the supplementary Python program and its graph censuses are outside the formal claims.

## Context and provenance

For researchers in domination, zero forcing and extremal graph algorithms, the question is how much eliminating triangles and four-cycles lowers the worst-case seed count. [Dorbec, Henning, Löwenstein, Montassier and Raspaud (2013), Theorem 2.1](https://doi.org/10.1137/120891356) give n/4 for connected cubic graphs other than K₃,₃ by setting k = 1. The exception contains a four-cycle. When the girth is at least five, the bound improves to (n + 2)/6. At n = 22 this cuts the integer guarantee from five seeds to four, and the two joined copies of J require all four.

[Zhao, Kang and Chang (2006), Theorem 5](https://doi.org/10.1016/j.disc.2006.03.037) give n/4 for connected claw-free cubic graphs. [Anderson and Kuenzel (2022), Theorem 2](https://doi.org/10.1016/j.disc.2022.113113) give a sharp n/6 estimate for claw-free, diamond-free cubic graphs. For this comparison we take connected graphs of order at least six. Here each vertex has three pairwise nonadjacent neighbors and so centers an induced claw. Neither claw-free result applies. The same leading coefficient occurs on a disjoint class, where the equality family forces the extra two in the numerator.

[Haynes, Hedetniemi, Hedetniemi and Henning (2002)](https://doi.org/10.1137/S0895480100375831) model monitoring of vertices and edges in electric networks. The formalization follows the vertex rules of Wu and Peng §1. [Smith and Hicks (2022)](https://doi.org/10.1002/net.22056) use fort neighborhoods in a covering formulation. The proof here uses disjoint weighted packings. All five references supply context or comparisons. The four numbered results and proof strategy come from Wu and Peng. Novelty and priority remain unestablished.

## Repository and review

[`PowerSolution`](PowerSolution.lean) publicly imports [`Power`](Power.lean), which exposes the complete proof library. This version adapts the authors' v1.0.1 Lean archive. It checks J one vertex at a time, splits the fort strategy by the possible direct-edge matchings and uses the same term definitions for both decision instances in the Challenge and Solution. [`PowerChallenge`](PowerChallenge.lean) imports only Mathlib. The default targets are `Power` and `PowerSolution` with warnings treated as errors. The Challenge is a separate target. The toolchain is Lean 4.35.0, with Mathlib pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The permitted foundational principles are `propext`, `Classical.choice` and `Quot.sound`.

The archive cites [v1.0.0](https://doi.org/10.5281/zenodo.25696643) for the manuscript. Version 1.0.1 adds the Lean archive and keeps the same manuscript. The archive's replay covers its original 43 roots. In this adaptation, `fin_cases`, explicit case splits and ordinary `decide` replace four uses of the kernel option. A scan of all tracked Lean sources found **0 uses of `decide +kernel` and 0 references to `Lean.ofReduceBool`**. This is a source count. The six `by sorry` placeholders occur only in the Challenge.

**Colab evidence.** The supplied run of `lake comparator --paranoid` is attributed to commit `419dff3057479398742aa70f295f9ff3f6486791`. Both builds and Comparator exited 0. Lean paranoid, lean4lean (7,591 declarations), NanoDa, con-leche and con-ron (7,594 each with `--verified`), and Lean default accepted the solution. **The sandbox was disabled.** The log warns that the run is untrustworthy and does not print the commit hash or command line. This is preliminary evidence for that revision. No new kernel run, protected Palomar verification, registration or independent peer review is claimed.

Peiwei Wu and Qian Peng developed the research program and proof strategy and reviewed the manuscript and formalization scope. They credit Antigravity and Codex with assistance in proof exploration, Lean formalization, verification scripting and manuscript drafting. Codex prepared the registry files, revised the finite proofs and decision instances, and performed a static review. See [formalization.yaml](formalization.yaml) for scope and credits.

**Licensing.** The authors Peiwei Wu and Qian Peng expressly release the Lean 4 formalization in this repository (including both the adapted deposited modules and the comparison files) under the [MIT License](LICENSE). The [Zenodo deposit](https://zenodo.org/records/25698416) retains [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the manuscript and archival bundle.

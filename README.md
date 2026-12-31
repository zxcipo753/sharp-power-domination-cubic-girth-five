# A sharp bound for power domination in cubic graphs of girth at least five

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Sole corresponding author Qian Peng <qianpeng@student.unimelb.edu.au>  
December 28, 2026; expanded December 30, 2026

[Manuscript](main.pdf) · [Manuscript source](main.tex) · [Algorithms and checks](verify.py) · [Citation](CITATION.cff) · [Zenodo record](https://doi.org/10.5281/zenodo.25696642)

## Stage-2 release note · v1.1.1

The update from `v1.1.0` to `v1.1.1` extends the Lean proofs to the correction and fixed-order corollaries. It also gives separate work bounds for the general finite-table search and the algorithm for supplied ring decompositions.

The companion file is `power-domination-cubic-g5-lean4-e2e-v111.tar.gz`. The [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25696642) groups the earlier records [v1.0.1](https://doi.org/10.5281/zenodo.25698416) and [v1.1.0](https://doi.org/10.5281/zenodo.25780740).

## Result

Every connected simple cubic graph $G$ of order $n$ and girth at least five satisfies

$$6\gamma_P(G)\le n+2.$$

Theorem 1 gives a polynomial-time construction and examples with $n=12\ell-2$ and $\gamma_P(G)=2\ell$ for each integer $\ell\ge2$. A packing of disjoint fort neighborhoods accounts for steps that observe fewer than six new vertices. The algorithm never needs to compute a maximum packing.

On indexed adjacency lists the construction runs in linear time. The maximum in this class is $\lfloor(n+2)/6\rfloor$ at every even order $n\ge42$ and is six at order 40. Thus 42 is the least even threshold.

For $n\ge12$, equality in $6\gamma_P(G)\le n+2$ requires four vertex-disjoint copies of the eleven-vertex piece, except for two graphs of orders 22 and 34. In particular, $6\gamma_P(G)\le n$ if the graph is bridgeless or has girth at least six. The bridgeless ring of order $14t$ has power domination number $2t$ for each $t\ge2$. Further bridgeless examples have power domination number $\lfloor n/7\rfloor$ for every even $n\ge36$. The sharp asymptotic coefficient for bridgeless graphs is not determined here.

## Finding a seed set

Use Python 3 with the standard library and assertions enabled. Supply the promised graph as a dictionary of neighbor sets. Both routines return a set of vertices to seed. They need not minimize its size on an individual input.

```python
from verify import close, extremal, linear_seeds, power_set, tree_of_pieces

g = tree_of_pieces(2)
seeds = power_set(g)
assert len(g) == 22 and len(seeds) == 4
assert close(g, seeds=seeds) == set(g)

g = extremal(42)
seeds = linear_seeds(g)
assert len(seeds) == 7 and close(g, seeds=seeds) == set(g)
```

- `power_set(g)` accepts integer labels. It follows the component stack and tests candidate closures by full scans. The direct implementation in the paper takes $O(n^3)$ time. The optional `audit=True` performs an exponential packing check intended only for small instances and compares against the second implementation.
- `linear_seeds(g)` uses labels from 0 through $n-1$. It processes single-exit reductions before interleaving the remaining runs. With an empty start it automatically uses the stronger openings in Section 6.1 when applicable, going directly to the run phase. An ordinary trial stops after at most seven new observations. The time and space bounds assume a word RAM with indexed vertex records. The Python implementation uses dictionaries and sets for convenience.
- Both accept an initial set `old` closed under forcing, with an observed neighbor for each observed vertex. They return only additional seeds. Proposition 2 gives a separate allowance for each initial residual component.
- `tree_of_pieces(leaves)` produces the original equality family for at least two leaves. `extremal(n)` gives fixed-order examples for all even $n\ge40$ and some smaller orders. Use `bridgeless_ring(t)` for the ring on $t\ge2$ pieces and `bridgeless_example(n)` for any even $n\ge36$.

## Reproduction

```sh
python3 -B -W error verify.py
```

The program checks the local fort moves, seed replacements and the eleven single-seed closures in Table 1. It tests all matchings to the five-cycle in the thirteen-vertex piece. A second test enumerates forts to certify that every single seed misses a fort neighborhood in each leaf design, even when the attachment and exterior are observed.

Both implementations are checked by starting their seeds simultaneously. The small-graph search uses breadth-first numbering and permits isomorphic repetitions. It computes the exact minimum through order 16 and on selected extremal examples. The higher-girth openings are tested on bipartite graphs with six-cycles and on generalized Petersen graphs of girth at least seven. The ring tests check the indicated forces and the fort certificate together with its reflections. A separate bit-mask procedure checks connected colored residual graphs through order 10. The proofs do not depend on any census or program output.

## Formalization

The companion proves the four numbered statements and both unnumbered corollaries. The main interfaces are `PD.theorem_one`, `PD.proposition_two`, `PD.lemma_three`, `PD.lemma_four`, `PD.corollary_six` and `PD.corollary_eight`. The statement map and replay instructions are in `SCOPE.md` and `README.md` inside the bundle.

`PD.Tables.polynomial` proves that `PD.Tables.compute` returns a set within the bound using at most $4096(n+1)^9$ indexed finite-table operations. For a supplied binary decomposition over seven tiles, `PD.Rings.linear_ring` proves optimality and a work bound of $3n-14$ ticks. Its girth conclusion assumes nonadjacent terminals in the right subtree. `PD.Rings.linear_all_orders` meets this condition at every even order from 36 onward. The general adjacency-list time and space bounds in Section 7 and the finite checks in `verify.py` remain outside Lean.

## Typesetting

Run `tectonic main.tex` in this directory to produce `main.pdf`. The bibliography and diagram are part of the source. The file list in `SHA256SUMS.txt` identifies the files covered by the distribution manifest.

## Author contributions and use of AI

Peiwei Wu and Qian Peng conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

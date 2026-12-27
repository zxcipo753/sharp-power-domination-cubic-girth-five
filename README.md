# A sharp bound for power domination in cubic graphs of girth at least five

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)  
December 28, 2026 · 1.0.0

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Construction and checks](verify.py) · [Citation](CITATION.cff)

## Result

For every connected simple cubic graph $G$ of girth at least five,

$$6\gamma_P(G) \le |V(G)|+2.$$

For each integer $\ell\ge 2$, replacing the leaves of a tree by copies of the eleven-vertex piece in Figure 1 gives $|V(G)|=12\ell-2$ and $\gamma_P(G)=2\ell$. This proves sharpness of both constants. The examples use bridges. The proof does not establish sharpness within the planar or bridgeless subclasses.

The proof gives a polynomial-time construction. Its accounting uses four-vertex forts. The edges incident to the four labels form a subdivision of $K_4$ in which the unsubdivided edges form a matching; additional port-to-port edges may occur. The program includes a Petersen graph test with three such edges.

## Using the construction

Run the following from the directory containing `verify.py` in a Python session.

```python
from verify import close, power_set, tree_of_pieces

g = tree_of_pieces(2)
seeds = power_set(g, audit=False)
assert len(g) == 22 and len(seeds) == 4
assert close(g, seeds=seeds) == set(g)
```

Supply a graph as a dictionary mapping integer vertex labels to sets of neighbors. The caller supplies a connected simple cubic graph of girth at least five. For the relative bound in Proposition 2, pass an initial observed set as `old`. It must be closed under forcing, and each member must have a neighbor in the set. The return value consists of additional seeds only.

The construction uses an explicit stack of residual components. It verifies each component's seed count after completing all its children. The optional `audit=True` computes the packing weight by exhaustive search on small instances. Seed selection never uses that value.

## Reproduction

Use Python 3 with the standard library and assertions enabled. No solver or graph files are required.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

The analytic proof is self-contained. The program checks the following finite instances.

- It tests 98 labeled choices of missing ports with the direct matching fixed in canonical position. Of 208 labeled configurations with four new ports, 200 allow a ten-vertex replacement and eight realize the exception. These tests include the fully subdivided case handled earlier in the proof.
- It verifies all eleven entries in Table 1 and both two-seed choices. A branching example attains the single-exit inequality with three exterior gains and two remaining components.
- It tests the equality construction with 2 through 14 leaves and searches all smaller seed counts at order 22. The 360-leaf regression runs with `audit=False` and checks that 720 seeds observe all 4,318 vertices.
- It compares the construction to exact seed minimization on connected simple cubic graphs of girth at least five through order 16. The breadth-first numbering can give isomorphic repetitions. No outputs occur at orders 4, 6 or 8. All outputs in the table have power domination number two.

| Order | Breadth-first outputs |
| ---: | ---: |
| 10 | 4 |
| 12 | 76 |
| 14 | 1,828 |
| 16 | 43,348 |

The residual tests enumerate connected simple cubic graphs through order 10 up to uncolored isomorphism. On each fixed representative, the program considers every blue-edge assignment for which subdividing each blue edge once gives girth at least five. A separate bit-mask routine tests the minimum seed count. The columns count assignments without identifying symmetries of the colors.

| Order | Underlying graphs | One seed | Two seeds |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 10 | 0 |
| 6 | 2 | 456 | 0 |
| 8 | 5 | 9,209 | 0 |
| 10 | 19 | 257,988 | 144 |

Selected assignments are also expanded into graphs with observed boundary vertices for constructive tests. The program runs 70 further examples built from two cycles, each with two initial observed sets. Separate regression tests exercise clique blocks, trees with private leaves, and a general-graph construction on connected labeled graphs through order six. Those tests are independent of the girth-five theorem.

## Building and checking the files

Run `tectonic main.tex` to typeset the paper. The diagram and bibliography are included in the source. Run the integrity check on the distributed files before rebuilding, since a new PDF can have different build metadata.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The manifest covers the manuscript, PDF, verifier, citation file and this README. It excludes the deposit metadata and the manifest itself.

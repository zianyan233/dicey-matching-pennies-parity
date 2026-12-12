# Pairwise Shared Randomness in Matching Pennies: The Even Optimum and an Odd Counterexample

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25133650.svg)](https://doi.org/10.5281/zenodo.25133650)

[Read the preprint](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](lean) · [Exact checks](verification)

**Conjecture 36 is false.** In [Brice, Henzinger and Thejaswini, LICS 2026, §6](https://doi.org/10.4230/LIPIcs.LICS.2026.23), a team sees one independent uniform die per pair of players. Each teammate sees only its incident dice. The opponent sees the strategy and chooses which of the two unanimous outcomes pays. This is Conjecture 32 in [arXiv v2](https://arxiv.org/abs/2601.18303v2).

The proposed strategy is optimal for every even team size and for three players. It is **not** optimal for any odd team size of at least five. The exact odd optima from five onwards are not determined here.

## The five-player witness

* Players 1, 2 and 3 play Heads exactly when both of their triangle dice exceed $7/20$.
* Players 4 and 5 both play Heads exactly when their common die is at most $2254/4451$.
* All other dice are ignored. No private randomization is needed.

The triangle alone has probabilities $2197/8000$ and $2254/8000$ for unanimous Heads and unanimous Tails. The pair cancels that asymmetry. Either choice by the opponent gives the same probability $2476019/17804000$, strictly more than the proposed $\beta/2$. Here $\beta=(1-\alpha)^3=3\alpha^2-2\alpha^3$ for the unique $\alpha\in[0,1]$ with $\alpha^3-3\alpha+1=0$. The strict comparison is rationally certified, not a comparison of decimals. Each added independent fair pair multiplies both values by $1/2$.

## Formal scope

| Argument | Files and declarations in namespace `Dicey` |
| --- | --- |
| Product law, local strategies, canonical complete graph | [Dice](lean/Dice.lean), [Final](lean/Final.lean): `Legal`, `one_die`, `wire_count`, `refutation` |
| Exact comparison and all odd sizes ≥5 | [Threshold](lean/Threshold.lean), [OddSupport](lean/OddSupport.lean), [OddProb](lean/OddProb.lean), [Odd](lean/Odd.lean): `gap`, `outcomes`, `original`, `odd`, `five` |
| Read-two Finner inequality and even optimality | [ReadTwo](lean/ReadTwo.lean), [Finner](lean/Finner.lean), [Even](lean/Even.lean): `read_twice`, `upper`, `even` |
| Solver-free proof of the known three-player optimum | [Compress](lean/Compress.lean), [Slice](lean/Slice.lean), [Corners](lean/Corners.lean), [TriangleBound](lean/TriangleBound.lean), [Mass](lean/Mass.lean), [Stripes](lean/Stripes.lean), [Triangle](lean/Triangle.lean), [Final](lean/Final.lean): `two_points`, `cube_bound`, `reduce_three`, `triangle_exact` |

Lean works with local Borel events on independent real coordinates, each uniform on $(0,1]$. The local rules are invariant under changes outside the observed coordinates. The compact-projection extension to general deterministic maps with measurable winning events, and the derivative motivating the witness, are arguments in the paper. The proof at three players gives an alternative verification of the source paper’s Theorem 6, not a claim to that value as a new result.

## Reproduce

Bash, Git, Python 3.9+, elan, Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are used. From the repository root:

```sh
sha256sum -c SHA256SUMS
bash verification/python.sh
cd lean
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' *.lean | sort -u)
lake build
cd ..
bash verification/lean.sh
```

The [Lean replay](verification/lean.sh) checks 16 fresh modules, treats warnings as errors and verifies that all [50 axiom reports](verification/lean-output.txt) are standard-only. The [first Python evaluation](verification/five.py) computes the witness from 16 active cells; the [second](verification/all_pairs.py) independently enumerates all 1,024 binary cells including ignored dice. The [cube check](verification/cube.py) enumerates all 65,536 ordered pairs of cube families, including 743 at cross-distance at least two. Testing those families on 125 rational product laws is a regression check, not a substitute for the all-real Lean theorem. See the [Python transcript](verification/python-output.txt).

**Disclosure.** Substantial AI assistance was used in the mathematical arguments, formalization, code and writing. This preprint has not been peer reviewed. Reproduction does not establish priority.

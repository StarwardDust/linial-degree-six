# Disproving Linial’s Spanning Tree Conjecture at Minimum Degree Six

[YuWen LI](https://orcid.org/0009-0001-6507-5965) · v1.0.0 · [CC BY 4.0](LICENSE.md)

[Paper (PDF)](paper/Linial-6.pdf) · [LaTeX](paper/main.tex) · [中文证明](paper/zh-CN.md) · [Lean theorems](lean/Linial6.lean)

For each integer $m \ge 3$, a connected simple six-regular graph $G_m$ has $37m$ vertices, connected domination number $16m-2$ and maximum spanning-tree leaf count $21m+2$. The shortfall from $4n/7$ grows without bound. Thus no fixed additive constant works at minimum degree six.

To the best of our knowledge, this is the first counterexample to Linial’s conjecture at minimum degree six. [Kleitman and West](https://doi.org/10.1137/0404010) proved the bound for minimum degrees three and four, and [Griggs and Wu](https://doi.org/10.1016/0012-365X%2892%2990331-9) proved it for five. Hence **six is the first degree at which the conjecture fails**.

The construction gives an upper bound of $21/37$ on the best asymptotic coefficient. Together with [Simarova’s lower bound](https://doi.org/10.1007/s10958-018-4132-2), this places the optimal coefficient in $[11/21,21/37]$. The exact value remains open.

| Blocks | Vertices | Edges | Minimum connected dominating set | Maximum leaves | $4n-7L$ |
|---:|---:|---:|---:|---:|---:|
| 14 | 518 | 1,554 | 222 | 296 | 0 |
| [15](examples/m15) | 555 | 1,665 | 238 | 317 | 1 |
| [21](examples/m21) | 777 | 2,331 | 334 | 443 | 7 |

The first strict violation **in this family** occurs at 555 vertices. Each block forces fourteen internal choices away from the two ports. Connecting the blocks costs another $2(m-1)$ distinct port vertices. The paper constructs an attaining set and gives an elementary proof.

## Reproduction

Run from the repository root with Python 3.10+ and Lean 4.19.0 on PATH. No Mathlib or external Python packages are required. The release PDF was built from `paper/main.tex` using Tectonic 0.17.0 and TikZ.

```sh
python3 verify.py
python3 verify.py 15 21 --export regenerated
python3 lean/check.py
```

The finite script checks the tip by enumeration, optimises the rooted 31-vertex subgraph by dynamic programming, and tests six explicit graphs and spanning trees. See [sample output](verification/examples.txt). Each edge file contains one unordered pair of zero-based vertex IDs per line. The TSV gives block, vertex role and membership in the attaining set. Line endings can differ across platforms.

## Formal result

The Lean checker builds in a temporary directory, checks target statements, replays 296 logical declarations and compares exported graphs with the archived edge lists. The [original build log](verification/lean-check.txt) records the successful run on Windows with Lean 4.19.0. The reported axiom union is `propext`, `Classical.choice` and `Quot.sound`.

- [Specification.lean](lean/Specification.lean) compares the adjacency table with a direct definition of the construction. Vertices have a complete duplicate-free enumeration, and adjacency is symmetric and loopless. Connectivity is defined by cuts.
- [FamilySix.lean](lean/FamilySix.lean) provides the finite neighbourhood certificates. The [tree results](lean/Trees.lean) use inclusion-minimal connected spanning subgraphs and degree-one leaves.
- [Linial6.lean](lean/Linial6.lean) contains `Linial.family_six`, `Linial.exact_cds_six`, `Linial.threshold_six`, `Linial.unbounded_deficit` and `Linial.not_linial_six`. Both exact values include attaining witnesses. For arbitrary naturals D and N the family supplies a graph of order at least N on which every spanning tree with l leaves satisfies $7l+D<4n$.

For a proposed real constant $c$, choose an integer $D \ge \max(0,-7c)$. A lower bound $L \ge 4n/7+c$ would imply $7L+D \ge 4n$. This last translation to real constants is given in prose.

## Provenance

The conjecture is recorded by [Kleitman and West, p. 99](https://doi.org/10.1137/0404010). The construction draws on [Luong’s rooted attachments](https://hexagonmath.org/2612.07341v2) and the cyclic assembly of [the degree-eight preprint](https://hexagonmath.org/2612.08427v1). Eleven general Lean modules are reused from [the degree-eight release](https://github.com/StarwardDust/linial-degree-eight/tree/v1.0.0).

YuWen LI selected the problem and directed the research and verification. OpenAI’s ChatGPT and Codex assisted by generating the construction, mathematical arguments, manuscript, Lean proofs and verification scripts. Independent peer review is pending.

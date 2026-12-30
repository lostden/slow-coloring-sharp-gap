# The sharp gap and maximizing splits in bipartite slow coloring

[Paper](paper/Crest.pdf) · [TeX source](paper/Crest.tex) · [Lean proofs](Crest/) · [Numerical checks](verify.py)

Let $S(x,y)$ denote the score under optimal play on the complete bipartite graph with parts of sizes $x,y$. Lister earns one point per uncolored vertex marked each round. Painter colors a nonempty independent subset of the mark. Lister maximizes the total and Painter minimizes it.

We prove the following limit with the natural logarithm.

$$\lim_{n\to\infty}\frac{(4n-S(n,n))^3}{n(\log n)^2}=\frac13.$$

The [earlier order estimate](https://github.com/lostden/slow-coloring-gap/releases/tag/v1.0.0) left the limit question open in Section 7. The proof here uses a new pair of comparison functions. The two strategies account explicitly for the smallest positive difference between integer mark sizes.

At any fixed order the balanced complete bipartite graph maximizes the score among all bipartite graphs. There is also an exact count. The number of integers $0\le m<n$ for which $m+m$ is the unique maximizing split of $2m$ equals $4n-S(n,n)$. This counts splits of the vertices into two part sizes. It includes the empty graph. For example, all eleven splits from $100+100$ to $110+90$ attain the maximum of 386 at order 200.

## Verification

~~~sh
lake exe cache get
lake build
lake env leanchecker Crest
python verify.py
~~~

The [root module](Crest.lean) imports the proof library and prints the axioms of 21 public results. The project uses Lean 4.35.0 and Mathlib. The only logical axioms in the audit are propositional extensionality, classical choice and quotient soundness. All proofs are in [Crest](Crest/). A separate [file of comparison statements](Challenge.lean) contains intentional placeholders. No proof imports it. The default build includes both libraries. See the [comparison settings](comparator.json) and the [statement map](formalization.yaml).

The predicate Win describes guaranteed excess after removing the unavoidable charge of one per vertex. Exact gives total score. The definition of score selects the unique total on two canonical intervals. Its correctness for arbitrary complete bipartite graphs follows by transport. The proof of the limit uses elementary scale changes, with the two main inductions in [Lower](Crest/Lower.lean) and [Upper](Crest/Upper.lean). The [clock estimates](Crest/Clock.lean) and the [logarithmic conversion](Crest/Asymptotic.lean) turn the bounds into the limit.

| Result | Module | Declaration |
| --- | --- | --- |
| Existence and uniqueness of the game value | [Value](Crest/Value.lean) | Crest.exists_score |
| Max-min recursion for total score | [Value](Crest/Value.lean) | Crest.recurrence |
| The two-size function is the score on the corresponding vertex set | [Model](Crest/Model.lean) | Crest.model_value |
| Invariance under the choice of complete bipartite graph | [Score](Crest/Score.lean) | Crest.Bip.exact |
| Both replies to an optimal opening | [Score](Crest/Score.lean) | Crest.opening |
| Sufficiency of the two inequalities for a mark | [Score](Crest/Score.lean) | Crest.bid |
| An upper bound on the marginal gain on the larger side | [Balance](Crest/Balance.lean) | Crest.big_gain |
| A lower bound on the marginal gain on the smaller side | [Balance](Crest/Balance.lean) | Crest.small_gain |
| Moving a vertex toward the balanced split | [Balance](Crest/Balance.lean) | Crest.balance |
| A maximizing complete bipartite split | [Extremal](Crest/Extremal.lean) | Crest.peak |
| Maximum over all bipartite graphs of a given order | [Extremal](Crest/Extremal.lean) | Crest.bipartite_max |
| The two-point increment at an even order | [Extremal](Crest/Extremal.lean) | Crest.peak_even |
| Propagation to the edge of a plateau | [Terraces](Crest/Terraces.lean) | Crest.terrace |
| Lower estimate from the imbalance | [Terraces](Crest/Terraces.lean) | Crest.square |
| The exact asymptotic constant in cubed form | [Constant](Crest/Constant.lean) | Crest.sharp_limit |
| Uniqueness of the even split if and only if the deficit jumps | [Jumps](Crest/Jumps.lean) | Crest.isolated_iff |
| Exact number of unique maximizing splits | [Unique](Crest/Unique.lean) | Crest.count_identity |
| Asymptotic frequency of unique maximizing splits | [Unique](Crest/Unique.lean) | Crest.unique_limit |
| Intermediate splits also attain the maximum | [Ties](Crest/Ties.lean) | Crest.all_tied |
| Finite bound on the number of exceptions | [Ties](Crest/Ties.lean) | Crest.exception_bound |
| Simultaneous ties at any fixed distance have density one | [Density](Crest/Density.lean) | Crest.tie_density |

The independent Python program requires Python 3.10 or later and only the standard library. It computes every complete bipartite score through total order 800 by merging the two lists of residual scores. It compares these with all two-sided marks through order 60 and with all nonempty marks and independent replies on labelled vertices through order 10. It checks the count of isolated splits, the finite tie bounds and the data for the figure. No output from the program is used to justify a Lean statement.

## Background and credit

* [Mahoney, Puleo and West](https://doi.org/10.1016/j.disc.2018.01.001) introduced the game and described the bipartite bounds. Their [earlier arXiv version](https://arxiv.org/abs/1507.06513v2) includes a numerical observation about the balanced case.
* [The order of the gap in balanced bipartite slow coloring](https://github.com/lostden/slow-coloring-gap/tree/v1.0.0) studied the order of growth and other ratios. The first four modules of the new library adapt its game definitions and proofs under Apache 2.0.

Manas Agarwal directed this project. OpenAI Codex (GPT-6) selected the questions, searched the literature, developed the proofs, wrote the code and the Lean formalization, and drafted the manuscript. This is a research preprint. No independent human review or journal acceptance is claimed.

The code is available under [Apache 2.0](LICENSE). The paper and its TeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

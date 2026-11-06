# An exponential upper bound for induced Ramsey numbers

Lean 4 formalization of the main results of
[*An exponential upper bound for induced Ramsey numbers*](https://arxiv.org/abs/2509.22629)
by Lucas Aragão, Marcelo Campos, Gabriel Dahia, Rafael Filipe and João Pedro Marciano, and of
the note [*Induced Ramsey graphs that are universal in one colour*](induced_universal.tex). The
proof follows the paper, with the proof of the extension lemma (Lemma 5.1) suggested by Rajko
Nenadov. The cover container lemma of Campos and Samotij (Theorem A of *Towards an optimal
hypergraph container lemma*), which the paper cites, is `Hypergraph.exists_containers_cover_two_le`
from the formalization of their container lemmas,
[HypergraphContainers](https://github.com/gdahia/HypergraphContainers), where it is derived from
their Theorem E.

Edge colorings are Mathlib's `SimpleGraph.EdgeLabeling`, induced copies are Mathlib's embeddings
`H ↪g G`, and hypergraphs are Mathlib's `Hypergraph`.

## Results

**Theorem 1** (`SimpleGraph.exists_inducedArrows`). Let $r \ge 2$ and let $H$ be a graph on $k$
vertices. Then some graph $G$ on $r^{1500 r k}$ vertices satisfies

$$G \xrightarrow{\mathrm{ind}}\_r H$$

where $G \xrightarrow{\mathrm{ind}}\_r H$ (`G →ind[Fin r] H`, `SimpleGraph.InducedArrows`) means
that every coloring of the edges of $G$ with $r$ colors has a monochromatic induced copy of $H$.

This is Theorem 1.2 of the paper, with the constant $5C = 1500$ of its proof.

**Theorem 2** (`SimpleGraph.exists_inducedArrows_two`). Let $H$ be a graph on $k$ vertices. Then
some graph $G$ on $2^{3000 k}$ vertices satisfies

$$G \xrightarrow{\mathrm{ind}}\_2 H.$$

This is Theorem 1.1 of the paper, the exponential bound conjectured by Erdős. It is the case
$r = 2$ of Theorem 1.

**Theorem 3** (`SimpleGraph.card_exists_not_inducedArrows_mul_le`). Let $r \ge 2$, let $k \ge 0$
and let $N = r^{1500 r k}$. Then

$$\left\lvert \lbrace G : G \not\xrightarrow{\mathrm{ind}}\_r H
\text{ for some graph } H \text{ on } k \text{ vertices}\rbrace\right\rvert \cdot 2^N \le
2^{\binom N2}$$

where $G$ ranges over the graphs on the vertex set $\lbrace0, \dots, N - 1\rbrace$.

**Theorem 4** (`SimpleGraph.exists_forall_inducedArrows`). Under the hypotheses of Theorem 3, some
graph $G$ on $N$ vertices satisfies

$$G \xrightarrow{\mathrm{ind}}\_r H \quad
\text{for every graph } H \text{ on } k \text{ vertices.}$$

Theorems 3 and 4 are Remark 2.10 of the paper.

**Theorem 5** (`SimpleGraph.card_not_inducedArrowsUniversal_mul_le`). Let $r \ge 2$, let $k \ge 0$
and let $n \ge r^{1500 r k}$. Then

$$\left\lvert \lbrace G : G \notin \mathcal{U}\_{k, r}\rbrace\right\rvert \cdot 2^n \le
2^{\binom n2}$$

where $G$ ranges over the graphs on the vertex set $\lbrace0, \dots, n - 1\rbrace$, and
$\mathcal{U}\_{k, r}$ is the set of graphs $G$ (`G.InducedArrowsUniversal k (Fin r)`) such that
every coloring of the edges of $G$ with $r$ colors has a color $i$ for which every graph on at most
$k$ vertices has an induced copy in $G$ that is monochromatic in color $i$.

This is Theorem 1.2 of the note: the color of the copy can be chosen independently of the graph.

**Theorem 6** (`SimpleGraph.exists_inducedArrowsUniversal`). Let $r \ge 2$ and $k \ge 0$. Then
some graph on $r^{1500 r k}$ vertices lies in $\mathcal{U}\_{k, r}$.

[Solution.lean](InducedRamseyPalomar/Solution.lean) proves each statement of
[Challenge.lean](InducedRamseyPalomar/Challenge.lean), which uses the library names with a prime,
by the corresponding library theorem.

| Declaration | Statement |
| --- | --- |
| `Hypergraph.IsJanson` | Definition 2.2: `H` is `(p, R)`-Janson if `R ≤ 0` or some measure `ν` satisfies `R * Λ_p(ν) < e(ν) ^ 2`. |
| `InducedRamsey.card_isBad_isInductive_le` | Lemma 2.6, the key lemma: at most a `2 ^ (-δ² \|W\|²)` fraction of the graphs `G` satisfy `G[W] ∈ 𝓑(H) ∩ 𝓔(s)`. |
| `Hypergraph.IsJanson.of_image_fst` | Lemma 3.5: a hypergraph whose projection is `(p, R)`-Janson is `(p, R)`-Janson. |
| `Hypergraph.exists_containers_not_isJanson` | Theorem 3.7: containers that are not `(p, ζ p \|f S\|)`-Janson, with fingerprints of at most `8 s² p \|V(H)\| / ζ` elements. |
| `Hypergraph.exists_containers_not_isJanson_of_le` | Theorem 4.1: at most `(2 / q) ^ (8 q n)` containers that are not `(p, R)`-Janson. |
| `Hypergraph.exists_fingerprints_covers` | Theorem 4.2: fingerprints and covers for the independent sets of a hypergraph. |
| `Hypergraph.exists_containers_fingerprints_not_isJanson` | Theorem 4.4: the container lemma for the hypergraph of `(p, R)`-Janson sets. |
| `InducedRamsey.card_not_isJanson_extension_le` | Lemma 5.1, the extension lemma. |
| `Hypergraph.exists_isJanson_witness_sum_sq_weightedDegree_le` | Lemma 5.3: a Janson witness `μ` with `∑_v d_μ(v) ^ 2 ≤ 3 s² e(μ) ^ 2 / (β \|V(H)\|)`. |
| `InducedRamsey.card_exists_isBad_mul_le` | Theorem 3.2 of the note: Claim 2.9 of the paper for tuples of different graphs, with a union bound over all tuples of graphs on at most `k` vertices. |

## Files

| Files in `InducedRamsey/` | Contents |
| --- | --- |
| `Hypergraph/Basic.lean` | The non-strict link of a hypergraph |
| `Hypergraph/Measure.lean` | Measures on hypergraphs: `e(ν)`, `d_ν(L)` and `Λ_p(ν)` |
| `Hypergraph/Janson.lean` | Janson hypergraphs (Definition 2.2, Observations 2.3 to 2.5) |
| `Hypergraph/Projection.lean` | Lemma 3.5 |
| `Hypergraph/DegreeControl.lean` | Lemma 5.3 |
| `Containers/Cover.lean` | Theorem 3.7 |
| `Containers/Hardcover.lean` | Theorem 4.2 |
| `Containers/NonJanson.lean` | Theorems 4.1 and 4.4 |
| `InducedArrows.lean` | The relations `InducedArrows` and `InducedArrowsUniversal` |
| `InducedCopies.lean` | The hypergraph of induced copies and color classes |
| `Parameters.lean` | The parameters `δ` and `p` of (2.1) |
| `Extension/`, `Extension.lean` | Lemma 5.1 |
| `KeyLemma/`, `KeyLemma.lean` | Lemmas 2.6, 6.2, 6.4 and 6.5 |
| `UpperBound.lean` | Theorems 1 and 2 |
| `UpperBound/Universal.lean` | Theorems 3 and 4 |
| `UpperBound/OneColour.lean` | Theorems 5 and 6, and Theorem 3.2 of the note |

Independent sets, induced subhypergraphs, covers, weights and the probabilities of the random
subsets in Section 4, including Harris' inequality, come from HypergraphContainers.

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the
scope, and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib module
`Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling`. It repeats the library definitions of
`SimpleGraph.InducedArrows` and `SimpleGraph.InducedArrowsUniversal` and states Theorems 1 to 6
as `exists_inducedArrows'`, `exists_inducedArrows_two'`,
`card_exists_not_inducedArrows_mul_le'`, `exists_forall_inducedArrows'`,
`card_not_inducedArrowsUniversal_mul_le'` and `exists_inducedArrowsUniversal'` with `sorry`.
`comparator.json` names these six theorems,
`InducedRamseyPalomar.Challenge` and `InducedRamseyPalomar.Solution` as the modules to compare,
and `propext`, `Classical.choice` and `Quot.sound` as the permitted axioms. The two modules sit
in `InducedRamseyPalomar/` rather than at the root, so that they do not clash with the
`Challenge` and `Solution` modules of other Palomar submissions.

## Build

The Lean, Mathlib and HypergraphContainers versions are pinned in `lean-toolchain`,
`lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.

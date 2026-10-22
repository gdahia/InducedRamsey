# An exponential upper bound for induced Ramsey numbers

Lean 4 formalization of the main results of
[*An exponential upper bound for induced Ramsey numbers*](https://arxiv.org/abs/2509.22629)
by Lucas Aragão, Marcelo Campos, Gabriel Dahia, Rafael Filipe and João Pedro Marciano.

## Results

For every $r \ge 2$ and every graph $H$ on $k$ vertices, some graph on $r^{1500 r k}$ vertices
has a monochromatic induced copy of $H$ in every colouring of its edges with $r$ colours. This is
Theorem 1.2 of the paper, `SimpleGraph.exists_inducedArrows`, with the constant $5C = 1500$ of
its proof. For $r = 2$ it gives the bound $2^{3000 k}$ conjectured by Erdős, Theorem 1.1,
`SimpleGraph.exists_inducedArrows_two`.

As remarked in the paper, one graph works for all $H$ on $k$ vertices at once: all but a
$2^{-N}$ fraction of the graphs on $N = r^{1500 r k}$ vertices have this property for every such
$H$ (`SimpleGraph.card_exists_not_inducedArrows_mul_le`), so some graph does
(`SimpleGraph.exists_forall_inducedArrows`).

In such a graph the colour of the copy of $H$ may depend on $H$. The note *Induced Ramsey graphs
that are universal in one colour* shows that it can be chosen independently of $H$ (its Theorem
1.2). For $r \ge 2$ and $n \ge r^{1500 r k}$, all but a $2^{-n}$ fraction of the graphs on $n$
vertices have the following property: in every colouring of their edges with $r$ colours, a single
colour contains a monochromatic induced copy of every graph on at most $k$ vertices
(`SimpleGraph.card_not_inducedArrowsUniversal_mul_le`). In particular some graph on
$r^{1500 r k}$ vertices has this property (`SimpleGraph.exists_inducedArrowsUniversal`). The proof
applies Claim 2.9 of the paper to tuples of different graphs and takes a union bound over all
tuples of graphs on at most $k$ vertices (Theorem 3.2 of the note,
`InducedRamsey.card_exists_isBad_mul_le`).

`SimpleGraph.InducedArrows G H κ`, written `G →ind[κ] H`, says that every colouring of the edges
of $G$ with colours in $\kappa$ has a monochromatic induced copy of $H$.
`SimpleGraph.InducedArrowsUniversal G k κ` is the property of Theorem 1.2 of the note. Colourings
are Mathlib's `SimpleGraph.EdgeLabeling` and induced copies are Mathlib's embeddings `H ↪g G`.
Hypergraphs are Mathlib's `Hypergraph`.

The proof follows the paper, with the proof of the extension lemma (Lemma 5.1) suggested by
Rajko Nenadov. The cover container lemma of Campos and Samotij (Theorem A of *Towards an optimal
hypergraph container lemma*), which the paper cites, is `Hypergraph.exists_containers_cover_two_le`
from the formalization of their container lemmas,
<https://github.com/gdahia/HypergraphContainers>, where it is derived from their Theorem E.

## Files

| Files in `InducedRamsey/` | Contents |
| --- | --- |
| `Hypergraph/Basic.lean` | The non-strict link of a hypergraph |
| `Hypergraph/Measure.lean` | Measures on hypergraphs: `e(ν)`, `d_ν(L)` and `Λ_p(ν)` |
| `Hypergraph/Janson.lean` | Janson hypergraphs (Definition 2.2, Observations 2.3–2.5) |
| `Hypergraph/Projection.lean` | Lemma 3.5 |
| `Hypergraph/DegreeControl.lean` | Lemma 5.3 |
| `Containers/Cover.lean` | Theorem 3.7 |
| `Containers/Hardcover.lean` | Theorem 4.2 |
| `Containers/NonJanson.lean` | Theorems 4.1 and 4.4 |
| `InducedCopies.lean` | The hypergraph of induced copies and colour classes |
| `Extension/`, `Extension.lean` | Lemma 5.1 |
| `KeyLemma/`, `KeyLemma.lean` | Lemmas 2.6, 6.2, 6.4 and 6.5 |
| `UpperBound.lean` | Theorems 1.1 and 1.2 |
| `UpperBound/Universal.lean` | One graph for all $H$ on $k$ vertices (Remark 2.10) |
| `UpperBound/OneColour.lean` | One colour for all $H$ on at most $k$ vertices (Theorems 1.2 and 3.2 of the note) |

Independent sets, induced subhypergraphs, covers, weights and the probabilities of the random
subsets in Section 4, including Harris' inequality, also come from HypergraphContainers.

## Verification

`Challenge.lean` states Theorems 1.1 and 1.2 as `SimpleGraph.exists_inducedArrows'` and
`SimpleGraph.exists_inducedArrows_two'`, and Theorem 1.2 of the note as
`SimpleGraph.card_not_inducedArrowsUniversal_mul_le'`, with `sorry` placeholders. It imports
Mathlib alone and repeats the definitions of `SimpleGraph.InducedArrows` and
`SimpleGraph.InducedArrowsUniversal`. `Solution.lean` states the same three theorems and proves
them from `SimpleGraph.exists_inducedArrows`, `SimpleGraph.exists_inducedArrows_two` and
`SimpleGraph.card_not_inducedArrowsUniversal_mul_le` of the library.

`comparator.json` sets up the comparison of the two modules: it names the three theorems and
permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. A comparator checks that
each declaration in `Solution` has the same statement as in `Challenge` and that its proof uses
no other axioms.

## Build

The Lean, Mathlib and HypergraphContainers versions are pinned in `lean-toolchain`,
`lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library, challenge, and solution. The `sorry` warnings from
`Challenge.lean` are expected.

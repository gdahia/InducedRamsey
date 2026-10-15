# An exponential upper bound for induced Ramsey numbers

Lean 4 formalization of the main results of
[*An exponential upper bound for induced Ramsey numbers*](https://arxiv.org/abs/2509.22629)
by Lucas Aragão, Marcelo Campos, Gabriel Dahia, Rafael Filipe and João Pedro Marciano.

## Results

There is a constant $C > 0$ such that, for every $r \ge 2$ and every graph $H$ on $k$ vertices,
some graph on at most $r^{C r k}$ vertices has a monochromatic induced copy of $H$ in every
colouring of its edges with $r$ colours. This is Theorem 1.2 of the paper,
`SimpleGraph.exists_inducedArrows_card_le_rpow`. For $r = 2$ it gives the bound $2^{C k}$
conjectured by Erdős, Theorem 1.1, `SimpleGraph.exists_inducedArrows_two_card_le_rpow`.

`SimpleGraph.InducedArrows G H κ` says that every colouring of the edges of $G$ with colours in
$\kappa$ has a monochromatic induced copy of $H$. Colourings are Mathlib's
`SimpleGraph.EdgeLabeling` and induced copies are Mathlib's embeddings `H ↪g G`.

The proof of Theorem 1.2 is not formalized yet. Theorem 1.1 is derived from it.

## Files

| Files in `InducedRamsey/` | Contents |
| --- | --- |
| `InducedArrows.lean` | The relation `InducedArrows` |
| `UpperBound.lean` | Theorems 1.1 and 1.2 |

## Verification

`Challenge.lean` states Theorems 1.1 and 1.2 with `sorry` placeholders. It imports Mathlib alone
and repeats the definition of `SimpleGraph.InducedArrows`. `Solution.lean` imports the library,
which proves the same declarations.

`comparator.json` sets up the comparison of the two modules: it names the two theorems and
permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. A comparator checks that
each declaration in `Solution` has the same statement as in `Challenge` and that its proof uses
no other axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library, challenge, and solution. The `sorry` warnings from
`Challenge.lean` are expected.

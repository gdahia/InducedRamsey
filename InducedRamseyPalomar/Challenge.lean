/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# An exponential upper bound for induced Ramsey numbers

Theorems 1.1 and 1.2 and Remark 2.10 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*,
[arXiv:2509.22629](https://arxiv.org/abs/2509.22629), with the constant `1500` of their proof: for
`r ≥ 2`, all but a `2 ^ (-N)` fraction of the graphs on `N = r ^ (1500 r k)` vertices have a
monochromatic induced copy of every graph on `k` vertices in every coloring of their edges with `r`
colors. Also Theorem 1.2 of *Induced Ramsey graphs that are universal in one colour*: for
`n ≥ r ^ (1500 r k)`, all but a `2 ^ (-n)` fraction of the graphs on `n` vertices have, in every
coloring of their edges with `r` colors, a single color containing a monochromatic induced copy of
every graph on at most `k` vertices.

Edge colorings are Mathlib's `SimpleGraph.EdgeLabeling` and induced copies are Mathlib's graph
embeddings `H ↪g G`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-- Every coloring of the edges of `G` with colors in `κ` has a monochromatic induced copy
of `H`. -/
def InducedArrows (G : SimpleGraph W) (H : SimpleGraph V) (κ : Type*) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ (f : H ↪g G) (c : κ), ∀ ⦃x y⦄, H.Adj x y →
    (C.labelGraph c).Adj (f x) (f y)

@[inherit_doc] scoped notation:50 G " →ind[" κ "] " H => InducedArrows G H κ

/-- **Theorem 1.2.** For every `r ≥ 2` and every graph `H` on `k` vertices, some graph on
`r ^ (1500 r k)` vertices has a monochromatic induced copy of `H` in every coloring of its edges
with `r` colors. -/
theorem exists_inducedArrows' {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), G →ind[Fin r] H :=
  sorry

/-- **Theorem 1.1.** For every graph `H` on `k` vertices, some graph on `2 ^ (3000 k)` vertices
has a monochromatic induced copy of `H` in every coloring of its edges with two colors. -/
theorem exists_inducedArrows_two' {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (2 ^ (3000 * k))), G →ind[Fin 2] H :=
  sorry

open Finset in
open scoped Classical in
/-- **Remark 2.10.** For `r ≥ 2` and `N = r ^ (1500 r k)`, at most a `2 ^ (-N)` fraction of the
graphs on `Fin N` fail to have a monochromatic induced copy of some graph on `Fin k` in some
coloring of their edges with `r` colors. -/
theorem card_exists_not_inducedArrows_mul_le' {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    #{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
        ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} * 2 ^ r ^ (1500 * r * k) ≤
      Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) :=
  sorry

/-- **Remark 2.10.** For `r ≥ 2`, some graph on `r ^ (1500 r k)` vertices has, for every graph
`H` on `k` vertices, a monochromatic induced copy of `H` in every coloring of its edges with `r`
colors. -/
theorem exists_forall_inducedArrows' {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))),
      ∀ H : SimpleGraph (Fin k), G →ind[Fin r] H :=
  sorry

/-- Every coloring of the edges of `G` with colors in `κ` has a color `c` such that every graph
on at most `k` vertices has an induced copy in `G` whose edges all have color `c`. -/
def InducedArrowsUniversal (G : SimpleGraph W) (k : ℕ) (κ : Type*) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ c : κ, ∀ ⦃n⦄, n ≤ k → ∀ F : SimpleGraph (Fin n),
    ∃ f : F ↪g G, ∀ ⦃x y⦄, F.Adj x y → (C.labelGraph c).Adj (f x) (f y)

open Finset in
open scoped Classical in
/-- **Theorem 1.2** of *Induced Ramsey graphs that are universal in one colour*. For `r ≥ 2` and
`n ≥ r ^ (1500 r k)`, at most a `2 ^ (-n)` fraction of the graphs on `Fin n` have a coloring of
their edges with `r` colors in which no single color contains a monochromatic induced copy of
every graph on at most `k` vertices. -/
theorem card_not_inducedArrowsUniversal_mul_le' {r : ℕ} (hr : 2 ≤ r) {k n : ℕ}
    (hn : r ^ (1500 * r * k) ≤ n) :
    #{G : SimpleGraph (Fin n) | ¬ G.InducedArrowsUniversal k (Fin r)} * 2 ^ n ≤
      Fintype.card (SimpleGraph (Fin n)) :=
  sorry

/-- For `r ≥ 2`, some graph on `r ^ (1500 r k)` vertices has, in every coloring of its edges with
`r` colors, a single color that contains a monochromatic induced copy of every graph on at most
`k` vertices. -/
theorem exists_inducedArrowsUniversal' {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), G.InducedArrowsUniversal k (Fin r) :=
  sorry

end SimpleGraph

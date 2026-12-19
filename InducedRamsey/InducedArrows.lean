/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Tactic.TypeStar

/-!
# Induced Ramsey arrows

A monochromatic induced copy of a graph `H` in an edge-colored graph `G` is an induced embedding
of `H` in `G` whose edges all have the same color.

## Main definitions

* `SimpleGraph.InducedArrows`: every coloring of the edges of `G` with colors in `κ` has a
  monochromatic induced copy of `H`. This is the relation `G →ind H` of Aragão, Campos, Dahia,
  Filipe and Marciano, *An exponential upper bound for induced Ramsey numbers*,
  [arXiv:2509.22629](https://arxiv.org/abs/2509.22629), written `G →ind[κ] H` here (scoped in
  `SimpleGraph`).
* `SimpleGraph.InducedArrowsUniversal`: every coloring of the edges of `G` with colors in `κ` has a
  single color containing a monochromatic induced copy of every graph on at most `k` vertices.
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

/-- Every coloring of the edges of `G` with colors in `κ` has a color `c` such that every graph
on at most `k` vertices has an induced copy in `G` whose edges all have color `c`. -/
def InducedArrowsUniversal (G : SimpleGraph W) (k : ℕ) (κ : Type*) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ c : κ, ∀ ⦃n⦄, n ≤ k → ∀ F : SimpleGraph (Fin n),
    ∃ f : F ↪g G, ∀ ⦃x y⦄, F.Adj x y → (C.labelGraph c).Adj (f x) (f y)

end SimpleGraph

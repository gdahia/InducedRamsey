/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Induced Ramsey arrows

`G.InducedArrows H κ` says that every colouring of the edges of `G` with colours in `κ` has a
monochromatic induced copy of `H`: an induced embedding of `H` in `G` whose edges all have the
same colour. This is the relation `G →ind H` of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*,
[arXiv:2509.22629](https://arxiv.org/abs/2509.22629), written `G →ind[κ] H` here (scoped in
`SimpleGraph`).

`G.InducedArrowsUniversal k κ` says that every colouring of the edges of `G` with colours in `κ`
has a single colour containing a monochromatic induced copy of every graph on at most `k`
vertices. This is the property of Theorem 1.2 of *Induced Ramsey graphs that are universal in one
colour*.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-- Every colouring of the edges of `G` with colours in `κ` has a monochromatic induced copy
of `H`. -/
def InducedArrows (G : SimpleGraph W) (H : SimpleGraph V) (κ : Type*) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ (f : H ↪g G) (c : κ), ∀ ⦃x y⦄, H.Adj x y →
    (C.labelGraph c).Adj (f x) (f y)

@[inherit_doc] scoped notation:50 G " →ind[" κ "] " H => InducedArrows G H κ

/-- Every colouring of the edges of `G` with colours in `κ` has a colour `c` such that every graph
on at most `k` vertices has an induced copy in `G` whose edges all have colour `c`. -/
def InducedArrowsUniversal (G : SimpleGraph W) (k : ℕ) (κ : Type*) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ c : κ, ∀ ⦃n⦄, n ≤ k → ∀ F : SimpleGraph (Fin n),
    ∃ f : F ↪g G, ∀ ⦃x y⦄, F.Adj x y → (C.labelGraph c).Adj (f x) (f y)

end SimpleGraph

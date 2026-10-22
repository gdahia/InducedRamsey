/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Defs
public import Mathlib.Data.Set.Finite.Powerset

/-!
# The non-strict link of a hypergraph

The notions on Mathlib's `Hypergraph` used by the container theorems, `Hypergraph.IsIndep`,
`Hypergraph.IsUniform`, `Hypergraph.induce`, `Hypergraph.Covers`, `Hypergraph.weight` and
`Hypergraph.indepProb`, come from the formalization of Campos and Samotij,
*Towards an optimal hypergraph container lemma*, <https://github.com/gdahia/HypergraphContainers>.
This file adds `H.link T`, the non-strict link `∂_T H` of Section 4 of Aragão, Campos, Dahia,
Filipe and Marciano, *An exponential upper bound for induced Ramsey numbers*: it has the vertices
of `H` and the edges `e \ T`.
-/

@[expose] public section

open scoped Hypergraph

namespace Hypergraph

variable {α : Type*}

/-- The *non-strict link* `∂_T H` of `H` with respect to `T`: it has the vertices of `H` and
the edges `e \ T` for the edges `e` of `H`. -/
@[simps]
def link (H : Hypergraph α) (T : Set α) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := (· \ T) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro - ⟨e, he, rfl⟩
    exact Set.sdiff_subset.trans he.subset_vertexSet

/-- An independent set of the non-strict link `∂_T H` is independent in `H`. -/
lemma IsIndep.of_link {H : Hypergraph α} {T I : Set α} (hI : (H.link T).IsIndep I) :
    H.IsIndep I :=
  ⟨hI.1, fun e he hsub ↦ hI.2 (e \ T) ⟨e, he, rfl⟩ (Set.sdiff_subset.trans hsub)⟩

end Hypergraph

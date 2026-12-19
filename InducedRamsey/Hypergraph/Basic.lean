/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# The non-strict link of a hypergraph

The notions on Mathlib's `Hypergraph` used by the container theorems, `Hypergraph.IsIndep`,
`Hypergraph.IsUniform`, `Hypergraph.induce`, `Hypergraph.Covers` and `Hypergraph.weight`, come from
the hypergraph library of <https://github.com/gdahia/HypergraphContainers>. This file adds the
non-strict link `∂_T H` of Section 4 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*.

## Main definitions

* `Hypergraph.weakLink`: the hypergraph `∂_T H` with the vertices of `H` and the edges `e \ T`.
-/

public section

open scoped Hypergraph

namespace Hypergraph

variable {α : Type*}

/-- The *non-strict link* `∂_T H` of `H` with respect to `T`: it has the vertices of `H` and
the edges `e \ T` for the edges `e` of `H`. -/
@[expose, simps]
def weakLink (H : Hypergraph α) (T : Set α) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := (· \ T) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro - ⟨e, he, rfl⟩
    exact Set.sdiff_subset.trans he.subset_vertexSet

/-- An independent set of the non-strict link `∂_T H` is independent in `H`. -/
lemma IsIndep.of_weakLink {H : Hypergraph α} {T I : Set α} (hI : (H.weakLink T).IsIndep I) :
    H.IsIndep I := by
  obtain ⟨hIV, hI⟩ := hI
  refine ⟨hIV, ?_⟩
  intro e he hsub
  exact hI (e \ T) ⟨e, he, rfl⟩ (Set.sdiff_subset.trans hsub)

end Hypergraph

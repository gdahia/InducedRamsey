/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# The hypergraph of induced copies

The hypergraph of Definition 2.1 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, and the two operations on graphs that the
proof combines it with.

## Main definitions

* `SimpleGraph.inducedCopies`: for graphs `G' ≤ G`, the hypergraph `𝔍_{F, G', G}` on the vertices
  of `G` whose edges are the vertex sets of the copies of `F` in `G'` that are induced in `G`.
* `SimpleGraph.deleteLast`: the graph obtained from a graph `F` on `Fin n` by deleting its last
  vertex, written `F⁻` in the paper.
* `SimpleGraph.colorClass`: the graph of the edges of `G` that a coloring `c : Sym2 V → κ` gives
  one color.
-/

@[expose] public section

open scoped Hypergraph

namespace SimpleGraph

variable {V W κ : Type*}

/-- The graph `F⁻` on `Fin (n - 1)` obtained from `F` by deleting the last vertex. -/
def deleteLast {n : ℕ} (F : SimpleGraph (Fin n)) : SimpleGraph (Fin (n - 1)) :=
  F.comap (Fin.castLE (Nat.sub_le n 1))

/-- The subgraph of the edges of `G` that the coloring `c` gives color `i`. -/
def colorClass (G : SimpleGraph V) (c : Sym2 V → κ) (i : κ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c s(x, y) = i
  symm := ⟨fun x y ⟨h, hc⟩ ↦ ⟨h.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ ↦ G.loopless.irrefl x h⟩

lemma colorClass_le (G : SimpleGraph V) (c : Sym2 V → κ) (i : κ) : G.colorClass c i ≤ G :=
  fun _ _ ⟨h, _⟩ ↦ h

/-- The hypergraph `𝔍_{F, G', G}` on the vertices of `G` whose edges are the vertex sets of the
copies of `F` in `G'` that are induced in `G`. -/
def inducedCopies (F : SimpleGraph W) (G' G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {L | ∃ φ : F ↪g G, Set.range φ = L ∧ ∀ ⦃x y⦄, F.Adj x y → G'.Adj (φ x) (φ y)}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

end SimpleGraph

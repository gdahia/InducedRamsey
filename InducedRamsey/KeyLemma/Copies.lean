/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
public import InducedRamsey.InducedCopies

/-!
# Basic facts about the hypergraph of induced copies

## Main statements

* `SimpleGraph.induce_inducedCopies_congr`: the copies inside `X` depend only on the graphs
  inside `X`.
* `SimpleGraph.inducedCopies_cast`: relabeling `Fin m` as `Fin n` along `m = n` does not change the
  copies.
* `SimpleGraph.isJanson_induce_inducedCopies_of_le_one`: the copies of a graph on at most one
  vertex in a nonempty set form a Janson hypergraph, since `Λ_p` vanishes on them.
-/

public section

open scoped Hypergraph

namespace SimpleGraph

variable {V W : Type*} {F : SimpleGraph W} {G G' H H' : SimpleGraph V} {X : Set V}

private lemma edgeSet_induce_inducedCopies_subset (hG : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y ↔ H.Adj x y)
    (hG' : ∀ x ∈ X, ∀ y ∈ X, G'.Adj x y ↔ H'.Adj x y) :
    E((inducedCopies F G' G).induce X) ⊆ E((inducedCopies F H' H).induce X) := by
  rintro _ ⟨⟨φ, rfl, hφ⟩, hLX⟩
  have hφX (a : W) : φ a ∈ X := hLX (Set.mem_range_self a)
  refine ⟨⟨⟨φ.toEmbedding, ?_⟩, rfl, ?_⟩, hLX⟩
  · intro a b
    exact (hG _ (hφX a) _ (hφX b)).symm.trans φ.map_rel_iff
  · intro a b hab
    exact (hG' _ (hφX a) _ (hφX b)).1 (hφ hab)

/-- The copies inside `X` depend only on the graphs inside `X`. -/
lemma induce_inducedCopies_congr (hG : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y ↔ H.Adj x y)
    (hG' : ∀ x ∈ X, ∀ y ∈ X, G'.Adj x y ↔ H'.Adj x y) :
    (inducedCopies F G' G).induce X = (inducedCopies F H' H).induce X :=
  Hypergraph.ext rfl ((edgeSet_induce_inducedCopies_subset hG hG').antisymm
    (edgeSet_induce_inducedCopies_subset (fun x hx y hy ↦ (hG x hx y hy).symm)
      fun x hx y hy ↦ (hG' x hx y hy).symm))

/-- Relabeling `Fin m` as `Fin n` along `m = n` does not change the copies. -/
lemma inducedCopies_cast {m n : ℕ} (h : m = n) (F : SimpleGraph (Fin m)) :
    inducedCopies (cast (congrArg (fun k ↦ SimpleGraph (Fin k)) h) F) G' G =
      inducedCopies F G' G := by
  subst h
  rfl

/-- A graph on at most one vertex has an induced copy at every vertex of `G`. -/
private def embeddingOfSubsingleton [Subsingleton W] (F : SimpleGraph W) (w : V) : F ↪g G where
  toFun _ := w
  inj' a b _ := Subsingleton.elim a b
  map_rel_iff' {a b} := by simp [Subsingleton.elim a b]

/-- The copies of a graph on at most one vertex in a nonempty finite set form a `(p, R)`-Janson
hypergraph. -/
lemma isJanson_induce_inducedCopies_of_le_one {s : ℕ} (hs : s ≤ 1) (F : SimpleGraph (Fin s))
    {X : Finset V} (hX : X.Nonempty) {p R : ℝ} :
    ((inducedCopies F G' G).induce X).IsJanson p R := by
  have := Fin.subsingleton_iff_le_one.2 hs
  obtain ⟨w, hw⟩ := hX
  refine Hypergraph.isJanson_of_ncard_le_one X.finite_toSet ?_ ?_
  · refine ⟨_, ⟨embeddingOfSubsingleton F w, rfl, ?_⟩, ?_⟩
    · intro a b hab
      exact absurd (Subsingleton.elim a b) hab.ne
    · rintro _ ⟨a, rfl⟩
      exact hw
  · rintro _ ⟨⟨φ, rfl, -⟩, -⟩
    rwa [Set.ncard_range_of_injective φ.injective, Nat.card_eq_fintype_card, Fintype.card_fin]

end SimpleGraph

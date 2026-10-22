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

* `SimpleGraph.induce_inducedCopies_congr`: the copies inside `X` depend only on the graphs
  inside `X`.
* `SimpleGraph.inducedCopies_cast`: relabelling `Fin m` as `Fin n` along `m = n` does not change
  the copies.
* `SimpleGraph.isJanson_induce_inducedCopies_of_le_one`: the copies of a graph on at most one
  vertex in a nonempty set form a Janson hypergraph, since `Λ_p` vanishes on them.
-/

@[expose] public section

open scoped Hypergraph

namespace SimpleGraph

variable {V W : Type*} {F : SimpleGraph W} {G G' H H' : SimpleGraph V} {X : Set V}

lemma mem_edgeSet_inducedCopies {L : Set V} :
    L ∈ E(inducedCopies F G' G) ↔
      ∃ φ : F ↪g G, Set.range φ = L ∧ ∀ ⦃x y⦄, F.Adj x y → G'.Adj (φ x) (φ y) := .rfl

private lemma mem_edgeSet_induce_inducedCopies_of_agree
    (hG : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y ↔ H.Adj x y)
    (hG' : ∀ x ∈ X, ∀ y ∈ X, G'.Adj x y ↔ H'.Adj x y) {L : Set V}
    (hL : L ∈ E((inducedCopies F G' G).induce X)) : L ∈ E((inducedCopies F H' H).induce X) := by
  obtain ⟨⟨φ, hφL, hφ⟩, hLX⟩ := hL
  have hφX (a : W) : φ a ∈ X := hLX (hφL ▸ Set.mem_range_self a)
  refine ⟨⟨⟨φ.toEmbedding, ?_⟩, hφL, ?_⟩, hLX⟩
  · intro a b
    exact (hG _ (hφX a) _ (hφX b)).symm.trans φ.map_rel_iff
  · intro a b hab
    exact (hG' _ (hφX a) _ (hφX b)).1 (hφ hab)

/-- The copies inside `X` depend only on the graphs inside `X`. -/
lemma induce_inducedCopies_congr (hG : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y ↔ H.Adj x y)
    (hG' : ∀ x ∈ X, ∀ y ∈ X, G'.Adj x y ↔ H'.Adj x y) :
    (inducedCopies F G' G).induce X = (inducedCopies F H' H).induce X :=
  Hypergraph.ext rfl <| Set.ext fun _ ↦
    ⟨mem_edgeSet_induce_inducedCopies_of_agree hG hG',
      mem_edgeSet_induce_inducedCopies_of_agree (fun x hx y hy ↦ (hG x hx y hy).symm)
        (fun x hx y hy ↦ (hG' x hx y hy).symm)⟩

/-- Relabelling `Fin m` as `Fin n` along `m = n` does not change the copies. -/
lemma inducedCopies_cast {m n : ℕ} (h : m = n) (F : SimpleGraph (Fin m)) :
    inducedCopies (cast (congrArg (fun k ↦ SimpleGraph (Fin k)) h) F) G' G =
      inducedCopies F G' G := by
  subst h
  rfl

/-- The copies of a graph on at most one vertex in a nonempty finite set form a
`(p, R)`-Janson hypergraph. -/
lemma isJanson_induce_inducedCopies_of_le_one {s : ℕ} (hs : s ≤ 1) (F : SimpleGraph (Fin s))
    {X : Finset V} (hX : X.Nonempty) {p R : ℝ} :
    ((inducedCopies F G' G).induce X).IsJanson p R := by
  have hsub (a b : Fin s) : a = b := Fin.ext (by grind)
  obtain ⟨w, hw⟩ := hX
  refine Hypergraph.isJanson_of_ncard_le_one X.finite_toSet ?_ ?_
  · let φ : F ↪g G := ⟨⟨fun _ ↦ w, fun a b _ ↦ hsub a b⟩, fun {a b} ↦
      ⟨fun h ↦ absurd h (G.loopless.irrefl w), fun h ↦ absurd (hsub a b) (F.ne_of_adj h)⟩⟩
    refine ⟨Set.range φ, ⟨φ, rfl, fun a b hab ↦ absurd (hsub a b) (F.ne_of_adj hab)⟩, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact hw
  · rintro e ⟨⟨φ, rfl, -⟩, -⟩
    rw [Set.ncard_range_of_injective φ.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hs

end SimpleGraph

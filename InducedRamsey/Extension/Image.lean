/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson

/-!
# Janson hypergraphs and injective images

The image of a `(p, R)`-Janson hypergraph under a map that is injective on its vertices is
`(p, R)`-Janson: the map identifies the edges, the sets `L` of vertices and their degrees.
-/

@[expose] public section

open scoped Hypergraph

namespace Hypergraph

variable {α β : Type*} {H : Hypergraph α} {f : α → β} {p R : ℝ}

/-- The image of a `(p, R)`-Janson hypergraph under a map injective on its vertices is
`(p, R)`-Janson. -/
lemma IsJanson.image_of_injOn (h : H.IsJanson p R) (hf : Set.InjOn f V(H)) :
    (H.image f).IsJanson p R := by
  obtain hR | ⟨ν, hν, hlt⟩ := h
  · exact .inl hR
  set ν' : Set β → ℝ := fun e ↦ ν (f ⁻¹' e ∩ V(H))
  have hν' (e : Set α) (he : e ⊆ V(H)) : ν' (f '' e) = ν e := by
    simp only [ν', hf.preimage_image_inter he]
  have hinj : Set.InjOn (Set.image f) {e | e ⊆ V(H)} := fun e he e' he' hee' ↦
    (hf.image_eq_image_iff he he').1 hee'
  have hdeg (L : Set α) (hL : L ⊆ V(H)) :
      (H.image f).weightedDegree ν' (f '' L) = H.weightedDegree ν L := by
    have : {e ∈ E(H.image f) | f '' L ⊆ e} = Set.image f '' {e ∈ E(H) | L ⊆ e} := by
      ext e'
      simp only [Set.mem_ofPred_eq, image_edgeSet, Set.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hLe⟩
        exact ⟨e, ⟨he, (hf.image_subset_image_iff hL he.subset_vertexSet).1 hLe⟩, rfl⟩
      · rintro ⟨e, ⟨he, hLe⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, Set.image_mono hLe⟩
    rw [weightedDegree, this,
      finsum_mem_image (hinj.mono (s₁ := {e ∈ E(H) | L ⊆ e}) fun e he ↦ he.1.subset_vertexSet),
      weightedDegree]
    exact finsum_mem_congr rfl fun e he ↦ hν' e he.1.subset_vertexSet
  refine .inr ⟨ν', fun e ↦ hν _, ?_⟩
  have hmass : (H.image f).mass ν' = H.mass ν := by
    rw [mass, image_edgeSet, finsum_mem_image (hinj.mono fun e he ↦ he.subset_vertexSet), mass]
    exact finsum_mem_congr rfl fun e he ↦ hν' e he.subset_vertexSet
  have hlam : (H.image f).lambda p ν' = H.lambda p ν := by
    have : {L | L ⊆ V(H.image f) ∧ 2 ≤ L.ncard} =
        Set.image f '' {L | L ⊆ V(H) ∧ 2 ≤ L.ncard} := by
      ext L'
      simp only [Set.mem_ofPred_eq, image_vertexSet, Set.mem_image]
      constructor
      · rintro ⟨hL', h2⟩
        refine ⟨f ⁻¹' L' ∩ V(H), ⟨Set.inter_subset_right, ?_⟩, ?_⟩
        · rwa [← (hf.mono Set.inter_subset_right).ncard_image, Set.image_preimage_inter,
            Set.inter_eq_left.2 hL']
        · rw [Set.image_preimage_inter, Set.inter_eq_left.2 hL']
      · rintro ⟨L, ⟨hL, h2⟩, rfl⟩
        exact ⟨Set.image_mono hL, by rwa [(hf.mono hL).ncard_image]⟩
    rw [lambda, this,
      finsum_mem_image (hinj.mono (s₁ := {L | L ⊆ V(H) ∧ 2 ≤ L.ncard}) fun L hL ↦ hL.1), lambda]
    refine finsum_mem_congr rfl ?_
    rintro L ⟨hL, -⟩
    rw [hdeg L hL, (hf.mono hL).ncard_image]
  rwa [hmass, hlam]

end Hypergraph

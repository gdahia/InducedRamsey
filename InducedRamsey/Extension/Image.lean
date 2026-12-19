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

## Main statements

* `Hypergraph.IsJanson.image_of_injOn`: the image of a Janson hypergraph is Janson.
-/

public section

open scoped Hypergraph

namespace Hypergraph

variable {α β : Type*} {H : Hypergraph α} {f : α → β} {ν : Set α → ℝ} {p R : ℝ}

/-- The measure on the image of `H` under `f` that gives `e` the mass of the set of vertices of `H`
mapped into `e`. -/
private def imageMeasure (H : Hypergraph α) (f : α → β) (ν : Set α → ℝ) (e : Set β) : ℝ :=
  ν (f ⁻¹' e ∩ V(H))

private lemma imageMeasure_image (hf : Set.InjOn f V(H)) {e : Set α} (he : e ⊆ V(H)) :
    imageMeasure H f ν (f '' e) = ν e := by
  rw [imageMeasure, hf.preimage_image_inter he]

private lemma injOn_image_edgeSet (hf : Set.InjOn f V(H)) : Set.InjOn (f '' ·) E(H) :=
  hf.image.mono fun _ he ↦ he.subset_vertexSet

private lemma mass_image (hf : Set.InjOn f V(H)) :
    (H.image f).mass (imageMeasure H f ν) = H.mass ν := by
  rw [mass, image_edgeSet, finsum_mem_image (injOn_image_edgeSet hf), mass]
  refine finsum_mem_congr rfl ?_
  intro e he
  exact imageMeasure_image hf he.subset_vertexSet

private lemma weightedDegree_image (hf : Set.InjOn f V(H)) {L : Set α} (hL : L ⊆ V(H)) :
    (H.image f).weightedDegree (imageMeasure H f ν) (f '' L) = H.weightedDegree ν L := by
  have h : {e ∈ E(H.image f) | f '' L ⊆ e} = (f '' ·) '' {e ∈ E(H) | L ⊆ e} := by
    ext e'
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hLe⟩
      exact ⟨e, ⟨he, (hf.image_subset_image_iff hL he.subset_vertexSet).1 hLe⟩, rfl⟩
    · rintro ⟨e, ⟨he, hLe⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, Set.image_mono hLe⟩
  rw [weightedDegree, h, finsum_mem_image ((injOn_image_edgeSet hf).mono (Set.sep_subset _ _)),
    weightedDegree]
  refine finsum_mem_congr rfl ?_
  rintro e ⟨he, -⟩
  exact imageMeasure_image hf he.subset_vertexSet

/-- The subsets of `f '' V(H)` with at least two elements are the images of those of `V(H)`. -/
private lemma setOf_two_le_ncard_image (hf : Set.InjOn f V(H)) :
    {L | L ⊆ V(H.image f) ∧ 2 ≤ L.ncard} = (f '' ·) '' {L | L ⊆ V(H) ∧ 2 ≤ L.ncard} := by
  ext L'
  constructor
  · rintro ⟨hL', h2⟩
    obtain ⟨L, hL, rfl⟩ := Set.subset_image_iff.1 hL'
    exact ⟨L, ⟨hL, (hf.mono hL).ncard_image ▸ h2⟩, rfl⟩
  · rintro ⟨L, ⟨hL, h2⟩, rfl⟩
    exact ⟨Set.image_mono hL, (hf.mono hL).ncard_image.symm ▸ h2⟩

private lemma lambda_image (hf : Set.InjOn f V(H)) :
    (H.image f).lambda p (imageMeasure H f ν) = H.lambda p ν := by
  have hinj : Set.InjOn (f '' ·) {L | L ⊆ V(H) ∧ 2 ≤ L.ncard} :=
    hf.image.mono (Set.sep_subset (𝒫 V(H)) _)
  rw [lambda, setOf_two_le_ncard_image hf, finsum_mem_image hinj, lambda]
  refine finsum_mem_congr rfl ?_
  rintro L ⟨hL, -⟩
  rw [weightedDegree_image hf hL, (hf.mono hL).ncard_image]

/-- The image of a `(p, R)`-Janson hypergraph under a map injective on its vertices is
`(p, R)`-Janson. -/
lemma IsJanson.image_of_injOn (h : H.IsJanson p R) (hf : Set.InjOn f V(H)) :
    (H.image f).IsJanson p R := by
  obtain hR | ⟨ν, hν, hlt⟩ := h
  · exact .inl hR
  refine .inr ⟨imageMeasure H f ν, fun e ↦ hν _, ?_⟩
  rwa [mass_image hf, lambda_image hf]

end Hypergraph

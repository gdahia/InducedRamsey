/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson

/-!
# Janson hypergraphs and projections

Lemma 3.5 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*: if the first projection is injective on
every edge of a hypergraph `H` on `α × β`, and the projection of `H` is `(p, R)`-Janson, then so is
`H`. The paper states it for `β = {0, 1}`.

The proof lifts a measure `ν` on the projection `π(H)` to the measure `H.liftMeasure ν`, which
puts the mass `ν A` on a chosen edge `H.edgeLift A` of `H` projecting onto `A`. The lift has the
same mass, and `Λ_p` does not increase because the projection is injective on intersections of
edges.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α β : Type*} {H : Hypergraph (α × β)} {ν : Set α → ℝ} {p R : ℝ} {A : Set α}

/-- A chosen edge of `H` whose projection is `A`, when `A` is an edge of `π(H)`. -/
noncomputable def edgeLift (H : Hypergraph (α × β)) (A : Set α) : Set (α × β) :=
  Function.invFunOn (Set.image Prod.fst) E(H) A

lemma edgeLift_mem (hA : A ∈ E(H.image Prod.fst)) : H.edgeLift A ∈ E(H) :=
  Function.invFunOn_mem hA

lemma image_fst_edgeLift (hA : A ∈ E(H.image Prod.fst)) : Prod.fst '' H.edgeLift A = A :=
  Function.invFunOn_eq hA

lemma injOn_edgeLift : Set.InjOn H.edgeLift E(H.image Prod.fst) := by
  intro A hA B hB hAB
  rw [← image_fst_edgeLift hA, ← image_fst_edgeLift hB, hAB]

/-- The measure on `H` that puts the mass `ν A` on the chosen edge `H.edgeLift A` above each edge
`A` of `π(H)`, and no mass elsewhere. -/
noncomputable def liftMeasure (H : Hypergraph (α × β)) (ν : Set α → ℝ) : Set (α × β) → ℝ :=
  (H.edgeLift '' E(H.image Prod.fst)).indicator fun e ↦ ν (Prod.fst '' e)

lemma liftMeasure_nonneg (hν : 0 ≤ ν) : 0 ≤ H.liftMeasure ν :=
  Set.indicator_nonneg fun _ _ ↦ hν _

lemma liftMeasure_edgeLift (hA : A ∈ E(H.image Prod.fst)) :
    H.liftMeasure ν (H.edgeLift A) = ν A := by
  rw [liftMeasure, Set.indicator_of_mem (Set.mem_image_of_mem _ hA), image_fst_edgeLift hA]

lemma image_edgeLift_subset : H.edgeLift '' E(H.image Prod.fst) ⊆ E(H) := by
  rintro _ ⟨A, hA, rfl⟩
  exact edgeLift_mem hA

/-- The lifted measure has the mass of `ν`. -/
lemma mass_liftMeasure : H.mass (H.liftMeasure ν) = (H.image Prod.fst).mass ν := by
  rw [mass, finsum_mem_def, liftMeasure, Set.indicator_indicator,
    Set.inter_eq_right.2 image_edgeLift_subset, ← finsum_mem_def, finsum_mem_image injOn_edgeLift,
    mass]
  exact finsum_mem_congr rfl fun A hA ↦ by rw [image_fst_edgeLift hA]

/-- Sums over pairs of edges of `H` weighted by the lifted measure are sums over pairs of edges of
`π(H)`. -/
lemma sum_sum_liftMeasure (hV : V(H).Finite) (F : Set (α × β) → Set (α × β) → ℝ) :
    ∑ e ∈ (finite_edgeSet hV).toFinset, ∑ f ∈ (finite_edgeSet hV).toFinset,
        H.liftMeasure ν e * H.liftMeasure ν f * F e f =
      ∑ A ∈ (finite_edgeSet (H := H.image Prod.fst) (hV.image Prod.fst)).toFinset,
        ∑ B ∈ (finite_edgeSet (H := H.image Prod.fst) (hV.image Prod.fst)).toFinset,
          ν A * ν B * F (H.edgeLift A) (H.edgeLift B) := by
  classical
  have hEK := finite_edgeSet (H := H.image Prod.fst) (hV.image Prod.fst)
  have hsub : hEK.toFinset.image H.edgeLift ⊆ (finite_edgeSet hV).toFinset := by
    intro e he
    obtain ⟨A, hA, rfl⟩ := mem_image.1 he
    simpa using edgeLift_mem (hEK.mem_toFinset.1 hA)
  have hzero (e) (he : e ∉ hEK.toFinset.image H.edgeLift) : H.liftMeasure ν e = 0 := by
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨A, hA, rfl⟩
    exact he (mem_image_of_mem _ (hEK.mem_toFinset.2 hA))
  have hinj : Set.InjOn H.edgeLift hEK.toFinset := fun A hA B hB ↦
    injOn_edgeLift (hEK.mem_toFinset.1 hA) (hEK.mem_toFinset.1 hB)
  rw [← sum_subset hsub fun e _ he ↦ by simp [hzero e he], sum_image hinj]
  refine sum_congr rfl ?_
  intro A hA
  rw [← sum_subset hsub fun f _ hf ↦ by simp [hzero f hf], sum_image hinj]
  refine sum_congr rfl ?_
  intro B hB
  rw [liftMeasure_edgeLift (hEK.mem_toFinset.1 hA), liftMeasure_edgeLift (hEK.mem_toFinset.1 hB)]

open scoped Classical in
/-- If the projection is injective on `e ∩ f`, the inner sum of `Λ_p` over the sets `L ⊆ e ∩ f`
with `|L| ≥ 2` is at most the inner sum over their projections. -/
lemma sum_inv_pow_le_of_injOn (hV : V(H).Finite) (hp : 0 < p) {e f : Set (α × β)}
    (hX : Set.InjOn Prod.fst (e ∩ f)) :
    ∑ L ∈ (finite_setOf_two_le_ncard hV).toFinset with L ⊆ e ∩ f, (p ^ L.ncard)⁻¹ ≤
      ∑ M ∈ (finite_setOf_two_le_ncard (H := H.image Prod.fst) (hV.image _)).toFinset
        with M ⊆ Prod.fst '' e ∩ Prod.fst '' f, (p ^ M.ncard)⁻¹ := by
  have himg (L) (hL : L ∈ {L ∈ (finite_setOf_two_le_ncard hV).toFinset | L ⊆ e ∩ f}) :
      (Prod.fst '' L).ncard = L.ncard :=
    (hX.mono (mem_filter.1 hL).2).ncard_image
  rw [sum_congr rfl fun L hL ↦ by rw [← himg L hL],
    ← sum_image (f := fun M ↦ (p ^ M.ncard)⁻¹) (g := Set.image Prod.fst) fun L hL L' hL' ↦
      (hX.image_eq_image_iff (mem_filter.1 hL).2 (mem_filter.1 hL').2).1]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
  intro M hM
  obtain ⟨L, hL, rfl⟩ := mem_image.1 hM
  obtain ⟨hLm, hLef⟩ := mem_filter.1 hL
  obtain ⟨hLV, hL2⟩ := (finite_setOf_two_le_ncard hV).mem_toFinset.1 hLm
  refine mem_filter.2 ⟨(finite_setOf_two_le_ncard (H := H.image Prod.fst)
    (hV.image _)).mem_toFinset.2
    ⟨Set.image_mono hLV, (himg L hL).symm ▸ hL2⟩, ?_⟩
  exact Set.subset_inter (Set.image_mono (hLef.trans Set.inter_subset_left))
    (Set.image_mono (hLef.trans Set.inter_subset_right))

/-- If the projection is injective on every edge, lifting does not increase `Λ_p`. -/
lemma lambda_liftMeasure_le (hV : V(H).Finite) (hp : 0 < p)
    (hinj : ∀ e ∈ E(H), Set.InjOn Prod.fst e) (hν : 0 ≤ ν) :
    H.lambda p (H.liftMeasure ν) ≤ (H.image Prod.fst).lambda p ν := by
  classical
  have hEK := finite_edgeSet (H := H.image Prod.fst) (hV.image Prod.fst)
  rw [lambda_eq_sum_sum hV, lambda_eq_sum_sum (hV.image _), sum_sum_liftMeasure hV]
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro B hB
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hν A) (hν B))
  have h := sum_inv_pow_le_of_injOn (f := H.edgeLift B) hV hp
    ((hinj _ (edgeLift_mem (hEK.mem_toFinset.1 hA))).mono Set.inter_subset_left)
  rwa [image_fst_edgeLift (hEK.mem_toFinset.1 hA), image_fst_edgeLift (hEK.mem_toFinset.1 hB)]
    at h

/-- **Lemma 3.5.** Let `p > 0`. If `Prod.fst` is injective on every edge of `H` and the projection
`π(H)` is `(p, R)`-Janson, then `H` is `(p, R)`-Janson. -/
lemma IsJanson.of_image_fst (h : (H.image Prod.fst).IsJanson p R) (hV : V(H).Finite)
    (hp : 0 < p) (hinj : ∀ e ∈ E(H), Set.InjOn Prod.fst e) : H.IsJanson p R := by
  rcases le_or_gt R 0 with hR | hR
  · exact .inl hR
  obtain ⟨ν, hν, hlt⟩ := (isJanson_iff hR).1 h
  refine .inr ⟨H.liftMeasure ν, liftMeasure_nonneg hν, ?_⟩
  rw [mass_liftMeasure]
  exact (mul_le_mul_of_nonneg_left (lambda_liftMeasure_le hV hp hinj hν) hR.le).trans_lt hlt

end Hypergraph

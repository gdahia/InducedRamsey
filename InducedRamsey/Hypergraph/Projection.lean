/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import InducedRamsey.Hypergraph.Janson
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Positivity

/-!
# Janson hypergraphs and projections

Lemma 3.5 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, which the paper states for hypergraphs on
`α × {0, 1}`. The proof lifts a measure `ν` on the projection `π(H)` to the measure
`H.liftMeasure ν`, which puts the mass `ν A` on a chosen edge `H.edgeLift A` of `H` projecting onto
`A`. The lift has the same mass, and `Λ_p` does not increase because the projection is injective on
intersections of edges.

## Main statements

* `Hypergraph.IsJanson.of_image_fst`: if the first projection is injective on every edge of a
  hypergraph `H` on `α × β`, and the projection of `H` is `(p, R)`-Janson, then so is `H`.
-/

public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α β : Type*} {H : Hypergraph (α × β)} {ν : Set α → ℝ} {p R : ℝ} {A : Set α}

/-- A chosen edge of `H` whose projection is `A`, when `A` is an edge of `π(H)`. -/
private noncomputable def edgeLift (H : Hypergraph (α × β)) (A : Set α) : Set (α × β) :=
  Function.invFunOn (Set.image Prod.fst) E(H) A

private lemma edgeLift_mem (hA : A ∈ E(H.image Prod.fst)) : H.edgeLift A ∈ E(H) :=
  Function.invFunOn_mem hA

private lemma image_fst_edgeLift (hA : A ∈ E(H.image Prod.fst)) : Prod.fst '' H.edgeLift A = A :=
  Function.invFunOn_eq hA

private lemma injOn_edgeLift : Set.InjOn H.edgeLift E(H.image Prod.fst) := by
  intro A hA B hB hAB
  rw [← image_fst_edgeLift hA, ← image_fst_edgeLift hB, hAB]

/-- The measure on `H` that puts the mass `ν A` on the chosen edge `H.edgeLift A` above each edge
`A` of `π(H)`, and no mass elsewhere. -/
private noncomputable def liftMeasure (H : Hypergraph (α × β)) (ν : Set α → ℝ) :
    Set (α × β) → ℝ :=
  (H.edgeLift '' E(H.image Prod.fst)).indicator fun e ↦ ν (Prod.fst '' e)

private lemma liftMeasure_nonneg (hν : 0 ≤ ν) : 0 ≤ H.liftMeasure ν :=
  Set.indicator_nonneg fun _ _ ↦ hν _

private lemma liftMeasure_edgeLift (hA : A ∈ E(H.image Prod.fst)) :
    H.liftMeasure ν (H.edgeLift A) = ν A := by
  rw [liftMeasure, Set.indicator_of_mem (Set.mem_image_of_mem _ hA), image_fst_edgeLift hA]

private lemma image_edgeLift_subset : H.edgeLift '' E(H.image Prod.fst) ⊆ E(H) := by
  rintro _ ⟨A, hA, rfl⟩
  exact edgeLift_mem hA

/-- The lifted measure has the mass of `ν`. -/
private lemma mass_liftMeasure : H.mass (H.liftMeasure ν) = (H.image Prod.fst).mass ν := by
  rw [mass, finsum_mem_def, liftMeasure, Set.indicator_indicator,
    Set.inter_eq_right.2 image_edgeLift_subset, ← finsum_mem_def, finsum_mem_image injOn_edgeLift,
    mass]
  refine finsum_mem_congr rfl ?_
  intro A hA
  rw [image_fst_edgeLift hA]

private lemma finite_edgeSet_image_fst (hV : V(H).Finite) : E(H.image Prod.fst).Finite :=
  finite_edgeSet (hV.image Prod.fst)

/-- A sum over the edges of `H` that vanishes off the support of the lifted measure is a sum over
the edges of `π(H)`. -/
private lemma sum_edgeLift_eq (hV : V(H).Finite) (g : Set (α × β) → ℝ)
    (hg : ∀ e, H.liftMeasure ν e = 0 → g e = 0) :
    ∑ e ∈ (finite_edgeSet hV).toFinset, g e =
      ∑ A ∈ (finite_edgeSet_image_fst hV).toFinset, g (H.edgeLift A) := by
  classical
  rw [← sum_image (g := H.edgeLift) (by simpa using injOn_edgeLift)]
  refine (sum_subset ?_ ?_).symm
  · simpa [← coe_subset] using image_edgeLift_subset
  · intro e _ he
    exact hg e (Set.indicator_of_notMem (by simpa using he) _)

/-- Sums over pairs of edges of `H` weighted by the lifted measure are sums over pairs of edges of
`π(H)`. -/
private lemma sum_sum_liftMeasure (hV : V(H).Finite) (F : Set (α × β) → Set (α × β) → ℝ) :
    ∑ e ∈ (finite_edgeSet hV).toFinset, ∑ f ∈ (finite_edgeSet hV).toFinset,
        H.liftMeasure ν e * H.liftMeasure ν f * F e f =
      ∑ A ∈ (finite_edgeSet_image_fst hV).toFinset, ∑ B ∈ (finite_edgeSet_image_fst hV).toFinset,
          ν A * ν B * F (H.edgeLift A) (H.edgeLift B) := by
  rw [sum_edgeLift_eq (ν := ν) hV _ fun e he ↦ by simp [he]]
  refine sum_congr rfl ?_
  intro A hA
  rw [sum_edgeLift_eq (ν := ν) hV _ fun f hf ↦ by simp [hf]]
  refine sum_congr rfl ?_
  intro B hB
  rw [liftMeasure_edgeLift (by simpa using hA), liftMeasure_edgeLift (by simpa using hB)]

open scoped Classical in
/-- If the projection is injective on `e ∩ f`, the inner sum of `Λ_p` over the sets `L ⊆ e ∩ f`
with `2 ≤ L.ncard` is at most the inner sum over their projections. -/
private lemma sum_inv_pow_le_of_injOn (hV : V(H).Finite) (hp : 0 < p) {e f : Set (α × β)}
    (hX : Set.InjOn Prod.fst (e ∩ f)) :
    ∑ L ∈ (finite_setOf_two_le_ncard hV).toFinset with L ⊆ e ∩ f, (p ^ L.ncard)⁻¹ ≤
      ∑ M ∈ (finite_setOf_two_le_ncard (H := H.image Prod.fst) (hV.image _)).toFinset
        with M ⊆ Prod.fst '' e ∩ Prod.fst '' f, (p ^ M.ncard)⁻¹ := by
  have himg (L : Set (α × β)) (hL : L ⊆ e ∩ f) : (Prod.fst '' L).ncard = L.ncard :=
    (hX.mono hL).ncard_image
  refine sum_le_sum_of_injOn (Set.image Prod.fst) ?_ ?_ ?_ fun _ _ _ ↦ by positivity
  · intro L hL L' hL' h
    exact (hX.image_eq_image_iff (mem_filter.1 hL).2 (mem_filter.1 hL').2).1 h
  · refine image_subset_iff.2 ?_
    intro L hL
    simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL ⊢
    obtain ⟨⟨hLV, hL2⟩, hLef⟩ := hL
    exact ⟨⟨Set.image_mono hLV, by rwa [himg L hLef]⟩,
      (Set.image_mono hLef).trans (Set.image_inter_subset _ _ _)⟩
  · intro L hL
    rw [himg L (mem_filter.1 hL).2]

/-- If the projection is injective on every edge, lifting does not increase `Λ_p`. -/
private lemma lambda_liftMeasure_le (hV : V(H).Finite) (hp : 0 < p)
    (hinj : ∀ e ∈ E(H), Set.InjOn Prod.fst e) (hν : 0 ≤ ν) :
    H.lambda p (H.liftMeasure ν) ≤ (H.image Prod.fst).lambda p ν := by
  classical
  rw [lambda_eq_sum_sum hV, lambda_eq_sum_sum (hV.image _), sum_sum_liftMeasure hV]
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro B hB
  rw [Set.Finite.mem_toFinset] at hA hB
  have h := sum_inv_pow_le_of_injOn (f := H.edgeLift B) hV hp
    ((hinj _ (edgeLift_mem hA)).mono Set.inter_subset_left)
  rw [image_fst_edgeLift hA, image_fst_edgeLift hB] at h
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (hν A) (hν B))

/-- **Lemma 3.5.** Let `p > 0`. If `Prod.fst` is injective on every edge of `H` and the projection
`π(H)` is `(p, R)`-Janson, then `H` is `(p, R)`-Janson. -/
lemma IsJanson.of_image_fst (h : (H.image Prod.fst).IsJanson p R) (hV : V(H).Finite)
    (hp : 0 < p) (hinj : ∀ e ∈ E(H), Set.InjOn Prod.fst e) : H.IsJanson p R := by
  rcases le_or_gt R 0 with hR | hR
  · exact .inl hR
  obtain ⟨ν, hν, hlt⟩ := (isJanson_iff hR).1 h
  refine .inr ⟨H.liftMeasure ν, liftMeasure_nonneg hν, ?_⟩
  rw [mass_liftMeasure]
  grw [lambda_liftMeasure_le hV hp hinj hν]
  exact hlt

end Hypergraph

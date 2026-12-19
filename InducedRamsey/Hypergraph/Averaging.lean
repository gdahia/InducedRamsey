/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Linarith

/-!
# Janson hypergraphs from Janson subhypergraphs

If `H[S]` is Janson for the members `S` of a family `𝒱` in which no set with at least two elements
lies in many members, then `H` is Janson. The witness is the sum of the witnesses for the sets `S`.
By the Cauchy–Schwarz inequality its degrees satisfy `d(L) ^ 2 ≤ M * ∑ S ∈ 𝒱, d_S(L) ^ 2` when `L`
lies in at most `M` members of `𝒱`. This double count proves Lemma 6.2 of Aragão, Campos, Dahia,
Filipe and Marciano, *An exponential upper bound for induced Ramsey numbers*.

## Main statements

* `Hypergraph.isJanson_induce_of_forall_isJanson_induce`: the criterion above.
-/

public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {W : Finset α} {𝒱 : Finset (Finset α)}
  {ν : Finset α → Set α → ℝ} {M p R R₀ : ℝ}

private lemma edgeSet_induce_mono {S T : Set α} (h : S ⊆ T) : E(H.induce S) ⊆ E(H.induce T) := by
  rintro e ⟨he, heS⟩
  exact ⟨he, heS.trans h⟩

/-- The mass of the sum of the measures `ν S`, each restricted to the edges of `H[S]`, is the sum of
their masses. -/
private lemma mass_sum_indicator (h𝒱W : ∀ S ∈ 𝒱, S ⊆ W) :
    (H.induce W).mass (fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e) =
      ∑ S ∈ 𝒱, (H.induce S).mass (ν S) := by
  rw [mass_sum W.finite_toSet]
  refine sum_congr rfl ?_
  intro S hS
  exact mass_indicator (edgeSet_induce_mono (coe_subset.2 (h𝒱W S hS)))

open scoped Classical in
/-- The Cauchy–Schwarz inequality for one set `L`: if `L` lies in at most `M` members of `𝒱`, its
degree in the sum of the measures `ν S` satisfies `d(L) ^ 2 ≤ M * ∑ S ∈ 𝒱, d_S(L) ^ 2`. -/
private lemma sq_weightedDegree_sum_indicator_le (h𝒱W : ∀ S ∈ 𝒱, S ⊆ W) {L : Set α}
    (hM : #(𝒱.filter fun S : Finset α ↦ L ⊆ S) ≤ M) :
    (H.induce W).weightedDegree (fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e) L ^ 2 ≤
      M * ∑ S ∈ 𝒱, (H.induce W).weightedDegree (E(H.induce S).indicator (ν S)) L ^ 2 := by
  have h (S : Finset α) (hS : S ∈ 𝒱)
      (hne : (H.induce W).weightedDegree (E(H.induce S).indicator (ν S)) L ≠ 0) : L ⊆ S := by
    contrapose hne
    rw [weightedDegree_indicator (edgeSet_induce_mono (coe_subset.2 (h𝒱W S hS))),
      weightedDegree_eq_zero_of_not_subset hne]
  have hM₀ : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  rw [weightedDegree_sum W.finite_toSet, ← sum_filter_of_ne h]
  grw [sq_sum_le_card_mul_sum_sq, hM, filter_subset]

open scoped Classical in
/-- If every set `L ⊆ W` with at least two elements lies in at most `M` members of `𝒱`, then `Λ_p`
of the sum of the measures `ν S` is at most `M * ∑ S ∈ 𝒱, Λ_p(ν S)`. -/
private lemma lambda_sum_indicator_le (h𝒱W : ∀ S ∈ 𝒱, S ⊆ W)
    (hM : ∀ L : Set α, L ⊆ W → 2 ≤ L.ncard → #(𝒱.filter fun S : Finset α ↦ L ⊆ S) ≤ M)
    (hp : 0 < p) :
    (H.induce W).lambda p (fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e) ≤
      M * ∑ S ∈ 𝒱, (H.induce S).lambda p (ν S) := by
  have h (S : Finset α) (hS : S ∈ 𝒱) : (H.induce S).lambda p (ν S) =
      ∑ L ∈ (finite_setOf_two_le_ncard (H := H.induce W) W.finite_toSet).toFinset,
        (H.induce W).weightedDegree (E(H.induce S).indicator (ν S)) L ^ 2 / p ^ L.ncard := by
    have hSW := coe_subset.2 (h𝒱W S hS)
    rw [← lambda_indicator (H := H.induce W) hSW (edgeSet_induce_mono hSW),
      lambda_eq_sum W.finite_toSet]
  rw [sum_congr rfl h, sum_comm, mul_sum, lambda_eq_sum W.finite_toSet]
  apply sum_le_sum
  intro L hL
  obtain ⟨hLW, hL⟩ := (finite_setOf_two_le_ncard W.finite_toSet).mem_toFinset.1 hL
  rw [← sum_div, mul_div_assoc']
  grw [sq_weightedDegree_sum_indicator_le h𝒱W (hM L hLW hL)]

open scoped Classical in
/-- Let `𝒱` be a nonempty family of subsets of `W` such that each set `L ⊆ W` with at least two
elements lies in at most `M` members of `𝒱`. If `H[S]` is `(p, R₀)`-Janson for every `S ∈ 𝒱` and
`R * M < R₀ * #𝒱`, then `H[W]` is `(p, R)`-Janson. -/
lemma isJanson_induce_of_forall_isJanson_induce (h𝒱W : ∀ S ∈ 𝒱, S ⊆ W) (h𝒱 : 𝒱.Nonempty)
    (hM : ∀ L : Set α, L ⊆ W → 2 ≤ L.ncard → #(𝒱.filter fun S : Finset α ↦ L ⊆ S) ≤ M)
    (hp : 0 < p) (hR₀ : 0 < R₀) (hR : 0 < R) (hJ : ∀ S ∈ 𝒱, (H.induce S).IsJanson p R₀)
    (hcount : R * M < R₀ * #𝒱) : (H.induce W).IsJanson p R := by
  choose! ν hν hmass hlt using fun S hS ↦ (hJ S hS).exists_mass_eq S.finite_toSet hR₀ one_pos
  have hΛ : R₀ * ∑ S ∈ 𝒱, (H.induce S).lambda p (ν S) < #𝒱 := by
    rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_lt_sum_of_nonempty h𝒱 (by simpa using hlt)
  have hΛ₀ : 0 ≤ ∑ S ∈ 𝒱, (H.induce S).lambda p (ν S) := sum_nonneg fun _ _ ↦ lambda_nonneg hp
  have hcard : (0 : ℝ) < #𝒱 := by exact_mod_cast h𝒱.card_pos
  refine .inr ⟨fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e,
    fun e ↦ sum_nonneg fun S hS ↦ Set.indicator_nonneg (fun e _ ↦ hν S hS e) e, ?_⟩
  rw [mass_sum_indicator h𝒱W, sum_congr rfl hmass, sum_const, nsmul_one]
  grw [lambda_sum_indicator_le h𝒱W hM hp]
  nlinarith [mul_le_mul_of_nonneg_right hcount.le hΛ₀, mul_lt_mul_of_pos_left hΛ hcard]

end Hypergraph

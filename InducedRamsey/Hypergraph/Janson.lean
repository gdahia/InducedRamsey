/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Measure
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.NormNum

/-!
# Janson hypergraphs

Definition 2.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, and the observations of their Section 2.

## Main definitions

* `Hypergraph.IsJanson H p R`: some measure `ν` on the edges of `H` satisfies
  `R * Λ_p(ν) < e(ν) ^ 2`, with `e(ν) = H.mass ν` and `Λ_p(ν) = H.lambda p ν`. Every hypergraph is
  `(p, R)`-Janson when `R ≤ 0`.

## Main statements

* `Hypergraph.IsJanson.mono_param`: Observation 2.3.
* `Hypergraph.IsJanson.exists_mass_eq`: Observation 2.4.
* `Hypergraph.IsJanson.mono`: Observation 2.5.
-/

public section

open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H H' : Hypergraph α} {p p' R R' : ℝ}

/-- `H` is `(p, R)`-Janson: either `R ≤ 0`, or some measure `ν` satisfies
`R * Λ_p(ν) < e(ν) ^ 2`. -/
@[expose] def IsJanson (H : Hypergraph α) (p R : ℝ) : Prop :=
  R ≤ 0 ∨ ∃ ν : Set α → ℝ, 0 ≤ ν ∧ R * H.lambda p ν < H.mass ν ^ 2

lemma isJanson_of_nonpos (hR : R ≤ 0) : H.IsJanson p R := .inl hR

lemma isJanson_iff (hR : 0 < R) :
    H.IsJanson p R ↔ ∃ ν : Set α → ℝ, 0 ≤ ν ∧ R * H.lambda p ν < H.mass ν ^ 2 := by
  simp [IsJanson, hR.not_ge]

lemma not_isJanson_iff (hR : 0 < R) :
    ¬ H.IsJanson p R ↔ ∀ ν : Set α → ℝ, 0 ≤ ν → H.mass ν ^ 2 ≤ R * H.lambda p ν := by
  simp [isJanson_iff hR]

/-- **Observation 2.3.** Being `(p, R)`-Janson is preserved by increasing `p` and decreasing `R`. -/
lemma IsJanson.mono_param (h : H.IsJanson p R) (hV : V(H).Finite) (hp : 0 < p) (hpp' : p ≤ p')
    (hR : R' ≤ R) : H.IsJanson p' R' := by
  obtain hR₀ | ⟨ν, hν, hlt⟩ := h
  · exact .inl (hR.trans hR₀)
  rcases le_or_gt R' 0 with hR' | hR'
  · exact .inl hR'
  refine .inr ⟨ν, hν, ?_⟩
  have := lambda_nonneg (H := H) (ν := ν) (hp.trans_le hpp')
  grw [hR, lambda_anti hV hp hpp']
  · exact hlt
  · exact hR'.le.trans hR

/-- **Observation 2.4.** A `(p, R)`-Janson hypergraph has a witnessing measure of any given
positive mass. -/
lemma IsJanson.exists_mass_eq (h : H.IsJanson p R) (hV : V(H).Finite) (hR : 0 < R) {y : ℝ}
    (hy : 0 < y) : ∃ ν : Set α → ℝ, 0 ≤ ν ∧ H.mass ν = y ∧ R * H.lambda p ν < y ^ 2 := by
  obtain ⟨ν, hν, hlt⟩ := (isJanson_iff hR).1 h
  obtain hm | hm := (mass_nonneg (H := H) hν).lt_or_eq
  · refine ⟨fun e ↦ y / H.mass ν * ν e, fun e ↦ mul_nonneg (by positivity) (hν e), ?_, ?_⟩
    · rw [mass_const_mul, div_mul_cancel₀ _ hm.ne']
    · rw [lambda_const_mul]
      have := mul_lt_mul_of_pos_left hlt (pow_pos (div_pos hy hm) 2)
      rwa [← mul_pow, div_mul_cancel₀ _ hm.ne', mul_left_comm] at this
  · simp [lambda_eq_zero_of_mass_eq_zero hV hν hm.symm, ← hm] at hlt

/-- **Observation 2.5.** Being `(p, R)`-Janson is preserved by adding vertices and edges. -/
lemma IsJanson.mono (h : H'.IsJanson p R) (hVV : V(H') ⊆ V(H)) (hE : E(H') ⊆ E(H)) :
    H.IsJanson p R := by
  obtain hR | ⟨ν, hν, hlt⟩ := h
  · exact .inl hR
  refine .inr ⟨E(H').indicator ν, fun e ↦ Set.indicator_nonneg (fun e _ ↦ hν e) e, ?_⟩
  rwa [mass_indicator hE, lambda_indicator hVV hE]

/-- If `H[S]` is `(p, R)`-Janson, so is `H[T]` for every `T ⊇ S`. -/
lemma IsJanson.induce_mono {S T : Set α} (h : (H.induce S).IsJanson p R) (hST : S ⊆ T) :
    (H.induce T).IsJanson p R := by
  refine h.mono hST ?_
  rintro e ⟨he, heS⟩
  exact ⟨he, heS.trans hST⟩

/-- A hypergraph that is `(p, R)`-Janson for some `R > 0` has an edge. -/
lemma IsJanson.nonempty (h : H.IsJanson p R) (hR : 0 < R) : E(H).Nonempty := by
  obtain ⟨ν, -, hlt⟩ := (isJanson_iff hR).1 h
  by_contra hE
  rw [Set.not_nonempty_iff_eq_empty] at hE
  simp [mass, lambda, weightedDegree, hE] at hlt

/-- The sum `Λ_p` vanishes on a hypergraph whose edges have at most one element. -/
private lemma lambda_eq_zero_of_ncard_le_one (hV : V(H).Finite) (hH : ∀ e ∈ E(H), e.ncard ≤ 1)
    (ν : Set α → ℝ) : H.lambda p ν = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero ?_
  rintro L ⟨-, hL⟩
  have : {e ∈ E(H) | L ⊆ e} = ∅ := by
    refine Set.sep_eq_empty_iff_mem_false.2 ?_
    intro e he hLe
    grind [hH e he, Set.ncard_le_ncard hLe (hV.subset he.subset_vertexSet)]
  simp [weightedDegree, this]

/-- A hypergraph with an edge, all of whose edges have at most one element, is `(p, R)`-Janson
for every `R`. -/
lemma isJanson_of_ncard_le_one (hV : V(H).Finite) (hne : E(H).Nonempty)
    (hH : ∀ e ∈ E(H), e.ncard ≤ 1) : H.IsJanson p R := by
  refine .inr ⟨1, zero_le_one, ?_⟩
  rw [lambda_eq_zero_of_ncard_le_one hV hH, mul_zero, mass_eq_sum hV]
  simpa [sq] using hne.ne_empty

end Hypergraph

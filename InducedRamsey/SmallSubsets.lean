/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# The number of small subsets of a finite set

For `0 < x ≤ 1`, each subset `D` of `U` with at most `m` elements contributes at least `x ^ m` to
the sum `∑ D ∈ U.powerset, x ^ #D = (1 + x) ^ #U`, so there are at most `x ^ (-m) * (1 + x) ^ #U` of
them. The proof uses this bound for three values of `x`.

## Main statements

* `Finset.card_filter_card_le_le_rpow_mul_pow`: the bound for a `Finset`.
* `Set.ncard_setOf_subset_ncard_le_le_rpow_mul_pow`: the bound for a finite `Set`.
-/

public section

open scoped Finset

variable {α : Type*} {x : ℝ}

/-- For `0 < x ≤ 1`, at most `x ^ (-m) * (1 + x) ^ #U` subsets of `U` have at most `m` elements. -/
lemma Finset.card_filter_card_le_le_rpow_mul_pow (U : Finset α) (hx₀ : 0 < x) (hx₁ : x ≤ 1)
    (m : ℝ) : #{D ∈ U.powerset | #D ≤ m} ≤ x ^ (-m) * (1 + x) ^ #U := by
  calc (#{D ∈ U.powerset | (#D : ℝ) ≤ m} : ℝ)
      ≤ ∑ D ∈ U.powerset with (#D : ℝ) ≤ m, x ^ (-m) * x ^ #D := by
        rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        apply sum_le_sum
        intro D hD
        rw [← Real.rpow_natCast, ← Real.rpow_add hx₀]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx₀ hx₁ (by grind)
    _ ≤ ∑ D ∈ U.powerset, x ^ (-m) * x ^ #D :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = x ^ (-m) * (1 + x) ^ #U := by
        rw [← mul_sum, add_comm, ← sum_pow_mul_eq_add_pow x 1 U]
        simp

/-- For `0 < x ≤ 1`, at most `x ^ (-m) * (1 + x) ^ U.ncard` subsets of a finite set `U` have at most
`m` elements. -/
lemma Set.ncard_setOf_subset_ncard_le_le_rpow_mul_pow {U : Set α} (hU : U.Finite) (hx₀ : 0 < x)
    (hx₁ : x ≤ 1) (m : ℝ) :
    {S | S ⊆ U ∧ S.ncard ≤ m}.ncard ≤ x ^ (-m) * (1 + x) ^ U.ncard := by
  obtain ⟨U, rfl⟩ := hU.exists_finset_coe
  have h : {S : Set α | S ⊆ U ∧ S.ncard ≤ m} =
      (↑) '' (↑{D ∈ U.powerset | (D.card : ℝ) ≤ m} : Set (Finset α)) := by
    ext S
    constructor
    · rintro ⟨hSU, hSm⟩
      obtain ⟨D, rfl⟩ := (U.finite_toSet.subset hSU).exists_finset_coe
      rw [ncard_coe_finset] at hSm
      exact ⟨D, by simpa using ⟨hSU, hSm⟩, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      simpa using hD
  rw [h, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset, ncard_coe_finset]
  exact U.card_filter_card_le_le_rpow_mul_pow hx₀ hx₁ m

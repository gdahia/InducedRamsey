/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.FinsetMeasure
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Adding a vertex to the sets of a measure

Let `ν` be a measure on sets that do not contain a vertex `v`. The measure `ν⁺` with
`ν⁺(L ∪ {v}) = ν(L)` appears in the proof of Lemma 5.1 of Aragão, Campos, Dahia, Filipe and
Marciano, *An exponential upper bound for induced Ramsey numbers*. It has the mass of `ν`, and the
degree of a set `T` in `ν⁺` is the degree of `T \ {v}` in `ν`.

## Main definitions

* `InducedRamsey.lift v ν`: the measure `ν⁺`.

## Main statements

* `InducedRamsey.finLambda_lift`: the value of `Λ_P(ν⁺)`.
-/

public section

open Finset

namespace InducedRamsey

variable {V : Type*} [DecidableEq V] {ν : Finset V → ℝ} {P : ℝ} {v : V}

/-- The measure `ν⁺` with `ν⁺(L ∪ {v}) = ν(L)`: it gives `e` the value `ν (e \ {v})` if `v ∈ e`,
and zero otherwise. -/
@[expose] def lift (v : V) (ν : Finset V → ℝ) (e : Finset V) : ℝ :=
  if v ∈ e then ν (e.erase v) else 0

lemma lift_nonneg (hν : 0 ≤ ν) : 0 ≤ lift v ν := by
  intro e
  unfold lift
  split_ifs
  · exact hν (e.erase v)
  · exact le_rfl

variable [Fintype V]

lemma finDegree_eq_zero_of_mem (hν : ∀ e, v ∈ e → ν e = 0) {T : Finset V} (hT : v ∈ T) :
    finDegree ν T = 0 := by
  refine sum_eq_zero ?_
  grind

lemma finDegree_lift (hν : ∀ e, v ∈ e → ν e = 0) (T : Finset V) :
    finDegree (lift v ν) T = finDegree ν (T.erase v) := by
  have h : ∀ e ∈ ({e | T.erase v ⊆ e} : Finset (Finset V)), ν e ≠ 0 → v ∉ e := by grind
  simp only [finDegree, lift]
  rw [← sum_filter, ← sum_filter_of_ne h, filter_filter, filter_filter]
  exact sum_nbij' (·.erase v) (insert v) (by grind) (by grind) (by grind) (by grind) (by grind)

lemma finMass_lift (hν : ∀ e, v ∈ e → ν e = 0) : finMass (lift v ν) = finMass ν := by
  rw [finMass_eq_finDegree_empty, finDegree_lift hν, erase_empty, finMass_eq_finDegree_empty]

/-- The sets that contain `v` contribute nothing to a sum over `T` of `d_ν(T) ^ 2 / P ^ #T`. -/
private lemma sum_notMem_finDegree_sq_div (hν : ∀ e, v ∈ e → ν e = 0) (n : ℕ) :
    ∑ T with n ≤ #T ∧ v ∉ T, finDegree ν T ^ 2 / P ^ #T =
      ∑ T with n ≤ #T, finDegree ν T ^ 2 / P ^ #T := by
  rw [← filter_filter]
  refine sum_filter_of_ne ?_
  intro T _ hT hvT
  simp [finDegree_eq_zero_of_mem hν hvT] at hT

/-- Removing `v` from the sets with at least two elements that contain it. -/
private lemma sum_mem_finDegree_erase_sq_div (P : ℝ) :
    ∑ T with 2 ≤ #T ∧ v ∈ T, finDegree ν (T.erase v) ^ 2 / P ^ #T =
      ∑ T with 1 ≤ #T ∧ v ∉ T, finDegree ν T ^ 2 / P ^ (#T + 1) :=
  sum_nbij' (·.erase v) (insert v) (by grind) (by grind) (by grind) (by grind) (by grind)

/-- The sum of `d_ν(T) ^ 2 / P ^ #T` over the nonempty sets `T` is
`(∑ u, d_ν(u) ^ 2) / P + Λ_P(ν)`. -/
private lemma sum_one_le_card_finDegree_sq_div (P : ℝ) :
    ∑ T with 1 ≤ #T, finDegree ν T ^ 2 / P ^ #T =
      (∑ u, finDegree ν {u} ^ 2) / P + finLambda P ν := by
  have h : univ.filter (fun T : Finset V ↦ 1 ≤ #T) =
      powersetCard 1 univ ∪ univ.filter fun T ↦ 2 ≤ #T := by
    ext T
    simp only [mem_filter_univ, mem_union, mem_powersetCard_univ]
    grind
  rw [h, sum_union (disjoint_left.2 (by simp +contextual)), finLambda, powersetCard_one, sum_map,
    sum_div]
  simp

/-- The identity `Λ_P(ν⁺) = (1 + 1 / P) * Λ_P(ν) + (∑ u, d_ν(u) ^ 2) / P ^ 2`. -/
lemma finLambda_lift (hν : ∀ e, v ∈ e → ν e = 0) (hP : P ≠ 0) :
    finLambda P (lift v ν) =
      (1 + 1 / P) * finLambda P ν + (∑ u, finDegree ν {u} ^ 2) / P ^ 2 := by
  have h₁ : ∑ T with 2 ≤ #T ∧ v ∉ T, finDegree ν (T.erase v) ^ 2 / P ^ #T = finLambda P ν := by
    rw [finLambda, ← sum_notMem_finDegree_sq_div hν]
    refine sum_congr rfl ?_
    intro T hT
    rw [erase_eq_of_notMem (by grind)]
  have h₂ : ∑ T with 1 ≤ #T ∧ v ∉ T, finDegree ν T ^ 2 / P ^ (#T + 1) =
      ((∑ u, finDegree ν {u} ^ 2) / P + finLambda P ν) / P := by
    rw [← sum_one_le_card_finDegree_sq_div, ← sum_notMem_finDegree_sq_div hν, sum_div]
    simp only [pow_succ, div_div]
  simp only [finLambda.eq_1 P (lift v ν), finDegree_lift hν]
  rw [← sum_filter_add_sum_filter_not _ (v ∈ ·), filter_filter, filter_filter,
    sum_mem_finDegree_erase_sq_div, h₁, h₂]
  field_simp
  ring

end InducedRamsey

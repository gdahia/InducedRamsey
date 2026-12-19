/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Measures as functions of finite sets

On a finite vertex type `V`, a measure on a hypergraph `H` is determined by its values on the edges
of `H`, which are finite sets. This file computes with measures `ν : Finset V → ℝ` that vanish
outside the edges. The lemmas `mass_eq_finMass`, `weightedDegree_coe` and `lambda_eq_finLambda`
identify the mass, the degrees and `Λ_P` of a measure on `H` with these sums.

## Main definitions

* `InducedRamsey.finMass ν`: the sum of all values of `ν`.
* `InducedRamsey.finDegree ν T`: the sum of `ν e` over the sets `e ⊇ T`.
* `InducedRamsey.finLambda P ν`: the sum of `finDegree ν T ^ 2 / P ^ #T` over the sets `T` with at
  least two elements.
* `InducedRamsey.toFin H ν`: the restriction of a measure `ν : Set V → ℝ` to the edges of `H`.

## Main statements

* `Hypergraph.IsJanson.exists_fin`: a Janson hypergraph has a witness that is a function of finite
  sets.
* `InducedRamsey.isJanson_of_fin`: such a witness shows that a hypergraph is Janson.
-/

public section

open Finset
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V} {μ ν ν' : Finset V → ℝ}
  {P R : ℝ}

/-- The degree `d_ν(T)`: the sum of `ν e` over the sets `e ⊇ T`. -/
@[expose] def finDegree (ν : Finset V → ℝ) (T : Finset V) : ℝ := ∑ e with T ⊆ e, ν e

/-- The total mass `e(ν)`: the sum of all values of `ν`. -/
@[expose] def finMass (ν : Finset V → ℝ) : ℝ := ∑ e, ν e

/-- The sum `Λ_P(ν)` of `d_ν(T) ^ 2 / P ^ #T` over the sets `T` with `2 ≤ #T`. -/
@[expose] noncomputable def finLambda (P : ℝ) (ν : Finset V → ℝ) : ℝ :=
  ∑ T with 2 ≤ #T, finDegree ν T ^ 2 / P ^ #T

lemma finMass_eq_finDegree_empty : finMass ν = finDegree ν ∅ := by
  simp [finMass, finDegree]

lemma finDegree_nonneg (hν : 0 ≤ ν) (T : Finset V) : 0 ≤ finDegree ν T :=
  sum_nonneg fun e _ ↦ hν e

lemma finLambda_nonneg (hP : 0 < P) : 0 ≤ finLambda P ν := sum_nonneg fun _ _ ↦ by positivity

lemma finLambda_mono (hP : 0 < P) (hν' : 0 ≤ ν') (h : ν' ≤ ν) :
    finLambda P ν' ≤ finLambda P ν := by
  apply sum_le_sum
  intro T _
  have := finDegree_nonneg hν' T
  gcongr
  exact sum_le_sum fun e _ ↦ h e

private lemma finDegree_add (T : Finset V) : finDegree (μ + ν) T = finDegree μ T + finDegree ν T :=
  sum_add_distrib

omit [DecidableEq V] in
lemma finMass_add : finMass (μ + ν) = finMass μ + finMass ν := sum_add_distrib

lemma finLambda_add : finLambda P (μ + ν) = finLambda P μ + finLambda P ν +
    2 * ∑ T with 2 ≤ #T, finDegree μ T * finDegree ν T / P ^ #T := by
  rw [finLambda, finLambda, finLambda, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  congr 1 with T
  rw [finDegree_add]
  ring

lemma finDegree_const_mul (c : ℝ) (T : Finset V) :
    finDegree (fun e ↦ c * ν e) T = c * finDegree ν T :=
  (mul_sum ..).symm

omit [DecidableEq V] in
lemma finMass_const_mul (c : ℝ) : finMass (fun e ↦ c * ν e) = c * finMass ν := (mul_sum ..).symm

lemma finLambda_const_mul (c : ℝ) : finLambda P (fun e ↦ c * ν e) = c ^ 2 * finLambda P ν := by
  rw [finLambda, finLambda, mul_sum]
  congr 1 with T
  rw [finDegree_const_mul]
  ring

/-- The Cauchy–Schwarz inequality for the mixed term of `Λ_P(μ + ν)`. -/
lemma sq_sum_finDegree_mul_le (hP : 0 < P) :
    (∑ T with 2 ≤ #T, finDegree μ T * finDegree ν T / P ^ #T) ^ 2 ≤
      finLambda P μ * finLambda P ν := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity) ?_
  intro T _
  exact le_of_eq (by field_simp)

/-! ### Measures on the edges of a hypergraph -/

open scoped Classical in
/-- The measure `ν` restricted to the edges of `H`, as a function of finite sets. -/
noncomputable def toFin (H : Hypergraph V) (ν : Set V → ℝ) (e : Finset V) : ℝ :=
  if (e : Set V) ∈ E(H) then ν e else 0

omit [Fintype V] [DecidableEq V] in
lemma toFin_nonneg {ν : Set V → ℝ} (hν : 0 ≤ ν) : 0 ≤ toFin H ν := by
  intro e
  unfold toFin
  split_ifs
  exacts [hν _, le_rfl]

omit [Fintype V] [DecidableEq V] in
lemma mem_edgeSet_of_toFin_ne_zero {ν : Set V → ℝ} {e : Finset V} (h : toFin H ν e ≠ 0) :
    (e : Set V) ∈ E(H) := by
  by_contra he
  simp [toFin, he] at h

omit [DecidableEq V] in
open scoped Classical in
/-- A finite sum over a family of subsets of a finite type, as a sum over finite sets. -/
private lemma finsum_mem_eq_sum_coe (S : Set (Set V)) (f : Set V → ℝ) :
    ∑ᶠ e ∈ S, f e = ∑ e ∈ univ.filter fun e : Finset V ↦ (e : Set V) ∈ S, f e := by
  have hS : S = (fun e : Finset V ↦ (e : Set V)) ''
      ↑(univ.filter fun e : Finset V ↦ (e : Set V) ∈ S) := by
    ext s
    constructor
    · intro hs
      obtain ⟨e, rfl⟩ := (Set.toFinite s).exists_finset_coe
      exact ⟨e, by simpa using hs, rfl⟩
    · rintro ⟨e, he, rfl⟩
      simpa using he
  conv_lhs => rw [hS]
  rw [finsum_mem_image coe_injective.injOn, finsum_mem_coe_finset]

omit [DecidableEq V] in
lemma mass_eq_finMass (H : Hypergraph V) (ν : Set V → ℝ) : H.mass ν = finMass (toFin H ν) := by
  classical
  rw [Hypergraph.mass, finsum_mem_eq_sum_coe, finMass, sum_filter]
  rfl

lemma weightedDegree_coe (H : Hypergraph V) (ν : Set V → ℝ) (T : Finset V) :
    H.weightedDegree ν T = finDegree (toFin H ν) T := by
  classical
  rw [Hypergraph.weightedDegree, finsum_mem_eq_sum_coe, finDegree, sum_filter, sum_filter]
  congr 1 with e
  by_cases he : (e : Set V) ∈ E(H) <;> by_cases hT : T ⊆ e <;> simp [toFin, he, hT]

lemma finDegree_toFin_eq_zero {ν : Set V → ℝ} {T : Finset V} (hT : ¬ (T : Set V) ⊆ V(H)) :
    finDegree (toFin H ν) T = 0 := by
  rw [← weightedDegree_coe, Hypergraph.weightedDegree_eq_zero_of_not_subset hT]

lemma lambda_eq_finLambda (H : Hypergraph V) (ν : Set V → ℝ) (P : ℝ) :
    H.lambda P ν = finLambda P (toFin H ν) := by
  classical
  rw [Hypergraph.lambda, finsum_mem_eq_sum_coe, finLambda]
  simp only [Set.mem_ofPred_eq, Set.ncard_coe_finset, weightedDegree_coe]
  refine sum_subset ?_ ?_
  · grind
  · intro L hL hL'
    rw [finDegree_toFin_eq_zero (by grind), zero_pow two_ne_zero, zero_div]

/-- A witness for a Janson hypergraph of prescribed mass, as a function of finite sets that vanishes
outside the edges. -/
lemma _root_.Hypergraph.IsJanson.exists_fin (h : H.IsJanson P R) (hR : 0 < R) {y : ℝ} (hy : 0 < y) :
    ∃ ν : Finset V → ℝ, 0 ≤ ν ∧ (∀ e, ν e ≠ 0 → (e : Set V) ∈ E(H)) ∧ finMass ν = y ∧
      R * finLambda P ν < y ^ 2 := by
  obtain ⟨ν, hν, hmass, hlt⟩ := h.exists_mass_eq (Set.toFinite _) hR hy
  refine ⟨toFin H ν, toFin_nonneg hν, fun e ↦ mem_edgeSet_of_toFin_ne_zero, ?_, ?_⟩
  · rw [← mass_eq_finMass, hmass]
  · rwa [← lambda_eq_finLambda]

/-- A measure on finite sets that vanishes outside the edges of `H` witnesses that `H` is
Janson. -/
lemma isJanson_of_fin (hν : 0 ≤ ν) (hsupp : ∀ e, ν e ≠ 0 → (e : Set V) ∈ E(H))
    (hlt : R * finLambda P ν < finMass ν ^ 2) : H.IsJanson P R := by
  refine .inr ⟨fun s ↦ ν (Set.toFinite s).toFinset, fun s ↦ hν _, ?_⟩
  have h : toFin H (fun s ↦ ν (Set.toFinite s).toFinset) = ν := by
    ext e
    by_cases he : (e : Set V) ∈ E(H)
    · simp [toFin, he]
    · simp [toFin, he, not_imp_comm.1 (hsupp e) he]
  rwa [mass_eq_finMass, lambda_eq_finLambda, h]

end InducedRamsey

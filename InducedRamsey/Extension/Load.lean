/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.FinsetMeasure
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The load of a set

Definition 5.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*.

## Main definitions

* `InducedRamsey.load P μ L`: the load of `L` with respect to a measure `μ`.

## Main statements

* `InducedRamsey.sum_mul_load`: the mixed term of `Λ_P(μ + ν)` is the average load of `ν` with
  respect to `μ`.
-/

public section

open Finset

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] {μ : Finset V → ℝ} {P : ℝ}

/-- The load `ℓ_P(L)` of `L` with respect to `μ`: the sum of `d_μ(T) / P ^ #T` over the sets
`T ⊆ L` with at least two elements. -/
noncomputable def load (P : ℝ) (μ : Finset V → ℝ) (L : Finset V) : ℝ :=
  ∑ T ∈ L.powerset with 2 ≤ #T, finDegree μ T / P ^ #T

lemma load_nonneg (hP : 0 < P) (hμ : 0 ≤ μ) (L : Finset V) : 0 ≤ load P μ L :=
  sum_nonneg fun T _ ↦ div_nonneg (finDegree_nonneg hμ T) (pow_nonneg hP.le _)

/-- The mixed term of `Λ_P(μ + ν)` is the average load of `ν` with respect to `μ`. -/
lemma sum_mul_load (P : ℝ) (μ ν : Finset V → ℝ) :
    ∑ L, ν L * load P μ L = ∑ T with 2 ≤ #T, finDegree μ T * finDegree ν T / P ^ #T := by
  simp only [load, finDegree.eq_1 ν, mul_sum, sum_div]
  rw [sum_comm' (t' := {T | 2 ≤ #T}) (s' := fun T ↦ {L | T ⊆ L}) (by grind)]
  congr 1 with T
  congr 1 with L
  ring

end InducedRamsey

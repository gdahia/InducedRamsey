/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The union bound

## Main statements

* `Finset.card_le_mul_of_subset_biUnion`: the union bound for finite sets, with real bounds for the
  number of sets and for their sizes.
-/

public section

open scoped Finset

/-- If at most `a` finite sets of at most `b` elements each cover `t`, then `t` has at most `a * b`
elements. -/
lemma Finset.card_le_mul_of_subset_biUnion {ι β : Type*} [DecidableEq β] {s : Finset ι}
    {t : Finset β} {f : ι → Finset β} {a b : ℝ} (hb : 0 ≤ b) (ht : t ⊆ s.biUnion f) (hs : #s ≤ a)
    (hf : ∀ i ∈ s, #(f i) ≤ b) : #t ≤ a * b := by
  calc (#t : ℝ) ≤ ∑ i ∈ s, (#(f i) : ℝ) := by exact_mod_cast (card_le_card ht).trans card_biUnion_le
    _ ≤ #s * b := by simpa using sum_le_card_nsmul s _ b hf
    _ ≤ a * b := by gcongr

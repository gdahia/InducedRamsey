/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

/-!
# The pigeonhole principle for `r` colors

## Main statements

* `Finset.exists_card_div_le_card_filter`: if every element of `s` has one of `r` properties, then
  one of the properties holds for at least `#s / r` elements of `s`.
-/

public section

/-- If every element of `s` has one of the properties `P i` for `i : Fin r`, then one of the
properties holds for at least `#s / r` elements of `s`. -/
lemma Finset.exists_card_div_le_card_filter {β : Type*} {r : ℕ} (hr : 0 < r) {s : Finset β}
    {P : Fin r → β → Prop} [∀ i, DecidablePred (P i)] (h : ∀ x ∈ s, ∃ i, P i x) :
    ∃ i, (s.card : ℝ) / r ≤ (s.filter (P i)).card := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hcard : s.card ≤ ∑ i, (s.filter (P i)).card := by
    grw [← card_biUnion_le, ← card_le_card]
    intro x hx
    obtain ⟨i, hi⟩ := h x hx
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hx, hi⟩⟩
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le univ_nonempty (f := fun _ : Fin r ↦ (s.card : ℝ) / r)
    (g := fun i ↦ ((s.filter (P i)).card : ℝ)) (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
      exact_mod_cast hcard)
  exact ⟨i, hi⟩

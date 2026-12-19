/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity

/-!
# The parameters of the proof

The values (2.1) of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, for `r` colors and graphs on at most `k`
vertices. The constant `C = 300` of the paper appears as the literal `300` in the statements.

## Main definitions

* `InducedRamsey.δ`: the density `δ = 1 / r ^ 50`.
* `InducedRamsey.p`: the parameter `p = 1 / (2 ^ 25 * k ^ 2 * r ^ 4)`.
-/

public section

namespace InducedRamsey

variable {k r : ℕ}

/-- The density `δ = 1 / r ^ 50` of the sets on which the induction is applied. -/
@[expose] noncomputable def δ (r : ℕ) : ℝ := 1 / r ^ 50

/-- The parameter `p = 1 / (2 ^ 25 * k ^ 2 * r ^ 4)` of the Janson property. -/
@[expose] noncomputable def p (k r : ℕ) : ℝ := 1 / (2 ^ 25 * k ^ 2 * r ^ 4)

lemma δ_pos (hr : 1 ≤ r) : 0 < δ r := by
  unfold δ
  positivity

lemma p_pos (hk : 1 ≤ k) (hr : 1 ≤ r) : 0 < p k r := by
  unfold p
  positivity

lemma p_le_one (hk : 1 ≤ k) (hr : 1 ≤ r) : p k r ≤ 1 := by
  have : 1 ≤ 2 ^ 25 * k ^ 2 * r ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold p
  rw [div_le_one (by positivity)]
  exact_mod_cast this

end InducedRamsey

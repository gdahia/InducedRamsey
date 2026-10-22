/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

/-!
# The parameters of the proof

The values (2.1) of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*: `C = 300`, `δ = r ^ (-50)` and
`p = 1 / (2²⁵ k² r⁴)`, for `r` colours and graphs on at most `k` vertices. The constant `C`
appears as the literal `300` in the statements.
-/

@[expose] public section

namespace InducedRamsey

/-- The density `δ = r ^ (-50)` of the sets on which the induction is applied. -/
noncomputable def δ (r : ℕ) : ℝ := 1 / r ^ 50

/-- The parameter `p = 1 / (2²⁵ k² r⁴)` of the Janson property. -/
noncomputable def p (k r : ℕ) : ℝ := 1 / (2 ^ 25 * k ^ 2 * r ^ 4)

lemma δ_pos {r : ℕ} (hr : 1 ≤ r) : 0 < δ r := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  unfold δ
  positivity

lemma p_pos {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) : 0 < p k r := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < r := by exact_mod_cast hr
  unfold p
  positivity

lemma p_le_one {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) : p k r ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold p
  rw [div_le_one (by positivity)]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hk')) (one_le_pow₀ hr')

end InducedRamsey

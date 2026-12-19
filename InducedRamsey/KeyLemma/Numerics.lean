/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Parameters
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The arithmetic of the proof of the key lemma

Inequalities between the parameters of Section 6 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, for `2 ≤ r` colors, `δ = 1 / r ^ 50` and a
set of `N` vertices with `r ^ 96 ≤ N`. The exponent `N ^ 2 / (2 ^ 7 * r ^ 85)` bounds the exponents
of all the failure probabilities from below.

## Main statements

* `InducedRamsey.sq_div_le_mul_div` and `InducedRamsey.sq_div_le_mul_div_ten`: the lower bounds on
  the exponents of the failure probabilities.
* `InducedRamsey.add_le_sq_div`: this exponent exceeds the number of bits of the union bound.
-/

public section

namespace InducedRamsey

variable {r k : ℕ} {x N : ℝ}

lemma two_mul_le_sum {s : Fin r → ℕ} (hs : ∀ i, 2 ≤ s i) : 2 * r ≤ ∑ i, s i := by
  simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hs i

lemma pow_mul_add_fifty_le {t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hN : r ^ (300 * (k + t)) ≤ N) :
    r ^ (300 * k + 50) ≤ N := by
  grw [← hN]
  exact_mod_cast Nat.pow_le_pow_right hr (by grind)

lemma pow_mul_le_δ_mul (hr : 1 ≤ r) (hN : r ^ (300 * k + 50) ≤ N) :
    r ^ (300 * k) ≤ δ r * N := by
  rwa [δ, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]

lemma natCast_le_pow_mul (hr : 2 ≤ r) (k : ℕ) : k ≤ (r : ℝ) ^ (300 * k) := by
  have h : k ≤ r ^ (300 * k) := by
    grw [← Nat.pow_le_pow_right (by grind) (by grind : k ≤ 300 * k), ← Nat.lt_pow_self (by grind)]
  exact_mod_cast h

/-- `1 + 5 * N + 17 * δ ^ 2 * N ^ 2 ≤ N ^ 2 / (2 ^ 7 * x ^ 85)` for `δ = 1 / x ^ 50`, `2 ≤ x` and
`x ^ 96 ≤ N`. -/
lemma add_le_sq_div (hx : 2 ≤ x) (hN : x ^ 96 ≤ N) :
    1 + 5 * N + 17 * ((1 / x ^ 50) ^ 2 * N ^ 2) ≤ N ^ 2 / (2 ^ 7 * x ^ 85) := by
  have hm : 2 ^ 11 ≤ N / x ^ 85 := by
    rw [le_div_iff₀ (by positivity)]
    grw [← hN, (by ring : x ^ 96 = x ^ 11 * x ^ 85), hx]
  have hN₁ : 1 ≤ N := (one_le_pow₀ (by linarith)).trans hN
  have hNm : 0 ≤ N * (N / x ^ 85) := mul_nonneg (by linarith) (by linarith)
  rw [(by field_simp : N ^ 2 / (2 ^ 7 * x ^ 85) = N * (N / x ^ 85) / 2 ^ 7),
    (by field_simp : 17 * ((1 / x ^ 50) ^ 2 * N ^ 2) = 17 * (N * (N / x ^ 85)) / x ^ 15)]
  nlinarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 17 * (N * (N / x ^ 85)))
    (by positivity) (pow_le_pow_left₀ (by norm_num) hx 15)]

lemma sixtyFour_mul_le_δ_mul (hr : 2 ≤ r) (hk : 1 ≤ k) (hN : r ^ (300 * k + 50) ≤ N) :
    64 * r ≤ δ r * N := by
  have h : 64 * r * r ^ 50 ≤ r ^ (300 * k + 50) := by
    calc 64 * r * r ^ 50 = 2 ^ 6 * r ^ 51 := by ring
      _ ≤ r ^ 6 * r ^ 51 := by gcongr
      _ = r ^ 57 := by ring
      _ ≤ r ^ (300 * k + 50) := Nat.pow_le_pow_right (by grind) (by grind)
  rw [δ, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  grw [← hN]
  exact_mod_cast h

lemma sixteen_mul_δ_mul_le_div (hr : 2 ≤ r) (hN : 0 ≤ N) : 16 * (δ r * N) ≤ N / r ^ 33 := by
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rw [δ, one_div, inv_mul_eq_div, mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc 16 * N * r ^ 33 ≤ 2 ^ 17 * N * r ^ 33 := by gcongr; norm_num
    _ ≤ r ^ 17 * N * r ^ 33 := by gcongr
    _ = N * r ^ 50 := by ring

/-- `N ^ 2 / (2 ^ 7 * x ^ 85) ≤ u * a / (32 * x)` when `δ * N ≤ u`, `S / (4 * x) ≤ a` and
`N / x ^ 33 ≤ S`. -/
lemma sq_div_le_mul_div {u a S : ℝ} (hx : 2 ≤ x) (hN : 0 ≤ N) (hu : 1 / x ^ 50 * N ≤ u)
    (ha : S / (4 * x) ≤ a) (hS : N / x ^ 33 ≤ S) :
    N ^ 2 / (2 ^ 7 * x ^ 85) ≤ u * a / (32 * x) := by
  have hu₀ : 0 ≤ u := (by positivity : (0 : ℝ) ≤ _).trans hu
  grw [← ha, ← hS, ← hu]
  exact le_of_eq (by field_simp; ring)

/-- `N ^ 2 / (2 ^ 7 * x ^ 85) ≤ u * a / 10` when `δ * N ≤ u`, `S / 2 ≤ a` and
`N / x ^ 33 ≤ S`. -/
lemma sq_div_le_mul_div_ten {u a S : ℝ} (hx : 2 ≤ x) (hN : 0 ≤ N) (hu : 1 / x ^ 50 * N ≤ u)
    (ha : S / 2 ≤ a) (hS : N / x ^ 33 ≤ S) : N ^ 2 / (2 ^ 7 * x ^ 85) ≤ u * a / 10 := by
  have hu₀ : 0 ≤ u := (by positivity : (0 : ℝ) ≤ _).trans hu
  grw [← ha, ← hS, ← hu]
  calc N ^ 2 / (2 ^ 7 * x ^ 85) = N ^ 2 / (2 ^ 7 * x ^ 2 * x ^ 83) := by ring
    _ ≤ N ^ 2 / (2 ^ 7 * 2 ^ 2 * x ^ 83) := by gcongr
    _ ≤ N ^ 2 / (20 * x ^ 83) := by gcongr; norm_num
    _ = 1 / x ^ 50 * N * (N / x ^ 33 / 2) / 10 := by field_simp; ring

end InducedRamsey

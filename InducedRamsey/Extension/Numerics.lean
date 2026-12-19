/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Containers.NonJanson
public import InducedRamsey.Parameters
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical bounds for the extension lemma

The inequalities between the parameters of Lemma 5.1 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. They concern Theorem 4.1 for
`t = 2 ^ 9 * r` and `q = 1 / (2 ^ 13 * r ^ 2)`, and sets that omit at most `β * m` of `m` elements,
for `β = 1 / (2 ^ 7 * r ^ 2)`.

## Main statements

* `InducedRamsey.one_div_rpow_neg_mul_one_add_pow_le`: the bound (5.9) on the number of large
  subsets.
* `InducedRamsey.two_div_rpow_le`: the bound (5.7) on the number of containers.
* `InducedRamsey.containerFactor_mul`: the value of the factor `η` of Theorem 4.1.
* `InducedRamsey.p_le_div`: the condition on `p` in Theorem 4.1.
* `InducedRamsey.one_add_one_div_p_mul_le` and `InducedRamsey.div_p_sq_le`: the bounds (5.8) on the
  two error terms of the extension step.
-/

public section

namespace InducedRamsey

variable {k r s : ℕ} {m : ℝ}

private lemma sq_le_two_pow (hr : 1 ≤ r) : r ^ 2 ≤ 2 ^ (2 * r - 2) := by
  calc r ^ 2 ≤ (2 ^ (r - 1)) ^ 2 := by
        gcongr
        grind [Nat.lt_two_pow_self (n := r - 1)]
    _ = 2 ^ (2 * r - 2) := by rw [← pow_mul]; congr 1; grind

private lemma one_add_le_four_rpow {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ 4 ^ x := by
  calc 1 + x ≤ Real.exp 1 ^ x := by
        rw [Real.exp_one_rpow, add_comm]
        exact Real.add_one_le_exp x
    _ ≤ 4 ^ x := by
        gcongr
        linarith [Real.exp_one_lt_d9]

/-- **(5.9).** For `β = 1 / (2 ^ 7 * r ^ 2)`,
`β ^ (-β * m) * (1 + β) ^ m ≤ 2 ^ (3 * m / (64 * r))`. -/
lemma one_div_rpow_neg_mul_one_add_pow_le (hr : 2 ≤ r) (m : ℕ) :
    (1 / (2 ^ 7 * r ^ 2) : ℝ) ^ (-(1 / (2 ^ 7 * r ^ 2) * m : ℝ)) *
      (1 + 1 / (2 ^ 7 * r ^ 2) : ℝ) ^ m ≤ 2 ^ (3 * m / (64 * r) : ℝ) := by
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hbase : (4 * (2 ^ 7 * r ^ 2) : ℝ) ≤ 2 ^ (2 * r + 7) := by
    calc (4 * (2 ^ 7 * r ^ 2) : ℝ) = 2 ^ 9 * r ^ 2 := by ring
      _ ≤ 2 ^ 9 * 2 ^ (2 * r - 2) := by
          gcongr
          exact_mod_cast sq_le_two_pow (by grind : 1 ≤ r)
      _ = 2 ^ (2 * r + 7) := by rw [← pow_add]; congr 1; grind
  calc (1 / (2 ^ 7 * r ^ 2) : ℝ) ^ (-(1 / (2 ^ 7 * r ^ 2) * m : ℝ)) *
          (1 + 1 / (2 ^ 7 * r ^ 2) : ℝ) ^ m
      ≤ (2 ^ 7 * r ^ 2 : ℝ) ^ (1 / (2 ^ 7 * r ^ 2) * m : ℝ) *
          ((4 : ℝ) ^ (1 / (2 ^ 7 * r ^ 2) : ℝ)) ^ m := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), one_div, inv_inv]
        gcongr
        exact one_add_le_four_rpow (by positivity)
    _ = (4 * (2 ^ 7 * r ^ 2) : ℝ) ^ (1 / (2 ^ 7 * r ^ 2) * m : ℝ) := by
        rw [← Real.rpow_mul_natCast (by norm_num),
          Real.mul_rpow (x := 4) (by norm_num) (by positivity), mul_comm]
    _ ≤ ((2 : ℝ) ^ (2 * r + 7)) ^ (1 / (2 ^ 7 * r ^ 2) * m : ℝ) := by gcongr
    _ = 2 ^ ((2 * r + 7) * m / (2 ^ 7 * r ^ 2) : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num)]
        congr 1
        push_cast
        ring
    _ ≤ 2 ^ (3 * m / (64 * r) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ m * r) (by linarith : (0 : ℝ) ≤ 4 * r - 7)]

/-- **(5.7).** For `q = 1 / (2 ^ 13 * r ^ 2)` and `x ≤ 2 * m`,
`(2 / q) ^ (8 * q * x) ≤ 2 ^ (m / (64 * r))`. -/
lemma two_div_rpow_le (hr : 2 ≤ r) {x : ℝ} (hx : 0 ≤ x) (hxm : x ≤ 2 * m) :
    (2 / (1 / (2 ^ 13 * r ^ 2)) : ℝ) ^ (8 * (1 / (2 ^ 13 * r ^ 2)) * x) ≤ 2 ^ (m / (64 * r)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  have hbase : (2 / (1 / (2 ^ 13 * r ^ 2)) : ℝ) ≤ 2 ^ (8 * r) := by
    calc (2 / (1 / (2 ^ 13 * r ^ 2)) : ℝ) = 2 ^ 14 * r ^ 2 := by field_simp
      _ ≤ 2 ^ 14 * 2 ^ (2 * r - 2) := by
          gcongr
          exact_mod_cast sq_le_two_pow (by grind : 1 ≤ r)
      _ = 2 ^ (2 * r + 12) := by rw [← pow_add]; congr 1; grind
      _ ≤ 2 ^ (8 * r) := pow_le_pow_right₀ (by norm_num) (by grind)
  calc (2 / (1 / (2 ^ 13 * r ^ 2)) : ℝ) ^ (8 * (1 / (2 ^ 13 * r ^ 2)) * x)
      ≤ ((2 : ℝ) ^ (8 * r)) ^ (8 * (1 / (2 ^ 13 * r ^ 2)) * x) := by gcongr
    _ = 2 ^ (x / (128 * r)) := by
        rw [← Real.rpow_natCast_mul (by norm_num)]
        congr 1
        push_cast
        field_simp
        ring
    _ ≤ 2 ^ (m / (64 * r)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- The factor `η` of Theorem 4.1 for `t = 2 ^ 9 * r` and `q = 1 / (2 ^ 13 * r ^ 2)` satisfies
`η * (2 ^ (18 * s) * r ^ (3 * s)) = 16 * r ^ 2`. -/
lemma containerFactor_mul (s : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Hypergraph.containerFactor s (2 ^ 9 * r) (1 / (2 ^ 13 * r ^ 2)) *
      (2 ^ (18 * s) * r ^ (3 * s)) = 16 * r ^ 2 := by
  rw [Hypergraph.containerFactor, (by ring : 2 ^ 9 * r / 64 = 2 ^ 3 * r), one_div, inv_pow,
    mul_pow (2 ^ 3) r s, mul_pow (2 ^ 13) (r ^ 2) s, ← pow_mul 2 3 s, ← pow_mul 2 13 s,
    ← pow_mul r 2 s]
  field_simp
  ring

/-- The condition `p ≤ q / (16 * t * s ^ 2)` of Theorem 4.1 for `t = 2 ^ 9 * r` and
`q = 1 / (2 ^ 13 * r ^ 2)`. -/
lemma p_le_div (hr : 2 ≤ r) (hs : 1 ≤ s) (hsk : s ≤ k) :
    p k r ≤ 1 / (2 ^ 13 * r ^ 2) / (16 * (2 ^ 9 * r) * s ^ 2) := by
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  rw [p, div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  grw [(by exact_mod_cast hsk : (s : ℝ) ≤ k)]
  linarith [mul_le_mul_of_nonneg_left hr₂ (by positivity : (0 : ℝ) ≤ 2 ^ 25 * k ^ 2 * r ^ 3)]

/-! ### The error terms (5.8) -/

/-- The power of `r` that bounds both error terms. -/
private lemma two_pow_mul_le_of_pow_le (hr : 2 ≤ r) (hsk : s < k) (hm : r ^ (300 * k) ≤ m) :
    2 ^ (62 + 18 * s) * k ^ 6 * r ^ (10 + 3 * s) ≤ m := by
  have h : 2 ^ (62 + 18 * s) * k ^ 6 * r ^ (10 + 3 * s) ≤ r ^ (300 * k) := by
    calc 2 ^ (62 + 18 * s) * k ^ 6 * r ^ (10 + 3 * s)
        ≤ r ^ (62 + 18 * s) * (r ^ k) ^ 6 * r ^ (10 + 3 * s) := by
          gcongr
          exact (Nat.lt_pow_self (by grind)).le
      _ = r ^ (72 + 21 * s + 6 * k) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
      _ ≤ r ^ (300 * k) := Nat.pow_le_pow_right (by grind) (by grind)
  grw [← hm]
  exact_mod_cast h

/-- **(5.8)**, first term. For `R = p * m / (2 ^ 6 * r)` and `η` as in `containerFactor_mul`,
`(1 + 1 / p) / (η * R / 4) ≤ 1 / 8`. -/
lemma one_add_one_div_p_mul_le {η : ℝ} (hr : 2 ≤ r) (hsk : s < k)
    (hη : η * (2 ^ (18 * s) * r ^ (3 * s)) = 16 * r ^ 2) (hm : r ^ (300 * k) ≤ m) :
    (1 + 1 / p k r) * (1 / (η * (p k r * m / (2 ^ 8 * r)))) ≤ 1 / 8 := by
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by grind : 1 ≤ r)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (by grind : 1 ≤ k)
  have hX := two_pow_mul_le_of_pow_le hr hsk hm
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hX
  have hkr : (1 : ℝ) ≤ k ^ 2 * r ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk₁) (one_le_pow₀ hr₁)
  obtain rfl : η = 16 * r ^ 2 / (2 ^ (18 * s) * r ^ (3 * s)) := by
    rw [eq_div_iff (by positivity), hη]
  rw [(by unfold p; field_simp; ring : (1 + 1 / p k r) * (1 / (16 * r ^ 2 /
      (2 ^ (18 * s) * r ^ (3 * s)) * (p k r * m / (2 ^ 8 * r)))) =
    (1 + 2 ^ 25 * k ^ 2 * r ^ 4) * (2 ^ 29 * 2 ^ (18 * s) * k ^ 2 * r ^ 3 * r ^ (3 * s)) / m),
    div_le_iff₀ hm₀]
  calc ((1 + 2 ^ 25 * k ^ 2 * r ^ 4) * (2 ^ 29 * 2 ^ (18 * s) * k ^ 2 * r ^ 3 * r ^ (3 * s)) : ℝ)
      ≤ ((2 * (2 ^ 25 * k ^ 2 * r ^ 4)) *
          (2 ^ 29 * 2 ^ (18 * s) * k ^ 2 * r ^ 3 * r ^ (3 * s)) : ℝ) := by
        gcongr
        nlinarith
    _ = 1 / 8 * (2 ^ 58 * 2 ^ (18 * s) * k ^ 4 * r ^ 7 * r ^ (3 * s) * 1 : ℝ) := by ring
    _ ≤ 1 / 8 * (2 ^ 58 * 2 ^ (18 * s) * k ^ 4 * r ^ 7 * r ^ (3 * s) *
          (16 * (k ^ 2 * r ^ 3)) : ℝ) := by
        gcongr
        linarith
    _ = 1 / 8 * (2 ^ (62 + 18 * s) * k ^ 6 * r ^ (10 + 3 * s) : ℝ) := by ring
    _ ≤ 1 / 8 * m := by gcongr

/-- **(5.8)**, second term. For `β = 1 / (2 ^ 7 * r ^ 2)`,
`3 * s ^ 2 / (β * m) / p ^ 2 ≤ 1 / 8`. -/
lemma div_p_sq_le (hr : 2 ≤ r) (hsk : s < k) (hm : r ^ (300 * k) ≤ m) :
    3 * s ^ 2 / (1 / (2 ^ 7 * r ^ 2) * m) / p k r ^ 2 ≤ 1 / 8 := by
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by grind : 1 ≤ r)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (by grind : 0 < k)
  have hX := two_pow_mul_le_of_pow_le hr hsk hm
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hX
  have h₁ : (1 : ℝ) ≤ 2 ^ (18 * s) * r ^ (3 * s) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hr₁)
  rw [(by unfold p; field_simp : 3 * s ^ 2 / (1 / (2 ^ 7 * r ^ 2) * m) / p k r ^ 2 =
    3 * 2 ^ 57 * s ^ 2 * k ^ 4 * r ^ 10 / m), div_le_iff₀ hm₀]
  calc 3 * 2 ^ 57 * s ^ 2 * k ^ 4 * r ^ 10
      ≤ 3 * 2 ^ 57 * k ^ 2 * k ^ 4 * (r : ℝ) ^ 10 := by gcongr
    _ ≤ 1 / 8 * (2 ^ 62 * k ^ 6 * r ^ 10 * 1 : ℝ) := by
        linarith [(by positivity : (0 : ℝ) ≤ k ^ 6 * r ^ 10)]
    _ ≤ 1 / 8 * (2 ^ 62 * k ^ 6 * r ^ 10 * (2 ^ (18 * s) * r ^ (3 * s)) : ℝ) := by gcongr
    _ = 1 / 8 * (2 ^ (62 + 18 * s) * k ^ 6 * r ^ (10 + 3 * s) : ℝ) := by ring
    _ ≤ 1 / 8 * m := by gcongr

end InducedRamsey

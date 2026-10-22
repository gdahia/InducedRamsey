/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Parameters
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset

/-!
# Numerical bounds for the extension lemma

The inequalities between the parameters of Lemma 5.1 of Aragão, Campos, Dahia, Filipe and
Marciano, *An exponential upper bound for induced Ramsey numbers*: the number of large subsets of
`U` (5.9), the number of containers (5.7), the value of the factor `η` of Theorem 4.1 for
`t = 2⁹ r` and `q = 2⁻¹³ r⁻²`, and the condition `p ≤ q / (16 t s²)` of that theorem.
-/

@[expose] public section

open Finset

namespace InducedRamsey

/-- `r ^ 2 ≤ 2 ^ (2 r - 2)` for `r ≥ 1`. -/
lemma sq_le_two_pow {r : ℕ} (hr : 1 ≤ r) : r ^ 2 ≤ 2 ^ (2 * r - 2) := by
  have h : r ≤ 2 ^ (r - 1) := by grind [Nat.lt_two_pow_self (n := r - 1)]
  calc r ^ 2 ≤ (2 ^ (r - 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * r - 2) := by rw [← pow_mul]; congr 1; grind

/-- `1 + x ≤ 4 ^ x` for `x ≥ 0`. -/
lemma one_add_le_four_rpow {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ (4 : ℝ) ^ x := by
  have hlog : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  calc 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    _ ≤ Real.exp (Real.log 4 * x) := Real.exp_le_exp.2 (by nlinarith)
    _ = (4 : ℝ) ^ x := (Real.rpow_def_of_pos (by norm_num) x).symm

/-- The number of subsets of `U` with at most `β |U|` elements is at most
`β ^ (-β |U|) (1 + β) ^ |U|`. -/
lemma card_filter_card_le {V : Type*} (U : Finset V) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β ≤ 1) :
    (#(U.powerset.filter fun D ↦ (#D : ℝ) ≤ β * #U) : ℝ) ≤ β ^ (-(β * #U)) * (1 + β) ^ #U := by
  calc (#(U.powerset.filter fun D ↦ (#D : ℝ) ≤ β * #U) : ℝ)
      = ∑ D ∈ U.powerset.filter fun D ↦ (#D : ℝ) ≤ β * #U, (1 : ℝ) := by simp
    _ ≤ ∑ D ∈ U.powerset.filter fun D ↦ (#D : ℝ) ≤ β * #U, β ^ ((#D : ℝ) - β * #U) :=
        sum_le_sum fun D hD ↦ Real.one_le_rpow_of_pos_of_le_one_of_nonpos hβ₀ hβ₁
          (by linarith [(mem_filter.1 hD).2])
    _ ≤ ∑ D ∈ U.powerset, β ^ ((#D : ℝ) - β * #U) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = β ^ (-(β * #U)) * ∑ D ∈ U.powerset, β ^ #D := by
        rw [mul_sum]
        congr 1 with D
        rw [sub_eq_add_neg, Real.rpow_add hβ₀, Real.rpow_natCast, mul_comm]
    _ = β ^ (-(β * #U)) * (1 + β) ^ #U := by
        rw [add_comm, ← sum_pow_mul_eq_add_pow β 1 U]
        simp

/-- **(5.9).** For `β = 1 / (2⁷ r²)`, `β ^ (-β m) (1 + β) ^ m ≤ 2 ^ (3 m / (64 r))`. -/
lemma large_subsets_bound {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (1 / (2 ^ 7 * r ^ 2) : ℝ) ^ (-(1 / (2 ^ 7 * r ^ 2) * m : ℝ)) *
      (1 + 1 / (2 ^ 7 * r ^ 2) : ℝ) ^ m ≤ (2 : ℝ) ^ (3 * m / (64 * r) : ℝ) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  set c : ℝ := 2 ^ 7 * r ^ 2
  have hc : 0 < c := by positivity
  set x : ℝ := 1 / c * m
  have hx : 0 ≤ x := by positivity
  have hbase : 4 * c ≤ (2 : ℝ) ^ (2 * r + 7) := by
    have h' : (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * r - 2) := by
      exact_mod_cast sq_le_two_pow (by grind : 1 ≤ r)
    calc 4 * c = 2 ^ 9 * (r : ℝ) ^ 2 := by simp only [c]; ring
      _ ≤ 2 ^ 9 * 2 ^ (2 * r - 2) := by gcongr
      _ = 2 ^ (2 * r + 7) := by rw [← pow_add]; congr 1; grind
  calc (1 / c) ^ (-x) * (1 + 1 / c) ^ m
      ≤ c ^ x * ((4 : ℝ) ^ (1 / c)) ^ m := by
        rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow hc.le, inv_inv]
        gcongr
        exact one_add_le_four_rpow (by positivity)
    _ = (4 * c) ^ x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.mul_rpow (by norm_num) hc.le,
          mul_comm]
    _ ≤ ((2 : ℝ) ^ (2 * r + 7)) ^ x := Real.rpow_le_rpow (by positivity) hbase hx
    _ = (2 : ℝ) ^ ((2 * r + 7 : ℝ) * x) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_cast
    _ ≤ (2 : ℝ) ^ (3 * m / (64 * r) : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
        simp only [x, c]
        rw [(by ring : (2 * r + 7 : ℝ) * (1 / (2 ^ 7 * r ^ 2) * m) =
          (2 * r + 7) * m / (2 ^ 7 * r ^ 2)), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hm hr₀.le) (by linarith : (0 : ℝ) ≤ 4 * r - 7)]

/-- **(5.7).** For `q = 1 / (2¹³ r²)` and `x ≤ 2 m`, `(2 / q) ^ (8 q x) ≤ 2 ^ (m / (64 r))`. -/
lemma container_count_bound {r : ℕ} (hr : 2 ≤ r) {x m : ℝ} (hx : 0 ≤ x) (hxm : x ≤ 2 * m) :
    (2 / (1 / (2 ^ 13 * r ^ 2)) : ℝ) ^ (8 * (1 / (2 ^ 13 * r ^ 2)) * x) ≤
      (2 : ℝ) ^ (m / (64 * r)) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  have hbase : (2 / (1 / (2 ^ 13 * r ^ 2)) : ℝ) ≤ (2 : ℝ) ^ (8 * r) := by
    have h' : (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * r - 2) := by
      exact_mod_cast sq_le_two_pow (by grind : 1 ≤ r)
    calc (2 / (1 / (2 ^ 13 * r ^ 2)) : ℝ) = 2 ^ 14 * (r : ℝ) ^ 2 := by field_simp
      _ ≤ 2 ^ 14 * 2 ^ (2 * r - 2) := by gcongr
      _ = 2 ^ (2 * r + 12) := by rw [← pow_add]; congr 1; grind
      _ ≤ 2 ^ (8 * r) := pow_le_pow_right₀ (by norm_num) (by grind)
  calc (2 / (1 / (2 ^ 13 * r ^ 2)) : ℝ) ^ (8 * (1 / (2 ^ 13 * r ^ 2)) * x)
      ≤ ((2 : ℝ) ^ (8 * r)) ^ (8 * (1 / (2 ^ 13 * r ^ 2)) * x) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (2 : ℝ) ^ ((8 * r : ℝ) * (8 * (1 / (2 ^ 13 * r ^ 2)) * x)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_cast
    _ ≤ (2 : ℝ) ^ (m / (64 * r)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (8 * r : ℝ) * (8 * (1 / (2 ^ 13 * r ^ 2)) * x) = x / (128 * r) := by
          field_simp
          ring
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

/-- The factor `η = (t / 64) ^ 2 q ^ s / (2 ^ (2 s + 2) (t / 64) ^ s)` of Theorem 4.1 for
`t = 2⁹ r` and `q = 1 / (2¹³ r²)` satisfies `η 2^(18 s) r^(3 s) = 16 r²`. -/
lemma containerFactor_mul (s : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (2 ^ 9 * r / 64) ^ 2 * (1 / (2 ^ 13 * r ^ 2)) ^ s / (2 ^ (2 * s + 2) * (2 ^ 9 * r / 64) ^ s) *
      (2 ^ (18 * s) * r ^ (3 * s)) = 16 * r ^ 2 := by
  rw [(by ring : (2 ^ 9 * r) / 64 = 2 ^ 3 * r), one_div, inv_pow, mul_pow (2 ^ 3) r s,
    mul_pow (2 ^ 13) (r ^ 2) s, ← pow_mul 2 3 s, ← pow_mul 2 13 s, ← pow_mul r 2 s]
  field_simp
  ring

/-- The condition `p ≤ q / (16 t s²)` of Theorem 4.1 for `t = 2⁹ r` and `q = 1 / (2¹³ r²)`. -/
lemma p_le_div {k r s : ℕ} (hr : 2 ≤ r) (hs₀ : 1 ≤ s) (hsk : s ≤ k) :
    p k r ≤ 1 / (2 ^ 13 * r ^ 2) / (16 * (2 ^ 9 * r) * s ^ 2) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast hs₀
  have hk : (s : ℝ) ≤ k := by exact_mod_cast hsk
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hs₀' : (0 : ℝ) < s := by linarith
  have hk₀ : (0 : ℝ) < k := by linarith
  unfold p
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  have : (s : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by gcongr
  calc (2 : ℝ) ^ 13 * (r : ℝ) ^ 2 * (16 * (2 ^ 9 * (r : ℝ)) * (s : ℝ) ^ 2) =
        2 ^ 25 * (r : ℝ) ^ 3 * (2 * (s : ℝ) ^ 2) := by ring
    _ ≤ 2 ^ 25 * (r : ℝ) ^ 3 * ((r : ℝ) * (k : ℝ) ^ 2) := by gcongr
    _ = 2 ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 4 := by ring

/-- The arithmetic behind (5.8): `2 ^ (62 + 18 s) k ^ 6 r ^ (10 + 3 s) ≤ r ^ (300 k)` for `r ≥ 2`
and `s < k`. -/
lemma two_pow_mul_le_pow {k r s : ℕ} (hr : 2 ≤ r) (hsk : s < k) :
    2 ^ (62 + 18 * s) * k ^ 6 * r ^ (10 + 3 * s) ≤ r ^ (300 * k) := by
  have hk : k ≤ r ^ k := (Nat.lt_pow_self (by grind)).le
  calc 2 ^ (62 + 18 * s) * k ^ 6 * r ^ (10 + 3 * s)
      ≤ r ^ (62 + 18 * s) * (r ^ k) ^ 6 * r ^ (10 + 3 * s) := by gcongr
    _ = r ^ (72 + 21 * s + 6 * k) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    _ ≤ r ^ (300 * k) := Nat.pow_le_pow_right (by grind) (by grind)

/-- `2^(62 + 18 s) k⁶ r^(10 + 3 s) ≤ m` when `m ≥ r ^ (300 k)`, `r ≥ 2` and `s < k`. -/
lemma two_pow_mul_le_of_pow_le {k r s : ℕ} {m : ℝ} (hr : 2 ≤ r) (hsk : s < k)
    (hm : (r : ℝ) ^ (300 * k) ≤ m) : (2 : ℝ) ^ (62 + 18 * s) * k ^ 6 * r ^ (10 + 3 * s) ≤ m :=
  le_trans (by exact_mod_cast two_pow_mul_le_pow hr hsk) hm

/-- **(5.8)**, first term. With `p = p k r`, `R / 4 = p m / (2⁸ r)` and `η` as in
`containerFactor_mul`, `(1 + 1 / p) / (η R / 4) ≤ 1 / 8`. -/
lemma lift_term_left_le {k r s : ℕ} {m η : ℝ} (hr : 2 ≤ r) (hsk : s < k)
    (hη : η * (2 ^ (18 * s) * r ^ (3 * s)) = 16 * r ^ 2) (hm : (r : ℝ) ^ (300 * k) ≤ m) :
    (1 + 1 / p k r) * (1 / (η * (p k r * m / (2 ^ 8 * r)))) ≤ 1 / 8 := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast (by grind : 1 ≤ k)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by grind : 1 ≤ r)
  have hX := two_pow_mul_le_of_pow_le hr hsk hm
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hX
  have hη' : η = 16 * r ^ 2 / (2 ^ (18 * s) * r ^ (3 * s)) := by
    rw [eq_div_iff (by positivity), hη]
  unfold p
  rw [(by rw [hη']; field_simp; ring : η * (1 / (2 ^ 25 * k ^ 2 * r ^ 4) * m / (2 ^ 8 * r)) =
      m / (2 ^ 29 * 2 ^ (18 * s) * k ^ 2 * r ^ 3 * r ^ (3 * s))), one_div_one_div, one_div_div,
    ← mul_div_assoc, div_le_iff₀ hm₀]
  set K : ℝ := (k : ℝ)
  set T : ℝ := (r : ℝ)
  have hKT : (1 : ℝ) ≤ K ^ 2 * T ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk₁) (one_le_pow₀ hr₁)
  have hA : (1 : ℝ) ≤ 2 ^ 25 * K ^ 2 * T ^ 4 := by nlinarith
  calc (1 + 2 ^ 25 * K ^ 2 * T ^ 4) * (2 ^ 29 * 2 ^ (18 * s) * K ^ 2 * T ^ 3 * T ^ (3 * s))
      ≤ (2 * (2 ^ 25 * K ^ 2 * T ^ 4)) * (2 ^ 29 * 2 ^ (18 * s) * K ^ 2 * T ^ 3 * T ^ (3 * s)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 / 8 * (2 ^ 58 * 2 ^ (18 * s) * K ^ 4 * T ^ 7 * T ^ (3 * s)) := by ring
    _ ≤ 1 / 8 * ((2 ^ 58 * 2 ^ (18 * s) * K ^ 4 * T ^ 7 * T ^ (3 * s)) * (16 * (K ^ 2 * T ^ 3))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (by linarith))
          (by norm_num)
    _ = 1 / 8 * (2 ^ (62 + 18 * s) * K ^ 6 * T ^ (10 + 3 * s)) := by ring
    _ ≤ 1 / 8 * m := by gcongr

/-- **(5.8)**, second term. With `p = p k r` and `β = 1 / (2⁷ r²)`, `3 s² / (β m) / p² ≤ 1 / 8`. -/
lemma lift_term_right_le {k r s : ℕ} {m : ℝ} (hr : 2 ≤ r) (hsk : s < k)
    (hm : (r : ℝ) ^ (300 * k) ≤ m) : 3 * s ^ 2 / (1 / (2 ^ 7 * r ^ 2) * m) / p k r ^ 2 ≤ 1 / 8 := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (by grind : 0 < k)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by grind : 1 ≤ r)
  have hX := two_pow_mul_le_of_pow_le hr hsk hm
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hX
  have hsk' : (s : ℝ) ≤ k := by exact_mod_cast hsk.le
  have h2s : (1 : ℝ) ≤ 2 ^ (18 * s) * r ^ (3 * s) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hr₁)
  unfold p
  set K : ℝ := (k : ℝ)
  set T : ℝ := (r : ℝ)
  set S : ℝ := (s : ℝ)
  rw [(by field_simp :
      3 * S ^ 2 / (1 / (2 ^ 7 * T ^ 2) * m) / (1 / (2 ^ 25 * K ^ 2 * T ^ 4)) ^ 2 =
        3 * 2 ^ 57 * S ^ 2 * K ^ 4 * T ^ 10 / m), div_le_iff₀ hm₀]
  have hSK : S ^ 2 ≤ K ^ 2 := by gcongr
  have hD : 0 ≤ K ^ 6 * T ^ 10 := by positivity
  calc 3 * 2 ^ 57 * S ^ 2 * K ^ 4 * T ^ 10 = 3 * S ^ 2 * (2 ^ 57 * K ^ 4 * T ^ 10) := by ring
    _ ≤ 3 * K ^ 2 * (2 ^ 57 * K ^ 4 * T ^ 10) := by gcongr
    _ ≤ 1 / 8 * (2 ^ 62 * K ^ 6 * T ^ 10 * (2 ^ (18 * s) * T ^ (3 * s))) := by nlinarith
    _ = 1 / 8 * (2 ^ (62 + 18 * s) * K ^ 6 * T ^ (10 + 3 * s)) := by ring
    _ ≤ 1 / 8 * m := by gcongr

/-- **(5.8).** With `p = p k r`, `β = 1 / (2⁷ r²)`, `R / 4 = p m / (2⁸ r)` and `η` as in
`containerFactor_mul`, both terms of the bound on `Λ_p(ν⁺)` are at most `1 / 8`. -/
lemma lift_terms_le {k r s : ℕ} {m η : ℝ} (hr : 2 ≤ r) (hsk : s < k)
    (hη : η * (2 ^ (18 * s) * r ^ (3 * s)) = 16 * r ^ 2) (hm : (r : ℝ) ^ (300 * k) ≤ m) :
    (1 + 1 / p k r) * (1 / (η * (p k r * m / (2 ^ 8 * r)))) ≤ 1 / 8 ∧
      3 * s ^ 2 / (1 / (2 ^ 7 * r ^ 2) * m) / p k r ^ 2 ≤ 1 / 8 :=
  ⟨lift_term_left_le hr hsk hη hm, lift_term_right_le hr hsk hm⟩

/-- `m / d - 1 ≤ ⌊m / d⌋` for natural numbers. -/
lemma sub_one_le_natCast_div (m d : ℕ) (hd : 0 < d) : (m : ℝ) / d - 1 ≤ ((m / d : ℕ) : ℝ) := by
  have : (m : ℝ) < (m / d : ℕ) * d + d := by exact_mod_cast Nat.lt_div_mul_add (a := m) hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']
  nlinarith

end InducedRamsey

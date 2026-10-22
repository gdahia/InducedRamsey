/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The arithmetic of the proof of the key lemma

Inequalities between the parameters of Section 6 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, for `r ≥ 2` colours, `δ = r ^ (-50)` and
a set of `N ≥ r ^ 96` vertices. The exponent `θ = N² / (2⁷ r⁸⁵)` bounds the exponents of all the
failure probabilities from below.
-/

@[expose] public section

open Real

namespace InducedRamsey

variable {x N : ℝ}

/-- `2 r ≤ ∑ s i` when every `s i` is at least `2`. -/
lemma two_mul_le_sum {r : ℕ} {s : Fin r → ℕ} (hs : ∀ i, 2 ≤ s i) : 2 * r ≤ ∑ i, s i := by
  simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hs i

/-- `r ^ (300 k + 50) ≤ N` when `N ≥ r ^ (300 (k + t))` and `t ≥ 1`. -/
lemma pow_mul_add_fifty_le {r k t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hN : (r : ℝ) ^ (300 * (k + t)) ≤ N) : (r : ℝ) ^ (300 * k + 50) ≤ N :=
  (pow_le_pow_right₀ (by exact_mod_cast hr) (by grind)).trans hN

/-- `r ^ (300 k) ≤ δ N` when `N ≥ r ^ (300 k + 50)`. -/
lemma pow_mul_le_δ_mul {r k : ℕ} (hr : 1 ≤ r) (hN : (r : ℝ) ^ (300 * k + 50) ≤ N) :
    (r : ℝ) ^ (300 * k) ≤ δ r * N := by
  have : (0 : ℝ) < r := by exact_mod_cast hr
  unfold δ
  rwa [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]

/-- `k ≤ r ^ (300 k)` for `r ≥ 2`. -/
lemma natCast_le_pow_mul {r : ℕ} (hr : 2 ≤ r) (k : ℕ) : (k : ℝ) ≤ (r : ℝ) ^ (300 * k) := by
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  calc (k : ℝ) ≤ 2 ^ k := by exact_mod_cast k.lt_two_pow_self.le
    _ ≤ (r : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hx k
    _ ≤ (r : ℝ) ^ (300 * k) := pow_le_pow_right₀ (by linarith) (by grind)

/-- `2¹¹ ≤ N / r⁸⁵` for `r ≥ 2` and `N ≥ r ^ 96`. -/
lemma two_pow_le_div_pow (hx : 2 ≤ x) (hN : x ^ 96 ≤ N) : 2 ^ 11 ≤ N / x ^ 85 := by
  rw [le_div_iff₀ (by positivity)]
  calc (2 : ℝ) ^ 11 * x ^ 85 ≤ x ^ 11 * x ^ 85 := by gcongr
    _ = x ^ 96 := by ring
    _ ≤ N := hN

/-- `1 + 5 N + 17 δ² N² ≤ N² / (2⁷ r⁸⁵)` for `r ≥ 2` and `N ≥ r ^ 96`, where `δ = r ^ (-50)`. -/
lemma add_le_sq_div (hx : 2 ≤ x) (hN : x ^ 96 ≤ N) :
    1 + 5 * N + 17 * ((1 / x ^ 50) ^ 2 * N ^ 2) ≤ N ^ 2 / (2 ^ 7 * x ^ 85) := by
  have hm := two_pow_le_div_pow hx hN
  have hN1 : 1 ≤ N := (one_le_pow₀ (by linarith)).trans hN
  have hNm : 0 ≤ N * (N / x ^ 85) := mul_nonneg (by linarith) (by linarith)
  rw [(by field_simp : N ^ 2 / (2 ^ 7 * x ^ 85) = N * (N / x ^ 85) / 2 ^ 7),
    (by field_simp : 17 * ((1 / x ^ 50) ^ 2 * N ^ 2) = 17 * (N * (N / x ^ 85)) / x ^ 15)]
  nlinarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 17 * (N * (N / x ^ 85)))
    (by positivity) (pow_le_pow_left₀ (by norm_num) hx 15)]

/-- `64 r ≤ δ N` for `r ≥ 2`, `k ≥ 1` and `N ≥ r ^ (300 k + 50)`. -/
lemma sixtyFour_mul_le_δ_mul {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hN : (r : ℝ) ^ (300 * k + 50) ≤ N) : 64 * (r : ℝ) ≤ δ r * N := by
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  unfold δ
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos (by linarith) _)]
  calc 64 * (r : ℝ) * (r : ℝ) ^ 50 = 2 ^ 6 * (r : ℝ) ^ 51 := by ring
    _ ≤ (r : ℝ) ^ 6 * (r : ℝ) ^ 51 := by gcongr
    _ = (r : ℝ) ^ 57 := by ring
    _ ≤ (r : ℝ) ^ (300 * k + 50) := pow_le_pow_right₀ (by linarith) (by grind)
    _ ≤ N := hN

/-- `16 δ N ≤ N / r ^ 33` for `r ≥ 2` and `N ≥ 0`. -/
lemma sixteen_mul_δ_mul_le_div {r : ℕ} (hr : 2 ≤ r) (hN : 0 ≤ N) :
    16 * (δ r * N) ≤ N / (r : ℝ) ^ 33 := by
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hx0 : (0 : ℝ) < r := by linarith
  unfold δ
  rw [one_div, inv_mul_eq_div, mul_div_assoc', div_le_div_iff₀ (pow_pos hx0 _) (pow_pos hx0 _)]
  calc 16 * N * (r : ℝ) ^ 33 = 16 * (N * (r : ℝ) ^ 33) := by ring
    _ ≤ (r : ℝ) ^ 17 * (N * (r : ℝ) ^ 33) := mul_le_mul_of_nonneg_right
        ((by norm_num : (16 : ℝ) ≤ 2 ^ 17).trans (pow_le_pow_left₀ (by norm_num) hx 17))
        (mul_nonneg hN (pow_pos hx0 _).le)
    _ = N * (r : ℝ) ^ 50 := by ring

/-- `#U #A / (32 r) ≥ N² / (2⁷ r⁸⁵)` when `#U ≥ δ N`, `#A ≥ #S / (4r)` and `#S ≥ N / r ^ 33`. -/
lemma sq_div_le_mul_div {u a S : ℝ} (hx : 2 ≤ x) (hN : 0 ≤ N) (hu : 1 / x ^ 50 * N ≤ u)
    (ha : S / (4 * x) ≤ a) (hS : N / x ^ 33 ≤ S) :
    N ^ 2 / (2 ^ 7 * x ^ 85) ≤ u * a / (32 * x) := by
  have hx0 : 0 < x := by linarith
  have ha' : N / x ^ 33 / (4 * x) ≤ a := le_trans (by gcongr) ha
  rw [le_div_iff₀ (by positivity)]
  calc N ^ 2 / (2 ^ 7 * x ^ 85) * (32 * x) = (1 / x ^ 50 * N) * (N / x ^ 33 / (4 * x)) := by
        field_simp
        ring
    _ ≤ u * a := mul_le_mul hu ha' (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hu)

/-- `#U #A / 10 ≥ N² / (2⁷ r⁸⁵)` when `#U ≥ δ N`, `#A ≥ #S / 2` and `#S ≥ N / r ^ 33`. -/
lemma sq_div_le_mul_div_ten {u a S : ℝ} (hx : 2 ≤ x) (hN : 0 ≤ N) (hu : 1 / x ^ 50 * N ≤ u)
    (ha : S / 2 ≤ a) (hS : N / x ^ 33 ≤ S) :
    N ^ 2 / (2 ^ 7 * x ^ 85) ≤ u * a / 10 := by
  have hx0 : 0 < x := by linarith
  have ha' : N / x ^ 33 / 2 ≤ a := le_trans (by gcongr) ha
  have hu0 : 0 ≤ u := (by positivity : (0 : ℝ) ≤ _).trans hu
  have h2 : (1 : ℝ) ≤ x ^ 2 := one_le_pow₀ (by linarith)
  calc N ^ 2 / (2 ^ 7 * x ^ 85) ≤ N ^ 2 / (20 * x ^ 83) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        calc (20 : ℝ) * x ^ 83 ≤ 2 ^ 7 * x ^ 83 * x ^ 2 := by nlinarith [pow_pos hx0 83]
          _ = 2 ^ 7 * x ^ 85 := by ring
    _ = (1 / x ^ 50 * N) * (N / x ^ 33 / 2) / 10 := by
        field_simp
        ring
    _ ≤ u * a / 10 := by gcongr

end InducedRamsey

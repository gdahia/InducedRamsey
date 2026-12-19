/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.LinearCombination

/-!
# Janson witnesses with small vertex degrees

Lemma 5.3 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, proved in its Appendix C.

The paper minimizes `D(μ) = ∑ v, d_μ(v) ^ 2` over a compact set of witnesses. The proof below uses
the step of that argument instead. Let `N = β * V(H).ncard`. If `D(μ) > 2 * s ^ 2 * R / N`, moving
`μ` towards a witness supported on the vertices of small degree multiplies `D` by at most
`1 - 1 / (2 * N)`. Iterating this step finitely many times gives a witness with
`D(μ) ≤ 2 * s ^ 2 * R / N`.

## Main statements

* `Hypergraph.exists_isJanson_witness_sum_sq_weightedDegree_le`: if an `s`-uniform hypergraph stays
  `(p, R)`-Janson after deleting any `β * V(H).ncard` vertices, then some witnessing measure `μ` has
  `∑ v, d_μ(v) ^ 2 ≤ 3 * s ^ 2 * e(μ) ^ 2 / (β * V(H).ncard)`.
-/

public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {s : ℕ} {p R β N : ℝ} {μ μ' : Set α → ℝ} {W : Set α}

/-! ### Witnesses of mass `√R` -/

/-- `μ` is a witness of mass `√R` for the `(p, R)`-Janson property of `H`. -/
private def IsWitness (H : Hypergraph α) (p R : ℝ) (μ : Set α → ℝ) : Prop :=
  0 ≤ μ ∧ H.mass μ = √R ∧ H.lambda p μ < 1

/-- If `H[W]` is `(p, R)`-Janson, then `H` has a witness with degree zero outside `W`. -/
private lemma exists_isWitness_of_isJanson_induce (hV : V(H).Finite) (hW : W ⊆ V(H)) (hR : 0 < R)
    (h : (H.induce W).IsJanson p R) :
    ∃ μ, H.IsWitness p R μ ∧ ∀ v ∉ W, H.weightedDegree μ {v} = 0 := by
  obtain ⟨ν, hν, hmass, hlt⟩ := h.exists_mass_eq (hV.subset hW) hR (Real.sqrt_pos.2 hR)
  have hE : E(H.induce W) ⊆ E(H) := fun _ ⟨he, _⟩ ↦ he
  refine ⟨E(H.induce W).indicator ν, ⟨Set.indicator_nonneg fun e _ ↦ hν e, ?_, ?_⟩, ?_⟩
  · rw [mass_indicator hE, hmass]
  · rw [lambda_indicator hW hE, ← mul_lt_iff_lt_one_right hR]
    rwa [Real.sq_sqrt hR.le] at hlt
  · intro v hv
    rw [weightedDegree_indicator hE, weightedDegree_eq_zero_of_not_subset (by simpa using hv)]

private lemma sum_sq_weightedDegree_le (hV : V(H).Finite) (hH : H.IsUniform s) (hμ : 0 ≤ μ) :
    ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ (s * H.mass μ) ^ 2 := by
  rw [← sum_weightedDegree_singleton hV hH, finsum_mem_eq_finite_toFinset_sum _ hV,
    finsum_mem_eq_finite_toFinset_sum _ hV]
  exact sum_sq_le_sq_sum_of_nonneg fun v _ ↦ weightedDegree_nonneg hμ _

/-- A witness of mass `√R` has `∑ v, d_μ(v) ^ 2 ≤ s ^ 2 * R`. -/
private lemma IsWitness.sum_sq_weightedDegree_le (hμ : H.IsWitness p R μ) (hV : V(H).Finite)
    (hH : H.IsUniform s) (hR : 0 ≤ R) :
    ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ s ^ 2 * R := by
  obtain ⟨hμ, hm, -⟩ := hμ
  have := Hypergraph.sum_sq_weightedDegree_le hV hH hμ
  rwa [hm, mul_pow, Real.sq_sqrt hR] at this

/-- A convex combination of witnesses is a witness. -/
private lemma IsWitness.mul_add_mul (hμ : H.IsWitness p R μ) (hμ' : H.IsWitness p R μ')
    (hV : V(H).Finite) (hp : 0 < p) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    H.IsWitness p R fun e ↦ (1 - τ) * μ e + τ * μ' e := by
  obtain ⟨hμ, hm, hl⟩ := hμ
  obtain ⟨hμ', hm', hl'⟩ := hμ'
  refine ⟨fun e ↦ add_nonneg (mul_nonneg (sub_nonneg.2 hτ₁) (hμ e)) (mul_nonneg hτ₀.le (hμ' e)),
    ?_, ?_⟩
  · rw [mass_mul_add_mul hV, hm, hm']
    ring
  · grw [lambda_convex_le hV hp hτ₀.le hτ₁]
    nlinarith [mul_le_mul_of_nonneg_left hl.le (sub_nonneg.2 hτ₁)]

/-! ### The vertices of small degree -/

/-- If some vertex degree is nonzero, the uniformity is positive. -/
private lemma natCast_pos_of_sum_sq_weightedDegree_pos (hV : V(H).Finite) (hH : H.IsUniform s)
    (hμ : 0 ≤ μ) (hD : 0 < ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2) : 0 < (s : ℝ) := by
  have := hD.trans_le (sum_sq_weightedDegree_le hV hH hμ)
  exact (Nat.cast_nonneg s).lt_of_ne' (left_ne_zero_of_mul (ne_zero_pow two_ne_zero this.ne'))

/-- **Markov's inequality** for the vertex degrees. -/
private lemma card_filter_weightedDegree_mul_le (hV : V(H).Finite) (hH : H.IsUniform s)
    (hμ : 0 ≤ μ) (a : ℝ) :
    #{v ∈ hV.toFinset | ¬ H.weightedDegree μ {v} ≤ a} * a ≤ s * H.mass μ := by
  rw [← sum_weightedDegree_singleton hV hH, finsum_mem_eq_finite_toFinset_sum _ hV, ← nsmul_eq_mul]
  grw [card_nsmul_le_sum _ (fun v ↦ H.weightedDegree μ {v}) a
    fun v hv ↦ (not_le.1 (mem_filter.1 hv).2).le]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ ↦ weightedDegree_nonneg hμ _

/-- All but at most `N` vertices have degree at most `s * e(μ) / N`. -/
private lemma ncard_sub_le_ncard_weightedDegree_le (hV : V(H).Finite) (hH : H.IsUniform s)
    (hμ : 0 ≤ μ) (hN : 0 < N) (hs : 0 < (s : ℝ)) (hm : 0 < H.mass μ) :
    V(H).ncard - N ≤ {v ∈ V(H) | H.weightedDegree μ {v} ≤ s * H.mass μ / N}.ncard := by
  classical
  have hbad := card_filter_weightedDegree_mul_le hV hH hμ (s * H.mass μ / N)
  rw [← mul_div_assoc, div_le_iff₀ hN, mul_comm _ N] at hbad
  have hbad := le_of_mul_le_mul_right hbad (mul_pos hs hm)
  have hsplit := card_filter_add_card_filter_not (s := hV.toFinset)
    fun v ↦ H.weightedDegree μ {v} ≤ s * H.mass μ / N
  rw [← Set.ncard_eq_toFinset_card _ hV, ← Set.ncard_coe_finset (filter _ _)] at hsplit
  simp only [coe_filter, Set.Finite.mem_toFinset] at hsplit
  rw [← hsplit]
  push_cast
  linarith

/-- If `μ'` has degree zero at every vertex where `μ` has degree larger than `a`, then
`∑ v, d_μ(v) * d_μ'(v) ≤ a * (s * e(μ'))`. -/
private lemma sum_weightedDegree_mul_le (hV : V(H).Finite) (hH : H.IsUniform s) (hμ' : 0 ≤ μ')
    {a : ℝ} (hzero : ∀ v, a < H.weightedDegree μ {v} → H.weightedDegree μ' {v} = 0) :
    ∑ v ∈ hV.toFinset, H.weightedDegree μ {v} * H.weightedDegree μ' {v} ≤
      a * (s * H.mass μ') := by
  rw [← sum_weightedDegree_singleton hV hH, finsum_mem_eq_finite_toFinset_sum _ hV, mul_sum]
  apply sum_le_sum
  intro v _
  rcases le_or_gt (H.weightedDegree μ {v}) a with hva | hva
  · exact mul_le_mul_of_nonneg_right hva (weightedDegree_nonneg hμ' _)
  · simp [hzero v hva]

/-- For every witness `μ` there is a witness `μ'` supported on the vertices where `μ` has small
degree, so that `∑ v, d_μ(v) * d_μ'(v) ≤ s ^ 2 * R / N`. -/
private lemma IsWitness.exists_sum_weightedDegree_mul_le (hμ : H.IsWitness p R μ)
    (hV : V(H).Finite) (hH : H.IsUniform s) (hs : 0 < (s : ℝ)) (hR : 0 < R) (hN : 0 < N)
    (h : ∀ W ⊆ V(H), V(H).ncard - N ≤ W.ncard → (H.induce W).IsJanson p R) :
    ∃ μ', H.IsWitness p R μ' ∧
      ∑ v ∈ hV.toFinset, H.weightedDegree μ {v} * H.weightedDegree μ' {v} ≤ s ^ 2 * R / N := by
  obtain ⟨hμ, hm, -⟩ := hμ
  obtain ⟨μ', hw, hzero⟩ := exists_isWitness_of_isJanson_induce hV (Set.sep_subset _ _) hR
    (h _ (Set.sep_subset _ _)
      (ncard_sub_le_ncard_weightedDegree_le hV hH hμ hN hs (hm ▸ Real.sqrt_pos.2 hR)))
  refine ⟨μ', hw, ?_⟩
  obtain ⟨hμ', hm', -⟩ := hw
  refine (sum_weightedDegree_mul_le hV hH hμ' fun v hv ↦
    hzero v fun ⟨_, hvW⟩ ↦ hvW.not_gt hv).trans_eq ?_
  rw [hm, hm']
  linear_combination (s ^ 2 / N : ℝ) * Real.sq_sqrt hR.le

/-! ### The step and its iteration -/

/-- The expansion of `∑ v, d(v) ^ 2` for the combination `a * μ + b * μ'`. -/
private lemma sum_sq_weightedDegree_mul_add_mul (hV : V(H).Finite) (a b : ℝ) :
    ∑ᶠ v ∈ V(H), H.weightedDegree (fun e ↦ a * μ e + b * μ' e) {v} ^ 2 =
      a ^ 2 * ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 +
        2 * a * b * ∑ v ∈ hV.toFinset, H.weightedDegree μ {v} * H.weightedDegree μ' {v} +
        b ^ 2 * ∑ᶠ v ∈ V(H), H.weightedDegree μ' {v} ^ 2 := by
  simp only [finsum_mem_eq_finite_toFinset_sum _ hV, mul_sum, ← sum_add_distrib,
    weightedDegree_mul_add_mul hV]
  congr 1 with v
  ring

/-- The arithmetic of the step: if `P ≤ τ * K`, `D' ≤ K` and `2 * τ * K < D`, then
`(1 - τ) ^ 2 * D + 2 * (1 - τ) * τ * P + τ ^ 2 * D' ≤ (1 - τ / 2) * D`. -/
private lemma sq_mul_add_mul_add_sq_mul_le {τ K D P D' : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hP : P ≤ τ * K) (hD' : D' ≤ K) (hD : 2 * τ * K < D) :
    (1 - τ) ^ 2 * D + 2 * (1 - τ) * τ * P + τ ^ 2 * D' ≤ (1 - τ / 2) * D := by
  nlinarith [mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg zero_le_two hτ₀)
    (sub_nonneg.2 hτ₁)), mul_le_mul_of_nonneg_left hD' (sq_nonneg τ),
    mul_le_mul_of_nonneg_left hD.le (mul_nonneg hτ₀ (sub_nonneg.2 hτ₁)),
    mul_le_mul_of_nonneg_left hD.le hτ₀]

/-- The step of the proof of Lemma 5.3: if `D(μ) > 2 * s ^ 2 * R / N`, then moving `μ` by `1 / N`
towards a witness supported on the vertices of degree at most `s * √R / N` multiplies
`D(μ) = ∑ v, d_μ(v) ^ 2` by at most `1 - 1 / (2 * N)`. -/
private lemma IsWitness.exists_sum_sq_weightedDegree_le_mul (hμ : H.IsWitness p R μ)
    (hV : V(H).Finite) (hH : H.IsUniform s) (hp : 0 < p) (hR : 0 < R) (hN : 1 ≤ N)
    (h : ∀ W ⊆ V(H), V(H).ncard - N ≤ W.ncard → (H.induce W).IsJanson p R)
    (hD : 2 * s ^ 2 * R / N < ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2) :
    ∃ μ', H.IsWitness p R μ' ∧ ∑ᶠ v ∈ V(H), H.weightedDegree μ' {v} ^ 2 ≤
      (1 - 1 / (2 * N)) * ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 := by
  have hN₀ : 0 < N := by linarith
  have hs := natCast_pos_of_sum_sq_weightedDegree_pos hV hH hμ.1 (lt_of_le_of_lt (by positivity) hD)
  obtain ⟨μ', hμ', hle⟩ := hμ.exists_sum_weightedDegree_mul_le hV hH hs hR hN₀ h
  have hτ₁ : 1 / N ≤ 1 := by rwa [div_le_one hN₀]
  refine ⟨_, hμ.mul_add_mul hμ' hV hp (by positivity) hτ₁, ?_⟩
  rw [sum_sq_weightedDegree_mul_add_mul hV, (by ring : 1 / (2 * N) = 1 / N / 2)]
  exact sq_mul_add_mul_add_sq_mul_le (K := s ^ 2 * R) (by positivity) hτ₁ (hle.trans_eq (by ring))
    (hμ'.sum_sq_weightedDegree_le hV hH hR.le) (lt_of_eq_of_lt (by ring) hD)

/-- Iterating the step: for every `t` there is a witness with `D(μ) ≤ 2 * s ^ 2 * R / N` or
`D(μ) ≤ (1 - 1 / (2 * N)) ^ t * D(μ₀)`. -/
private lemma IsWitness.exists_sum_sq_weightedDegree_le_pow {μ₀ : Set α → ℝ}
    (hμ₀ : H.IsWitness p R μ₀) (hV : V(H).Finite) (hH : H.IsUniform s) (hp : 0 < p) (hR : 0 < R)
    (hN : 1 ≤ N) (h : ∀ W ⊆ V(H), V(H).ncard - N ≤ W.ncard → (H.induce W).IsJanson p R) (t : ℕ) :
    ∃ μ, H.IsWitness p R μ ∧
      (∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ 2 * s ^ 2 * R / N ∨
        ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤
          (1 - 1 / (2 * N)) ^ t * ∑ᶠ v ∈ V(H), H.weightedDegree μ₀ {v} ^ 2) := by
  induction t with
  | zero => exact ⟨μ₀, hμ₀, .inr (by simp)⟩
  | succ t ih =>
    obtain ⟨μ, hμ, hD⟩ := ih
    by_cases hle : ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ 2 * s ^ 2 * R / N
    · exact ⟨μ, hμ, .inl hle⟩
    obtain ⟨μ', hμ', hD'⟩ := hμ.exists_sum_sq_weightedDegree_le_mul hV hH hp hR hN h (not_le.1 hle)
    have : 0 ≤ 1 - 1 / (2 * N) := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith))
    refine ⟨μ', hμ', .inr ?_⟩
    grw [hD', hD.resolve_left hle, pow_succ, mul_comm _ (1 - _), mul_assoc]

/-- For `N ≥ 1`, some witness of mass `√R` has `D(μ) ≤ 2 * s ^ 2 * R / N`. -/
private lemma IsWitness.exists_sum_sq_weightedDegree_le {μ₀ : Set α → ℝ}
    (hμ₀ : H.IsWitness p R μ₀) (hV : V(H).Finite) (hH : H.IsUniform s) (hp : 0 < p) (hR : 0 < R)
    (hN : 1 ≤ N) (h : ∀ W ⊆ V(H), V(H).ncard - N ≤ W.ncard → (H.induce W).IsJanson p R) :
    ∃ μ, H.IsWitness p R μ ∧
      ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ 2 * s ^ 2 * R / N := by
  have hpos : 0 < 1 / (2 * N) := by positivity
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 2 / N)
    (by linarith : 1 - 1 / (2 * N) < 1)
  obtain ⟨μ, hμ, hD⟩ := hμ₀.exists_sum_sq_weightedDegree_le_pow hV hH hp hR hN h t
  refine ⟨μ, hμ, ?_⟩
  obtain hD | hD := hD
  · exact hD
  have : 0 ≤ ∑ᶠ v ∈ V(H), H.weightedDegree μ₀ {v} ^ 2 :=
    finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ sq_nonneg _
  grw [hD, ht, hμ₀.sum_sq_weightedDegree_le hV hH hR.le]
  exact le_of_eq (by ring)

/-- **Lemma 5.3.** Let `H` be an `s`-uniform hypergraph on a finite vertex set such that `H[W]` is
`(p, R)`-Janson for every `W ⊆ V(H)` with `(1 - β) * V(H).ncard ≤ W.ncard`. There is a measure `μ`
with `e(μ) = √R`, `R * Λ_p(μ) < e(μ) ^ 2` and
`∑ v, d_μ(v) ^ 2 ≤ 3 * s ^ 2 * e(μ) ^ 2 / (β * V(H).ncard)`. -/
lemma exists_isJanson_witness_sum_sq_weightedDegree_le (hV : V(H).Finite) (hH : H.IsUniform s)
    (hp : 0 < p) (hR : 0 < R) (hβ : 0 < β)
    (h : ∀ W ⊆ V(H), (1 - β) * V(H).ncard ≤ W.ncard → (H.induce W).IsJanson p R) :
    ∃ μ : Set α → ℝ, 0 ≤ μ ∧ H.mass μ = √R ∧ R * H.lambda p μ < H.mass μ ^ 2 ∧
      ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤
        3 * s ^ 2 * H.mass μ ^ 2 / (β * V(H).ncard) := by
  suffices ∃ μ, H.IsWitness p R μ ∧
      ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ 3 * s ^ 2 * R / (β * V(H).ncard) by
    obtain ⟨μ, ⟨hμ, hm, hl⟩, hD⟩ := this
    have hsq : H.mass μ ^ 2 = R := by rw [hm, Real.sq_sqrt hR.le]
    refine ⟨μ, hμ, hm, ?_, by rwa [hsq]⟩
    rw [hsq]
    exact mul_lt_of_lt_one_right hR hl
  have hn : (0 : ℝ) ≤ V(H).ncard := Nat.cast_nonneg _
  obtain ⟨μ₀, hμ₀, -⟩ := exists_isWitness_of_isJanson_induce hV subset_rfl hR
    (h _ subset_rfl (by nlinarith))
  rcases lt_or_ge (β * V(H).ncard) 1 with hsmall | hbig
  · refine ⟨μ₀, hμ₀, ?_⟩
    rcases hn.eq_or_lt with h0 | h0
    · simp [(Set.ncard_eq_zero hV).1 (by exact_mod_cast h0.symm)]
    · rw [le_div_iff₀ (mul_pos hβ h0)]
      grw [hμ₀.sum_sq_weightedDegree_le hV hH hR.le, hsmall]
      nlinarith [(by positivity : 0 ≤ s ^ 2 * R)]
  · obtain ⟨μ, hμ, hD⟩ := hμ₀.exists_sum_sq_weightedDegree_le hV hH hp hR hbig
      fun W hW hWcard ↦ h W hW (by linarith)
    refine ⟨μ, hμ, ?_⟩
    grw [hD]
    gcongr
    norm_num

end Hypergraph

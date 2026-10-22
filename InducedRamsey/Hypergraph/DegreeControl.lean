/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Janson witnesses with small vertex degrees

Lemma 5.3 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, proved in its Appendix C. If an
`s`-uniform hypergraph on `n` vertices stays `(p, R)`-Janson after deleting any `β n` vertices,
then some witnessing measure `μ` has `∑_v d_μ(v) ^ 2 ≤ 3 s² e(μ) ^ 2 / (β n)`.

The paper minimises `D(μ) = ∑_v d_μ(v) ^ 2` over a compact set of witnesses. We use the step of
that argument instead: if `D(μ) > 2 s² R / (β n)`, moving `μ` towards a witness supported on the
vertices of small degree multiplies `D` by at most `1 - 1 / (2 β n)`
(`exists_witness_sum_sq_weightedDegree_le_mul`). Iterating this step finitely many times gives a
witness with `D(μ) ≤ 2 s² R / (β n)`.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {s : ℕ} {p R β : ℝ} {μ μ' : Set α → ℝ} {W : Set α}

/-- A witness for `H[W]` gives a witness for `H` of mass `√R`, with degree zero outside `W`. -/
lemma exists_witness_of_isJanson_induce (hV : V(H).Finite) (hW : W ⊆ V(H)) (hR : 0 < R)
    (h : (H.induce W).IsJanson p R) :
    ∃ μ : Set α → ℝ, 0 ≤ μ ∧ H.mass μ = √R ∧ H.lambda p μ < 1 ∧
      ∀ v ∉ W, H.weightedDegree μ {v} = 0 := by
  obtain ⟨ν, hν, hmass, hlt⟩ := h.exists_mass_eq (hV.subset hW) hR (Real.sqrt_pos.2 hR)
  have hE : E(H.induce W) ⊆ E(H) := fun _ he ↦ he.1
  refine ⟨E(H.induce W).indicator ν, Set.indicator_nonneg fun e _ ↦ hν e, ?_, ?_, ?_⟩
  · rw [mass_indicator hE, hmass]
  · rw [lambda_indicator hW hE, ← mul_lt_iff_lt_one_right hR]
    rwa [Real.sq_sqrt hR.le] at hlt
  · intro v hv
    rw [weightedDegree_indicator hE, weightedDegree_eq_zero_of_not_subset (by simpa using hv)]

lemma sum_sq_weightedDegree_le (hV : V(H).Finite) (hH : H.IsUniform s) (hμ : 0 ≤ μ) :
    ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ (s * H.mass μ) ^ 2 := by
  rw [← sum_weightedDegree_singleton hV hH, finsum_mem_eq_finite_toFinset_sum _ hV,
    finsum_mem_eq_finite_toFinset_sum _ hV]
  exact sum_sq_le_sq_sum_of_nonneg fun v _ ↦ weightedDegree_nonneg hμ _

/-- A witness of mass `√R` has `∑_v d_μ(v) ^ 2 ≤ s² R`. -/
lemma sum_sq_weightedDegree_le_of_mass_eq (hV : V(H).Finite) (hH : H.IsUniform s) (hR : 0 ≤ R)
    (hμ : 0 ≤ μ) (hm : H.mass μ = √R) : ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ s ^ 2 * R := by
  have := sum_sq_weightedDegree_le hV hH hμ
  rwa [hm, mul_pow, Real.sq_sqrt hR] at this

/-- If some vertex degree is nonzero, the uniformity is positive. -/
lemma natCast_pos_of_sum_sq_weightedDegree_pos (hV : V(H).Finite) (hH : H.IsUniform s)
    (hμ : 0 ≤ μ) (hD : 0 < ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2) : 0 < (s : ℝ) := by
  have := sum_sq_weightedDegree_le hV hH hμ
  rcases (Nat.cast_nonneg (α := ℝ) s).eq_or_lt with h0 | h0
  · rw [← h0] at this
    simp at this
    linarith
  · exact h0

/-- Fewer than `N` vertices have degree larger than `s e(μ) / N`. -/
lemma ncard_sub_le_card_filter_weightedDegree_le (hV : V(H).Finite) (hH : H.IsUniform s)
    (hμ : 0 ≤ μ) {N : ℝ} (hN : 0 < N) (hs : 0 < (s : ℝ)) (hm : 0 < H.mass μ) :
    (V(H).ncard : ℝ) - N ≤
      #(hV.toFinset.filter fun v ↦ H.weightedDegree μ {v} ≤ s * H.mass μ / N) := by
  classical
  set a := s * H.mass μ / N
  have hbad : (#(hV.toFinset.filter fun v ↦ ¬ H.weightedDegree μ {v} ≤ a) : ℝ) * a ≤
      s * H.mass μ := by
    rw [← sum_weightedDegree_singleton hV hH, finsum_mem_eq_finite_toFinset_sum _ hV,
      ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun v ↦ H.weightedDegree μ {v}) a
      fun v hv ↦ (not_le.1 (mem_filter.1 hv).2).le).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun v _ _ ↦ weightedDegree_nonneg hμ _
  have hbadN : (#(hV.toFinset.filter fun v ↦ ¬ H.weightedDegree μ {v} ≤ a) : ℝ) ≤ N := by
    rw [← mul_div_assoc, div_le_iff₀ hN] at hbad
    nlinarith [mul_pos hs hm]
  have hsplit : (#(hV.toFinset.filter fun v ↦ H.weightedDegree μ {v} ≤ a) : ℝ) +
      #(hV.toFinset.filter fun v ↦ ¬ H.weightedDegree μ {v} ≤ a) = V(H).ncard := by
    exact_mod_cast (card_filter_add_card_filter_not _).trans
      (Set.ncard_eq_toFinset_card _ hV).symm
  linarith

/-- If `μ'` has degree zero at every vertex where `μ` has degree larger than `a`, then
`∑_v d_μ(v) d_μ'(v) ≤ a s e(μ')`. -/
lemma sum_weightedDegree_mul_le (hV : V(H).Finite) (hH : H.IsUniform s) (hμ' : 0 ≤ μ') {a : ℝ}
    (hzero : ∀ v, a < H.weightedDegree μ {v} → H.weightedDegree μ' {v} = 0) :
    ∑ v ∈ hV.toFinset, H.weightedDegree μ {v} * H.weightedDegree μ' {v} ≤
      a * (s * H.mass μ') := by
  rw [← sum_weightedDegree_singleton hV hH, finsum_mem_eq_finite_toFinset_sum _ hV, mul_sum]
  apply sum_le_sum
  intro v _
  rcases le_or_gt (H.weightedDegree μ {v}) a with hva | hva
  · exact mul_le_mul_of_nonneg_right hva (weightedDegree_nonneg hμ' _)
  · simp [hzero v hva]

/-- The expansion of `∑_v d(v) ^ 2` for the combination `a μ + b μ'`. -/
lemma sum_sq_weightedDegree_mul_add_mul (hV : V(H).Finite) (a b : ℝ) :
    ∑ᶠ v ∈ V(H), H.weightedDegree (fun e ↦ a * μ e + b * μ' e) {v} ^ 2 =
      a ^ 2 * ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 +
        2 * a * b * ∑ v ∈ hV.toFinset, H.weightedDegree μ {v} * H.weightedDegree μ' {v} +
        b ^ 2 * ∑ᶠ v ∈ V(H), H.weightedDegree μ' {v} ^ 2 := by
  simp only [finsum_mem_eq_finite_toFinset_sum _ hV, mul_sum, ← sum_add_distrib,
    weightedDegree_mul_add_mul hV]
  congr 1 with v
  ring

/-- The arithmetic of the step: if `P ≤ τ K`, `D' ≤ K` and `2 τ K < D`, then
`(1 - τ)² D + 2 (1 - τ) τ P + τ² D' ≤ (1 - τ / 2) D`. -/
lemma sq_mul_add_mul_add_sq_mul_le {τ K D P D' : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hP : P ≤ τ * K) (hD' : D' ≤ K) (hD : 2 * τ * K < D) :
    (1 - τ) ^ 2 * D + 2 * (1 - τ) * τ * P + τ ^ 2 * D' ≤ (1 - τ / 2) * D := by
  nlinarith [mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg zero_le_two hτ₀)
    (sub_nonneg.2 hτ₁)), mul_le_mul_of_nonneg_left hD' (sq_nonneg τ),
    mul_le_mul_of_nonneg_left hD.le (mul_nonneg hτ₀ (sub_nonneg.2 hτ₁)),
    mul_le_mul_of_nonneg_left hD.le hτ₀]

/-- The step of the proof of Lemma 5.3: if `D(μ) > 2 s² R / (β n)`, then moving `μ` by `1 / (β n)`
towards a witness supported on the vertices of degree at most `s √R / (β n)` multiplies
`D(μ) = ∑_v d_μ(v) ^ 2` by at most `1 - 1 / (2 β n)`. -/
lemma exists_witness_sum_sq_weightedDegree_le_mul (hV : V(H).Finite) (hH : H.IsUniform s)
    (hR : 0 < R) (hβn : 1 ≤ β * V(H).ncard)
    (h : ∀ W ⊆ V(H), (1 - β) * V(H).ncard ≤ W.ncard → (H.induce W).IsJanson p R)
    (hp : 0 < p) (hμ : 0 ≤ μ) (hmass : H.mass μ = √R) (hlam : H.lambda p μ < 1)
    (hD : 2 * s ^ 2 * R / (β * V(H).ncard) < ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2) :
    ∃ μ' : Set α → ℝ, 0 ≤ μ' ∧ H.mass μ' = √R ∧ H.lambda p μ' < 1 ∧
      ∑ᶠ v ∈ V(H), H.weightedDegree μ' {v} ^ 2 ≤
        (1 - 1 / (2 * (β * V(H).ncard))) * ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 := by
  classical
  set N := β * V(H).ncard with hN
  have hN₀ : 0 < N := by linarith
  have hsqrt := Real.sqrt_pos.2 hR
  have hs := natCast_pos_of_sum_sq_weightedDegree_pos hV hH hμ
    ((div_nonneg (mul_nonneg (by positivity) hR.le) hN₀.le).trans_lt hD)
  set WF := hV.toFinset.filter fun v ↦ H.weightedDegree μ {v} ≤ s * H.mass μ / N
  have hWV : (WF : Set α) ⊆ V(H) := fun v hv ↦ by
    simpa [WF] using (mem_filter.1 (mem_coe.1 hv)).1
  have hcard : (1 - β) * V(H).ncard ≤ (WF : Set α).ncard := by
    rw [Set.ncard_coe_finset]
    linarith [ncard_sub_le_card_filter_weightedDegree_le hV hH hμ hN₀ hs (hmass ▸ hsqrt)]
  obtain ⟨μ', hμ', hmass', hlam', hzero⟩ :=
    exists_witness_of_isJanson_induce hV hWV hR (h _ hWV hcard)
  set τ := 1 / N with hτ
  have hτ₀ : 0 < τ := by positivity
  have hτ₁ : τ ≤ 1 := by rwa [hτ, div_le_one hN₀]
  refine ⟨fun e ↦ (1 - τ) * μ e + τ * μ' e,
    fun e ↦ add_nonneg (mul_nonneg (by linarith) (hμ e)) (mul_nonneg hτ₀.le (hμ' e)), ?_, ?_, ?_⟩
  · rw [mass_mul_add_mul hV, hmass, hmass']
    ring
  · refine (lambda_convex_le hV hp hτ₀.le hτ₁).trans_lt ?_
    nlinarith [mul_le_mul_of_nonneg_left hlam.le (sub_nonneg.2 hτ₁)]
  rw [sum_sq_weightedDegree_mul_add_mul hV, (by ring : 1 / (2 * N) = τ / 2)]
  refine sq_mul_add_mul_add_sq_mul_le (K := s ^ 2 * R) hτ₀.le hτ₁ ?_
    (sum_sq_weightedDegree_le_of_mass_eq hV hH hR.le hμ' hmass') ?_
  · refine (sum_weightedDegree_mul_le hV hH hμ' fun v hv ↦
      hzero v fun hvW ↦ (mem_filter.1 (mem_coe.1 hvW)).2.not_gt hv).trans_eq ?_
    rw [hmass, hmass', hτ]
    linear_combination (s ^ 2 / N : ℝ) * Real.sq_sqrt hR.le
  · rw [show 2 * τ * (s ^ 2 * R) = 2 * s ^ 2 * R / N by rw [hτ]; ring]
    exact hD

/-- Iterating the step: for every `t` there is a witness with
`D(μ) ≤ 2 s² R / (β n)` or `D(μ) ≤ (1 - 1 / (2 β n)) ^ t D(μ₀)`. -/
lemma exists_witness_sum_sq_weightedDegree_le_pow (hV : V(H).Finite) (hH : H.IsUniform s)
    (hR : 0 < R) (hβn : 1 ≤ β * V(H).ncard)
    (h : ∀ W ⊆ V(H), (1 - β) * V(H).ncard ≤ W.ncard → (H.induce W).IsJanson p R)
    (hp : 0 < p) {μ₀ : Set α → ℝ} (hμ₀ : 0 ≤ μ₀) (hm₀ : H.mass μ₀ = √R)
    (hl₀ : H.lambda p μ₀ < 1) (t : ℕ) :
    ∃ μ : Set α → ℝ, 0 ≤ μ ∧ H.mass μ = √R ∧ H.lambda p μ < 1 ∧
      (∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ 2 * s ^ 2 * R / (β * V(H).ncard) ∨
        ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤
          (1 - 1 / (2 * (β * V(H).ncard))) ^ t * ∑ᶠ v ∈ V(H), H.weightedDegree μ₀ {v} ^ 2) := by
  induction t with
  | zero => exact ⟨μ₀, hμ₀, hm₀, hl₀, .inr (by simp)⟩
  | succ t ih =>
    obtain ⟨μ, hμ, hm, hl, hD⟩ := ih
    by_cases hle : ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ 2 * s ^ 2 * R / (β * V(H).ncard)
    · exact ⟨μ, hμ, hm, hl, .inl hle⟩
    obtain ⟨μ', hμ', hm', hl', hD'⟩ := exists_witness_sum_sq_weightedDegree_le_mul hV hH hR
      hβn h hp hμ hm hl (not_le.1 hle)
    refine ⟨μ', hμ', hm', hl', .inr ?_⟩
    rw [pow_succ, mul_comm _ (1 - _), mul_assoc]
    exact hD'.trans (mul_le_mul_of_nonneg_left (hD.resolve_left hle) (by
      have : 1 / (2 * (β * V(H).ncard)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith))

/-- For `β n ≥ 1`, some witness of mass `√R` has `D(μ) ≤ 2 s² R / (β n)`. -/
lemma exists_witness_sum_sq_weightedDegree_le_of_one_le (hV : V(H).Finite)
    (hH : H.IsUniform s) (hR : 0 < R) (hβn : 1 ≤ β * V(H).ncard)
    (h : ∀ W ⊆ V(H), (1 - β) * V(H).ncard ≤ W.ncard → (H.induce W).IsJanson p R)
    (hp : 0 < p) {μ₀ : Set α → ℝ} (hμ₀ : 0 ≤ μ₀) (hm₀ : H.mass μ₀ = √R)
    (hl₀ : H.lambda p μ₀ < 1) :
    ∃ μ : Set α → ℝ, 0 ≤ μ ∧ H.mass μ = √R ∧ H.lambda p μ < 1 ∧
      ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ 2 * s ^ 2 * R / (β * V(H).ncard) := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 2 / (β * V(H).ncard))
    (by linarith [div_pos one_pos (by linarith : (0 : ℝ) < 2 * (β * V(H).ncard))] :
      1 - 1 / (2 * (β * V(H).ncard)) < 1)
  obtain ⟨μ, hμ, hm, hl, hD⟩ := exists_witness_sum_sq_weightedDegree_le_pow hV hH hR hβn h hp
    hμ₀ hm₀ hl₀ t
  refine ⟨μ, hμ, hm, hl, hD.elim id fun hD ↦ hD.trans ?_⟩
  calc (1 - 1 / (2 * (β * V(H).ncard))) ^ t * ∑ᶠ v ∈ V(H), H.weightedDegree μ₀ {v} ^ 2
      ≤ 2 / (β * V(H).ncard) * (s ^ 2 * R) := by
        gcongr
        · exact finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ sq_nonneg _
        · exact sum_sq_weightedDegree_le_of_mass_eq hV hH hR.le hμ₀ hm₀
    _ = 2 * s ^ 2 * R / (β * V(H).ncard) := by ring

/-- **Lemma 5.3.** Let `H` be an `s`-uniform hypergraph on a finite vertex set such that `H[W]` is
`(p, R)`-Janson for every `W ⊆ V(H)` with `|W| ≥ (1 - β) |V(H)|`. There is a measure `μ` with
`e(μ) = √R`, `R Λ_p(μ) < e(μ) ^ 2` and `∑_v d_μ(v) ^ 2 ≤ 3 s² e(μ) ^ 2 / (β |V(H)|)`. -/
lemma exists_isJanson_witness_sum_sq_weightedDegree_le (hV : V(H).Finite) (hH : H.IsUniform s)
    (hp : 0 < p) (hR : 0 < R) (hβ : 0 < β)
    (h : ∀ W ⊆ V(H), (1 - β) * V(H).ncard ≤ W.ncard → (H.induce W).IsJanson p R) :
    ∃ μ : Set α → ℝ, 0 ≤ μ ∧ H.mass μ = √R ∧ R * H.lambda p μ < H.mass μ ^ 2 ∧
      ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤
        3 * s ^ 2 * H.mass μ ^ 2 / (β * V(H).ncard) := by
  have hsq : √R ^ 2 = R := Real.sq_sqrt hR.le
  suffices ∃ μ : Set α → ℝ, 0 ≤ μ ∧ H.mass μ = √R ∧ H.lambda p μ < 1 ∧
      ∑ᶠ v ∈ V(H), H.weightedDegree μ {v} ^ 2 ≤ 3 * s ^ 2 * R / (β * V(H).ncard) by
    obtain ⟨μ, hμ, hm, hl, hD⟩ := this
    exact ⟨μ, hμ, hm, by rw [hm, hsq]; nlinarith, by rwa [hm, hsq]⟩
  obtain ⟨μ₀, hμ₀, hm₀, hl₀, -⟩ := exists_witness_of_isJanson_induce hV subset_rfl hR
    (h _ subset_rfl (by nlinarith [Nat.cast_nonneg (α := ℝ) V(H).ncard]))
  have hsR : 0 ≤ (s : ℝ) ^ 2 * R := by positivity
  rcases lt_or_ge (β * V(H).ncard) 1 with hsmall | hbig
  · refine ⟨μ₀, hμ₀, hm₀, hl₀, ?_⟩
    rcases (Nat.cast_nonneg (α := ℝ) V(H).ncard).eq_or_lt with h0 | h0
    · simp [(Set.ncard_eq_zero hV).1 (by exact_mod_cast h0.symm)]
    · have hβn := mul_pos hβ h0
      rw [le_div_iff₀ hβn]
      nlinarith [mul_le_mul_of_nonneg_right
        (sum_sq_weightedDegree_le_of_mass_eq hV hH hR.le hμ₀ hm₀) hβn.le]
  obtain ⟨μ, hμ, hm, hl, hD⟩ :=
    exists_witness_sum_sq_weightedDegree_le_of_one_le hV hH hR hbig h hp hμ₀ hm₀ hl₀
  refine ⟨μ, hμ, hm, hl, hD.trans ?_⟩
  gcongr
  linarith

end Hypergraph

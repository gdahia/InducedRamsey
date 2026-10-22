/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.KeyLemma.Events
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-!
# Changing to another bad event

Lemma 6.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*: `𝓑(H) ⊆ 𝓑'(H)`. If `G[W]` has a
colouring whose colour classes have no `(p, p |W|)`-Janson copies of `H i`, then some large set
`S ⊆ W` and some colouring have no `(p, p δ |W| / (2¹⁰ r))`-Janson copies of `H i` in `S`.

The proof is a double count, `Hypergraph.isJanson_induce_of_forall_isJanson_induce`: summing
witnesses for many sets `S`, each containing few given sets `L` of two or more vertices, gives a
witness for `W`. By the Cauchy–Schwarz inequality, the degrees of the sum satisfy
`d(L) ^ 2 ≤ M ∑_S d_S(L) ^ 2` (`Hypergraph.sq_weightedDegree_sum_indicator_le`).
-/

@[expose] public section

open Finset SimpleGraph
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {W : Finset α} {𝒱 : Finset (Finset α)}
  {ν : Finset α → Set α → ℝ} {M p : ℝ}

lemma edgeSet_induce_mono {S T : Set α} (h : S ⊆ T) : E(H.induce S) ⊆ E(H.induce T) :=
  fun _ he ↦ ⟨he.1, he.2.trans h⟩

/-- The mass of the sum of the measures `ν S`, each restricted to the edges of `H[S]`, is the sum
of their masses. -/
lemma mass_sum_indicator (h𝒱W : ∀ S ∈ 𝒱, S ⊆ W) :
    (H.induce W).mass (fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e) =
      ∑ S ∈ 𝒱, (H.induce S).mass (ν S) := by
  rw [mass_sum W.finite_toSet]
  exact sum_congr rfl fun S hS ↦ mass_indicator (edgeSet_induce_mono (coe_subset.2 (h𝒱W S hS)))

/-- A measure on `H[S]` gives degree `0` to the sets that are not contained in `S`. -/
lemma weightedDegree_indicator_induce_eq_zero {S : Finset α} (hSW : S ⊆ W) {L : Set α}
    (hL : ¬ L ⊆ S) (μ : Set α → ℝ) :
    (H.induce W).weightedDegree (E(H.induce S).indicator μ) L = 0 := by
  rw [weightedDegree_indicator (edgeSet_induce_mono (coe_subset.2 hSW))]
  exact weightedDegree_eq_zero_of_not_subset hL

open scoped Classical in
/-- **Cauchy–Schwarz** for one set `L`: if `L` lies in at most `M` members of `𝒱`, the degree of
`L` in the sum of the measures `ν S` satisfies `d(L) ^ 2 ≤ M ∑_S d_S(L) ^ 2`. -/
lemma sq_weightedDegree_sum_indicator_le (h𝒱W : ∀ S ∈ 𝒱, S ⊆ W) (hM₀ : 0 ≤ M) {L : Set α}
    (hM : (#(𝒱.filter fun S : Finset α ↦ L ⊆ (S : Set α)) : ℝ) ≤ M) :
    (H.induce W).weightedDegree (fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e) L ^ 2 ≤
      M * ∑ S ∈ 𝒱, (H.induce W).weightedDegree (E(H.induce S).indicator (ν S)) L ^ 2 := by
  rw [weightedDegree_sum W.finite_toSet, ← sum_filter_of_ne fun S hS hne ↦
    by_contra fun hLS ↦ hne (weightedDegree_indicator_induce_eq_zero (h𝒱W S hS) hLS _)]
  exact (sq_sum_le_card_mul_sum_sq ..).trans (mul_le_mul hM
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) hM₀)

open scoped Classical in
/-- If every set `L ⊆ W` with `|L| ≥ 2` lies in at most `M` members of `𝒱`, then `Λ_p` of the sum
of the measures `ν S` is at most `M ∑_S Λ_p(ν S)`. -/
lemma lambda_sum_indicator_le (h𝒱W : ∀ S ∈ 𝒱, S ⊆ W) (hM₀ : 0 ≤ M)
    (hM : ∀ L : Set α, L ⊆ W → 2 ≤ L.ncard →
      (#(𝒱.filter fun S : Finset α ↦ L ⊆ (S : Set α)) : ℝ) ≤ M) (hp : 0 < p) :
    (H.induce W).lambda p (fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e) ≤
      M * ∑ S ∈ 𝒱, (H.induce S).lambda p (ν S) := by
  rw [lambda_eq_sum W.finite_toSet]
  calc ∑ L ∈ (finite_setOf_two_le_ncard W.finite_toSet).toFinset,
        (H.induce W).weightedDegree (fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e) L ^ 2 /
          p ^ L.ncard
      ≤ ∑ L ∈ (finite_setOf_two_le_ncard W.finite_toSet).toFinset, M * ∑ S ∈ 𝒱,
          (H.induce W).weightedDegree (E(H.induce S).indicator (ν S)) L ^ 2 / p ^ L.ncard := by
        apply sum_le_sum
        intro L hL
        obtain ⟨hLW, hL2⟩ := (finite_setOf_two_le_ncard W.finite_toSet).mem_toFinset.1 hL
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (sq_weightedDegree_sum_indicator_le h𝒱W hM₀
          (hM L hLW hL2)) (inv_nonneg.2 (pow_nonneg hp.le _))
    _ = M * ∑ S ∈ 𝒱, (H.induce S).lambda p (ν S) := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl ?_
        intro S hS
        rw [← lambda_indicator (H := H.induce W) (coe_subset.2 (h𝒱W S hS))
          (edgeSet_induce_mono (coe_subset.2 (h𝒱W S hS))), lambda_eq_sum W.finite_toSet]

/-- If `R₀ Λ_p(ν S) < 1` for every `S` in the nonempty family `𝒱`, then
`R₀ ∑_S Λ_p(ν S) < |𝒱|`. -/
lemma mul_sum_lambda_lt (h𝒱 : 𝒱.Nonempty) {R₀ : ℝ}
    (hlt : ∀ S ∈ 𝒱, R₀ * (H.induce S).lambda p (ν S) < 1) :
    R₀ * ∑ S ∈ 𝒱, (H.induce S).lambda p (ν S) < #𝒱 := by
  rw [mul_sum, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact sum_lt_sum_of_nonempty h𝒱 hlt

open scoped Classical in
/-- Let `𝒱` be a nonempty family of subsets of `W` such that each set `L ⊆ W` with `|L| ≥ 2` lies
in at most `M` members of `𝒱`. If `H[S]` is `(p, R₀)`-Janson for every `S ∈ 𝒱` and
`R M < R₀ |𝒱|`, then `H[W]` is `(p, R)`-Janson. -/
lemma isJanson_induce_of_forall_isJanson_induce (h𝒱W : ∀ S ∈ 𝒱, S ⊆ W) (h𝒱 : 𝒱.Nonempty)
    {R₀ R : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ L : Set α, L ⊆ W → 2 ≤ L.ncard →
      (#(𝒱.filter fun S : Finset α ↦ L ⊆ (S : Set α)) : ℝ) ≤ M)
    (hp : 0 < p) (hR₀ : 0 < R₀) (hR : 0 < R) (hJ : ∀ S ∈ 𝒱, (H.induce S).IsJanson p R₀)
    (hcount : R * M < R₀ * #𝒱) : (H.induce W).IsJanson p R := by
  choose! ν hν hmass hlt using fun S hS ↦ (hJ S hS).exists_mass_eq S.finite_toSet hR₀ one_pos
  have hΛ := mul_sum_lambda_lt (H := H) (ν := ν) (p := p) h𝒱 fun S hS ↦ by simpa using hlt S hS
  have hΛ₀ : 0 ≤ ∑ S ∈ 𝒱, (H.induce S).lambda p (ν S) := sum_nonneg fun _ _ ↦ lambda_nonneg hp
  have hcard : (0 : ℝ) < #𝒱 := by exact_mod_cast h𝒱.card_pos
  refine .inr ⟨fun e ↦ ∑ S ∈ 𝒱, E(H.induce S).indicator (ν S) e,
    fun e ↦ sum_nonneg fun S hS ↦ Set.indicator_nonneg (fun e _ ↦ hν S hS e) e, ?_⟩
  rw [mass_sum_indicator h𝒱W, sum_congr rfl hmass, sum_const, nsmul_one]
  nlinarith [mul_le_mul_of_nonneg_left (lambda_sum_indicator_le (H := H) (ν := ν) h𝒱W hM₀ hM hp)
    hR.le,
    mul_le_mul_of_nonneg_right hcount.le hΛ₀, mul_lt_mul_of_pos_left hΛ hcard]

end Hypergraph

namespace InducedRamsey

variable {V : Type*}

/-- `(N - 2).choose (a - 2) N (N - 1) = N.choose a a (a - 1)` for `2 ≤ a ≤ N`. -/
lemma choose_sub_two_mul (N a : ℕ) (ha : 2 ≤ a) :
    (N - 2).choose (a - 2) * (N * (N - 1)) = N.choose a * (a * (a - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by grind⟩
  rcases lt_or_ge N 2 with hN | hN
  · interval_cases N <;> simp [Nat.choose_eq_zero_of_lt]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by grind⟩
  simp only [Nat.add_sub_cancel]
  rw [(by grind : n + 2 - 1 = n + 1), (by grind : j + 2 - 1 = j + 1)]
  calc n.choose j * ((n + 2) * (n + 1)) = (n + 2) * ((n + 1) * n.choose j) := by ring
    _ = (n + 2) * ((n + 1).choose (j + 1) * (j + 1)) := by rw [Nat.add_one_mul_choose_eq n j]
    _ = ((n + 1 + 1) * (n + 1).choose (j + 1)) * (j + 1) := by ring
    _ = (n + 2).choose (j + 2) * ((j + 2) * (j + 1)) := by
        rw [Nat.add_one_mul_choose_eq (n + 1) (j + 1)]
        ring

/-- `(N - 2).choose (a - 2) ≤ N.choose a (a / N) ^ 2` for `2 ≤ a ≤ N`. -/
lemma choose_sub_two_le_mul_sq {N a : ℕ} (ha : 2 ≤ a) (haN : a ≤ N) :
    ((N - 2).choose (a - 2) : ℝ) ≤ N.choose a * ((a : ℝ) / N) ^ 2 := by
  have hid : ((N - 2).choose (a - 2) : ℝ) * (N * (N - 1)) = N.choose a * (a * (a - 1)) := by
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) (choose_sub_two_mul N a ha)
    push_cast [Nat.cast_sub (by grind : 1 ≤ N), Nat.cast_sub (by grind : 1 ≤ a)] at this
    linarith
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have haN' : (a : ℝ) ≤ N := by exact_mod_cast haN
  have hch : (0 : ℝ) ≤ N.choose a := Nat.cast_nonneg _
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (mul_nonneg hch (by linarith : (0 : ℝ) ≤ a))
    (by linarith : (0 : ℝ) ≤ N - a), Nat.cast_nonneg (α := ℝ) ((N - 2).choose (a - 2))]

open scoped Classical in
/-- At most `(|W| - 2).choose (a - 2)` sets `S ⊆ W` with `a` elements contain two given distinct
vertices. -/
lemma card_filter_mem_mem_le [DecidableEq V] {W : Finset V} {a : ℕ} {x y : V} (hx : x ∈ W)
    (hy : y ∈ W) (hxy : x ≠ y) :
    #((W.powersetCard a).filter fun S ↦ x ∈ S ∧ y ∈ S) ≤ (#W - 2).choose (a - 2) := by
  have hyW : y ∈ W.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  rw [(by rw [card_erase_of_mem hyW, card_erase_of_mem hx]; grind :
    #W - 2 = #((W.erase x).erase y)), ← card_powersetCard]
  refine card_le_card_of_injOn (fun S ↦ (S.erase x).erase y) ?_ ?_
  · intro S hS
    obtain ⟨hS, hxS, hyS⟩ := mem_filter.1 (mem_coe.1 hS)
    obtain ⟨hSW, hSa⟩ := mem_powersetCard.1 hS
    refine mem_coe.2 (mem_powersetCard.2 ⟨erase_subset_erase _ (erase_subset_erase _ hSW), ?_⟩)
    rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hyS⟩), card_erase_of_mem hxS]
    grind
  · intro S hS S' hS' h
    obtain ⟨-, hxS, hyS⟩ := mem_filter.1 (mem_coe.1 hS)
    obtain ⟨-, hxS', hyS'⟩ := mem_filter.1 (mem_coe.1 hS')
    rw [← insert_erase hxS, ← insert_erase (mem_erase.2 ⟨hxy.symm, hyS⟩), ← insert_erase hxS',
      ← insert_erase (mem_erase.2 ⟨hxy.symm, hyS'⟩)]
    exact congrArg (fun T ↦ insert x (insert y T)) h

open scoped Classical in
/-- At most `N.choose a (a / N) ^ 2` sets `S ⊆ W` with `a` elements contain a given set `L` with
at least two elements, where `N = |W|`. -/
lemma card_filter_powersetCard_le {W : Finset V} {a : ℕ} (haW : a ≤ #W) {L : Set V}
    (hLW : L ⊆ W) (hL : 2 ≤ L.ncard) :
    (#((W.powersetCard a).filter fun S : Finset V ↦ L ⊆ (S : Set V)) : ℝ) ≤
      (#W).choose a * ((a : ℝ) / #W) ^ 2 := by
  classical
  rcases lt_or_ge a 2 with ha | ha
  · rw [filter_eq_empty_iff.2 fun S hS hLS ↦ absurd (hL.trans ((Set.ncard_le_ncard hLS
      S.finite_toSet).trans_eq (Set.ncard_coe_finset S))) (by grind [(mem_powersetCard.1 hS).2]),
      card_empty, Nat.cast_zero]
    positivity
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (W.finite_toSet.subset hLW)).1 hL
  refine (Nat.cast_le.2 ((card_le_card ?_).trans
    (card_filter_mem_mem_le (hLW hx) (hLW hy) hxy))).trans (choose_sub_two_le_mul_sq ha haW)
  intro S hS
  obtain ⟨hS, hLS⟩ := mem_filter.1 hS
  exact mem_filter.2 ⟨hS, mem_coe.1 (hLS hx), mem_coe.1 (hLS hy)⟩

/-- `(2 / r ^ 33) ^ 2 < δ / (2¹⁰ r²)`, the numerical condition behind Lemma 6.2. -/
lemma two_div_pow_sq_lt {r : ℕ} (hr : 2 ≤ r) :
    (2 / (r : ℝ) ^ 33) ^ 2 < δ r / (2 ^ 10 * (r : ℝ) ^ 2) := by
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h14 : (2 : ℝ) ^ 14 ≤ (r : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hx 14
  unfold δ
  rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity), ← pow_mul]
  calc (2 : ℝ) ^ 2 * ((r : ℝ) ^ 50 * (2 ^ 10 * (r : ℝ) ^ 2)) = 2 ^ 12 * (r : ℝ) ^ 52 := by ring
    _ < 2 ^ 14 * (r : ℝ) ^ 52 := by gcongr <;> norm_num
    _ ≤ (r : ℝ) ^ 14 * (r : ℝ) ^ 52 := by gcongr
    _ = 1 * (r : ℝ) ^ (33 * 2) := by ring

/-- `⌈N / x⌉ / N ≤ 2 / x` for `1 ≤ x ≤ N`. -/
lemma natCeil_div_div_le {x : ℝ} {N : ℕ} (hx : 1 ≤ x) (hxN : x ≤ N) :
    (⌈(N : ℝ) / x⌉₊ : ℝ) / N ≤ 2 / x := by
  have hN1 : (1 : ℝ) ≤ N / x := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have := Nat.ceil_lt_add_one (by linarith : 0 ≤ (N : ℝ) / x)
  have : (⌈(N : ℝ) / x⌉₊ : ℝ) * x ≤ 2 * (N / x) * x := by gcongr; linarith
  rwa [mul_assoc, div_mul_cancel₀ _ (by linarith)] at this

/-- Some colour `i` is chosen for at least a `1 / r` fraction of `𝒮`. -/
lemma exists_le_card_filter_eq {r : ℕ} (hr : 1 ≤ r) {β : Type*} (𝒮 : Finset β) (j : β → Fin r) :
    ∃ i, (#𝒮 : ℝ) / r ≤ #(𝒮.filter (j · = i)) := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, by grind⟩⟩
  obtain ⟨i, -, hi⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := 𝒮) (t := univ)
    (f := j) (fun _ _ ↦ mem_univ _) univ_nonempty (b := (#𝒮 : ℝ) / r)
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)])
  exact ⟨i, hi⟩

/-- If `G[W]` is not in `𝓑'(H)` through `(S, c)`, and `S ⊆ W` is large, then some colour class of
`c` has `(p, p δ |W| / (2¹⁰ r))`-Janson copies of `H j` in `S`. -/
lemma exists_isJanson_of_not_isBadPair {r k : ℕ} {s : Fin r → ℕ}
    {H : ∀ i, SimpleGraph (Fin (s i))} {G : SimpleGraph V} {W S : Finset V} {c : Sym2 V → Fin r}
    (h : ¬ IsBadPair r k H G W S c) (hSW : S ⊆ W) (hS : (#W : ℝ) / r ^ 33 ≤ #S) :
    ∃ j, ((inducedCopies (H j) (G.colourClass c j) G).induce S).IsJanson (p k r)
      (p k r * δ r * #W / (2 ^ 10 * r)) := by
  unfold IsBadPair at h
  push Not at h
  exact h hSW hS

/-- **Lemma 6.2.** If `G[W] ∈ 𝓑(H)` and `|W| ≥ r ^ 33`, then `G[W] ∈ 𝓑'(H)`: some pair `(S, c)`
satisfies `InducedRamsey.IsBadPair`. -/
lemma exists_isBadPair {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) {s : Fin r → ℕ}
    {H : ∀ i, SimpleGraph (Fin (s i))} {G : SimpleGraph V} {W : Finset V}
    (hW : (r : ℝ) ^ 33 ≤ #W) (hG : IsBad r k H G W) : ∃ S c, IsBadPair r k H G W S c := by
  classical
  obtain ⟨c, hc⟩ := hG
  by_contra hno
  push Not at hno
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrW : (r : ℝ) ≤ #W := (le_self_pow₀ (by linarith) (by norm_num)).trans hW
  set a := ⌈(#W : ℝ) / (r : ℝ) ^ 33⌉₊
  have haW : a ≤ #W := Nat.ceil_le.2 (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith)))
  have : Nonempty (Fin r) := ⟨⟨0, by grind⟩⟩
  choose! j hj using fun S (hS : S ∈ W.powersetCard a) ↦ exists_isJanson_of_not_isBadPair
    (hno S c) (mem_powersetCard.1 hS).1 (by rw [(mem_powersetCard.1 hS).2]; exact Nat.le_ceil _)
  obtain ⟨i, hi⟩ := exists_le_card_filter_eq (by grind) (W.powersetCard a) j
  rw [card_powersetCard] at hi
  have hch : (0 : ℝ) < (#W).choose a := Nat.cast_pos.2 (Nat.choose_pos haW)
  have hp := p_pos hk (by grind : 1 ≤ r)
  have hδ := δ_pos (by grind : 1 ≤ r)
  have hsq : ((a : ℝ) / #W) ^ 2 < δ r / (2 ^ 10 * (r : ℝ) ^ 2) :=
    (pow_le_pow_left₀ (by positivity) (natCeil_div_div_le (one_le_pow₀ (by linarith)) hW)
      2).trans_lt (two_div_pow_sq_lt hr)
  refine hc i (Hypergraph.isJanson_induce_of_forall_isJanson_induce
    (𝒱 := (W.powersetCard a).filter (j · = i)) (M := (#W).choose a * ((a : ℝ) / #W) ^ 2)
    (R₀ := p k r * δ r * #W / (2 ^ 10 * r))
    (fun S hS ↦ (mem_powersetCard.1 (mem_filter.1 hS).1).1)
    (card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hi))) (by positivity) ?_ hp
    (div_pos (mul_pos (mul_pos hp hδ) (by linarith)) (by positivity))
    (mul_pos hp (by linarith)) (fun S hS ↦ (mem_filter.1 hS).2 ▸ hj S (mem_filter.1 hS).1) ?_)
  · intro L hLW hL
    refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (card_filter_powersetCard_le haW hLW hL)
    intro S hS
    exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hS).1).1, (mem_filter.1 hS).2⟩
  · calc p k r * #W * ((#W).choose a * ((a : ℝ) / #W) ^ 2)
        < p k r * #W * ((#W).choose a * (δ r / (2 ^ 10 * (r : ℝ) ^ 2))) := by
          have : (0 : ℝ) < #W := by linarith
          gcongr
      _ = p k r * δ r * #W / (2 ^ 10 * r) * ((#W).choose a / r) := by field_simp
      _ ≤ p k r * δ r * #W / (2 ^ 10 * r) * #((W.powersetCard a).filter (j · = i)) := by
          have : (0 : ℝ) < #W := by linarith
          gcongr

end InducedRamsey

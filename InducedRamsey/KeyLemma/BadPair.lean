/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.KeyLemma.Events
import InducedRamsey.Hypergraph.Averaging
import InducedRamsey.Pigeonhole
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Changing to another bad event

Lemma 6.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*: `𝓑(H) ⊆ 𝓑'(H)`. If some coloring of `G[W]`
has no color class with `(p, p * #W)`-Janson copies of `H i`, then, for the same coloring, some
large set `S ⊆ W` has no `(p, p * δ * #W / (2 ^ 10 * r))`-Janson copies of `H i`.

The proof is a double count. If every set `S ⊆ W` with `⌈#W / r ^ 33⌉` elements had Janson copies in
some color, then one color `i` would work for a `1 / r` fraction of these sets, and
`Hypergraph.isJanson_induce_of_forall_isJanson_induce` would give Janson copies of `H i` in `W`.

## Main statements

* `InducedRamsey.exists_isBadPair`: Lemma 6.2.
-/

public section

open Finset SimpleGraph
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} {W : Finset V} {r k a : ℕ}

/-! ### Sets of a given size that contain a given set -/

/-- `(N - 2).choose (a - 2) ≤ N.choose a * (a / N) ^ 2` for `2 ≤ a ≤ N`. -/
private lemma choose_sub_two_le_mul_sq {N a : ℕ} (ha : 2 ≤ a) (haN : a ≤ N) :
    (N - 2).choose (a - 2) ≤ N.choose a * ((a : ℝ) / N) ^ 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul (n := N) ha)
  push_cast [Nat.cast_choose_two] at h
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have haN' : (a : ℝ) ≤ N := by exact_mod_cast haN
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ N.choose a * a) (sub_nonneg.2 haN'),
    (by positivity : (0 : ℝ) ≤ (N - 2).choose (a - 2))]

open scoped Classical in
/-- At most `(#W - 2).choose (a - 2)` sets `S ⊆ W` with `a` elements contain two given distinct
vertices. -/
private lemma card_filter_mem_mem_le {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    #{S ∈ W.powersetCard a | x ∈ S ∧ y ∈ S} ≤ (#W - 2).choose (a - 2) := by
  have h : {S ∈ W.powersetCard a | x ∈ S ∧ y ∈ S} ⊆
      (((W.erase x).erase y).powersetCard (a - 2)).image fun T ↦ insert x (insert y T) := by
    intro S hS
    obtain ⟨hS, hxS, hyS⟩ := mem_filter.1 hS
    obtain ⟨hSW, rfl⟩ := mem_powersetCard.1 hS
    refine mem_image.2 ⟨(S.erase x).erase y, mem_powersetCard.2 ⟨by grind, ?_⟩, by grind⟩
    rw [card_erase_of_mem (by grind), card_erase_of_mem hxS, Nat.sub_sub]
  grw [h, card_image_le]
  rw [card_powersetCard, card_erase_of_mem (by grind), card_erase_of_mem hx, Nat.sub_sub]

open scoped Classical in
/-- At most `N.choose a * (a / N) ^ 2` sets `S ⊆ W` with `a` elements contain a given set `L` with
at least two elements, where `N = #W`. -/
private lemma card_filter_powersetCard_le (haW : a ≤ #W) {L : Set V} (hLW : L ⊆ W)
    (hL : 2 ≤ L.ncard) :
    #((W.powersetCard a).filter fun S : Finset V ↦ L ⊆ S) ≤
      (#W).choose a * ((a : ℝ) / #W) ^ 2 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (W.finite_toSet.subset hLW)).1 hL
  have hsub : (W.powersetCard a).filter (fun S : Finset V ↦ L ⊆ S) ⊆
      {S ∈ W.powersetCard a | x ∈ S ∧ y ∈ S} := by
    refine monotone_filter_right _ ?_
    intro S _ hLS
    exact ⟨hLS hx, hLS hy⟩
  rcases lt_or_ge a 2 with ha | ha
  · have hempty : {S ∈ W.powersetCard a | x ∈ S ∧ y ∈ S} = ∅ := by
      refine filter_eq_empty_iff.2 ?_
      rintro S hS ⟨hxS, hyS⟩
      grind [one_lt_card.2 ⟨x, hxS, y, hyS, hxy⟩]
    grw [hsub, hempty, card_empty, Nat.cast_zero]
    positivity
  · grw [hsub, card_filter_mem_mem_le (hLW hx) (hLW hy) hxy, choose_sub_two_le_mul_sq ha haW]

/-! ### Arithmetic -/

/-- The numerical condition of Lemma 6.2. -/
private lemma two_div_pow_sq_lt (hr : 2 ≤ r) : (2 / r ^ 33) ^ 2 < δ r / (2 ^ 10 * r ^ 2) := by
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rw [δ, div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity), ← pow_mul]
  calc (2 ^ 2 * (r ^ 50 * (2 ^ 10 * r ^ 2)) : ℝ) = 2 ^ 12 * r ^ 52 := by ring
    _ < (2 ^ 14 * r ^ 52 : ℝ) := by gcongr <;> norm_num
    _ ≤ (r ^ 14 * r ^ 52 : ℝ) := by gcongr
    _ = 1 * r ^ (33 * 2) := by ring

/-- `⌈N / x⌉ / N ≤ 2 / x` for `1 ≤ x ≤ N`. -/
private lemma natCeil_div_div_le {x : ℝ} {N : ℕ} (hx : 1 ≤ x) (hxN : x ≤ N) :
    (⌈N / x⌉₊ : ℝ) / N ≤ 2 / x := by
  have hN₀ : (0 : ℝ) < N := by linarith
  have hN : 1 ≤ N / x := (one_le_div (by linarith)).2 hxN
  grw [Nat.ceil_lt_add_one (by linarith : 0 ≤ N / x), hN]
  exact le_of_eq (by field_simp; ring)

/-- The condition of the double count: with `#𝒱` at least a `1 / r` fraction of the
`(#W).choose a` sets with `a = ⌈#W / r ^ 33⌉` elements,
`p * #W * ((#W).choose a * (a / #W) ^ 2) < p * δ * #W / (2 ^ 10 * r) * #𝒱`. -/
private lemma mul_choose_mul_sq_lt (hr : 2 ≤ r) (hk : 1 ≤ k) (hW : r ^ 33 ≤ (#W : ℝ))
    (ha : a = ⌈(#W : ℝ) / r ^ 33⌉₊) (haW : a ≤ #W) {m : ℕ} (hm : ((#W).choose a : ℝ) / r ≤ m) :
    p k r * #W * ((#W).choose a * ((a : ℝ) / #W) ^ 2) <
      p k r * δ r * #W / (2 ^ 10 * r) * m := by
  have hp := p_pos hk (by grind : 1 ≤ r)
  have hδ := δ_pos (by grind : 1 ≤ r)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by grind : 1 ≤ r)
  have hW₀ : (0 : ℝ) < #W := lt_of_lt_of_le (by positivity) hW
  have hch : (0 : ℝ) < (#W).choose a := by exact_mod_cast Nat.choose_pos haW
  have hsq : ((a : ℝ) / #W) ^ 2 < δ r / (2 ^ 10 * r ^ 2) := by
    grw [ha, natCeil_div_div_le (one_le_pow₀ hr₁) hW]
    exact two_div_pow_sq_lt hr
  calc p k r * #W * ((#W).choose a * ((a : ℝ) / #W) ^ 2)
      < p k r * #W * ((#W).choose a * (δ r / (2 ^ 10 * r ^ 2))) := by gcongr
    _ = p k r * δ r * #W / (2 ^ 10 * r) * ((#W).choose a / r) := by field_simp
    _ ≤ p k r * δ r * #W / (2 ^ 10 * r) * m := by gcongr

/-! ### Lemma 6.2 -/

/-- **Lemma 6.2.** If `G[W] ∈ 𝓑(H)` and `r ^ 33 ≤ #W`, then `G[W] ∈ 𝓑'(H)`: some pair `(S, c)`
satisfies `InducedRamsey.IsBadPair`. -/
lemma exists_isBadPair (hr : 2 ≤ r) (hk : 1 ≤ k) {s : Fin r → ℕ}
    {H : ∀ i, SimpleGraph (Fin (s i))} {G : SimpleGraph V} (hW : r ^ 33 ≤ (#W : ℝ))
    (hG : IsBad r k H G W) : ∃ S c, IsBadPair r k H G W S c := by
  classical
  obtain ⟨c, hc⟩ := hG
  by_contra! hno
  set a := ⌈(#W : ℝ) / r ^ 33⌉₊ with ha
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by grind : 1 ≤ r)
  have haW : a ≤ #W := Nat.ceil_le.2 (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hr₁))
  have hJ : ∀ S ∈ W.powersetCard a, ∃ i, ((inducedCopies (H i) (G.colorClass c i) G).induce
      S).IsJanson (p k r) (p k r * δ r * #W / (2 ^ 10 * r)) := by
    intro S hS
    obtain ⟨hSW, hSa⟩ := mem_powersetCard.1 hS
    by_contra! h
    exact hno S c ⟨hSW, hSa ▸ Nat.le_ceil _, h⟩
  obtain ⟨i, hi⟩ := exists_card_div_le_card_filter (by grind) hJ
  rw [card_powersetCard] at hi
  have hW₀ : (0 : ℝ) < #W := lt_of_lt_of_le (by positivity) hW
  have hp := p_pos hk (by grind : 1 ≤ r)
  have hδ := δ_pos (by grind : 1 ≤ r)
  have hch : 0 < (#W).choose a := Nat.choose_pos haW
  refine hc i (Hypergraph.isJanson_induce_of_forall_isJanson_induce ?_ ?_ ?_ hp (by positivity)
    (by positivity) ?_ (mul_choose_mul_sq_lt hr hk hW ha haW hi))
  · intro S hS
    exact (mem_powersetCard.1 (mem_filter.1 hS).1).1
  · exact card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hi))
  · intro L hLW hL
    grw [← card_filter_powersetCard_le haW hLW hL,
      filter_subset_filter _ (filter_subset _ (W.powersetCard a))]
  · intro S hS
    exact (mem_filter.1 hS).2

end InducedRamsey

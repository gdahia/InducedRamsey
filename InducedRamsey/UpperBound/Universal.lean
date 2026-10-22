/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.UpperBound

/-!
# One graph for all graphs on `k` vertices

Remark 2.10 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*: the union bound in the proof of
Theorem 1.2 is small enough for another union bound over the graphs `H` on `k` vertices. Hence
almost every graph on `N = r ^ (1500 r k)` vertices has a monochromatic induced copy of every
graph on `k` vertices in every colouring of its edges with `r` colours.

* `SimpleGraph.card_exists_not_inducedArrows_mul_le`: at most a `2 ^ (-N)` fraction of the
  graphs on `Fin N` fail to arrow some graph on `Fin k`.
* `SimpleGraph.exists_forall_inducedArrows`: some graph on `Fin N` arrows every graph on `Fin k`.
-/

@[expose] public section

open Finset
open scoped SimpleGraph

namespace InducedRamsey

/-- The arithmetic of the second union bound:
`(k + 1) ^ r 2 ^ (k² r) 2 ^ N 2 ^ (k²) 2 ^ N ≤ 2 ^ M` for `N = r ^ (1500 r k)` and
`M = r ^ (2800 r k - 100)`. -/
lemma union_bound_mul_le {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ r ^ (1500 * r * k) *
        (2 ^ (k * k) * 2 ^ r ^ (1500 * r * k)) ≤ 2 ^ r ^ (2800 * r * k - 100) := by
  set N := r ^ (1500 * r * k)
  have hkr : k < r ^ k := Nat.lt_pow_self (by grind)
  have hN : r * k * (k + 1) ≤ N :=
    calc r * k * (k + 1) ≤ r * r ^ k * r ^ k := by gcongr; grind
      _ = r ^ (2 * k + 1) := by ring
      _ ≤ N := Nat.pow_le_pow_right (by grind) (by nlinarith)
  have hkk : k * k ≤ r * k * (k + 1) := by nlinarith
  have hM : r ^ 2 * N ≤ r ^ (2800 * r * k - 100) := by
    have : 1500 * r * k + 102 ≤ 2800 * r * k := by nlinarith
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by grind) (by grind)
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  calc (k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ N * (2 ^ (k * k) * 2 ^ N)
      ≤ (2 ^ k) ^ r * (2 ^ (k * k)) ^ r * 2 ^ N * (2 ^ (k * k) * 2 ^ N) := by
        gcongr
        exact k.lt_two_pow_self
    _ = 2 ^ (r * k * (k + 1) + k * k + 2 * N) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        ring_nf
    _ ≤ 2 ^ r ^ (2800 * r * k - 100) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

open scoped Classical in
/-- A graph on `Fin N` that fails to arrow some `H` on `Fin k` lies in `𝓑(H; r)`. -/
lemma filter_exists_not_inducedArrows_subset_biUnion {r k N : ℕ} [Nonempty (Fin N)]
    (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ({G : SimpleGraph (Fin N) | ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} : Finset _) ⊆
      univ.biUnion fun H : SimpleGraph (Fin k) ↦
        {G | IsBad r k (fun _ : Fin r ↦ H) G univ} := by
  intro G hG
  obtain ⟨H, hH⟩ := (mem_filter.1 hG).2
  refine mem_biUnion.2 ⟨H, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  by_contra h
  exact hH (inducedArrows_of_not_isBad hr hk h)

open scoped Classical in
/-- The second union bound: at most `2 ^ (k²)` times the bound of `card_isBad_le` graphs on
`Fin N`, `N = r ^ (1500 r k)`, fail to arrow some graph on `Fin k`. -/
lemma card_exists_not_inducedArrows_le {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (#{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
        ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} : ℝ) ≤
      2 ^ (k * k) * ((k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ r ^ (1500 * r * k) *
        (((2 : ℝ) ^ r ^ (2800 * r * k - 100))⁻¹ *
          Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))))) := by
  have : Nonempty (Fin (r ^ (1500 * r * k))) := ⟨⟨0, pow_pos (by grind) _⟩⟩
  calc (#{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
        ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} : ℝ)
      ≤ ∑ H : SimpleGraph (Fin k), (#{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
          IsBad r k (fun _ : Fin r ↦ H) G univ} : ℝ) := by
        exact_mod_cast (card_le_card (filter_exists_not_inducedArrows_subset_biUnion hr hk)).trans
          card_biUnion_le
    _ ≤ Fintype.card (SimpleGraph (Fin k)) * ((k + 1) ^ r * (2 ^ (k * k)) ^ r *
          2 ^ r ^ (1500 * r * k) * (((2 : ℝ) ^ r ^ (2800 * r * k - 100))⁻¹ *
            Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))))) := by
        simpa using sum_le_sum fun H (_ : H ∈ univ) ↦ card_isBad_le hr hk H
    _ ≤ _ := by
        gcongr
        exact_mod_cast card_simpleGraph_le le_rfl

end InducedRamsey

namespace SimpleGraph

open scoped Classical in
/-- **Remark 2.10.** For `r ≥ 2` and `N = r ^ (1500 r k)`, at most a `2 ^ (-N)` fraction of the
graphs on `Fin N` fail to have a monochromatic induced copy of some graph on `Fin k` in some
colouring of their edges with `r` colours. -/
theorem card_exists_not_inducedArrows_mul_le {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    #{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
        ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} * 2 ^ r ^ (1500 * r * k) ≤
      Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [filter_false_of_mem fun G _ ⟨H, hH⟩ ↦ hH fun C ↦ ⟨⟨Function.Embedding.ofIsEmpty,
      fun {a} ↦ isEmptyElim a⟩, ⟨0, by grind⟩, fun x ↦ isEmptyElim x⟩, card_empty, zero_mul]
    exact Nat.zero_le _
  set N := r ^ (1500 * r * k)
  set M := r ^ (2800 * r * k - 100)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  calc (#{G : SimpleGraph (Fin N) | ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} * 2 ^ N : ℝ)
      ≤ (2 ^ (k * k) * ((k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ N *
          ((2 ^ M)⁻¹ * Fintype.card (SimpleGraph (Fin N))))) * 2 ^ N := by
        gcongr
        exact InducedRamsey.card_exists_not_inducedArrows_le hr hk
    _ = (k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ N * (2 ^ (k * k) * 2 ^ N) / 2 ^ M *
          Fintype.card (SimpleGraph (Fin N)) := by
        field_simp
    _ ≤ Fintype.card (SimpleGraph (Fin N)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm]
        gcongr
        exact_mod_cast InducedRamsey.union_bound_mul_le hr hk

open scoped Classical in
/-- Fewer than all graphs on `Fin N`, `N = r ^ (1500 r k)`, fail to arrow some graph on
`Fin k`. -/
lemma card_exists_not_inducedArrows_lt {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    #{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
        ∃ H : SimpleGraph (Fin k), ¬ G →ind[Fin r] H} <
      Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) := by
  nlinarith [card_exists_not_inducedArrows_mul_le hr k,
    Nat.le_self_pow (pow_pos (by grind : 0 < r) (1500 * r * k)).ne' 2,
    (Fintype.card_pos : 0 < Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))))]

/-- **Universality.** For `r ≥ 2`, some graph on `r ^ (1500 r k)` vertices has, for every graph
`H` on `k` vertices, a monochromatic induced copy of `H` in every colouring of its edges with `r`
colours. -/
theorem exists_forall_inducedArrows {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))),
      ∀ H : SimpleGraph (Fin k), G →ind[Fin r] H := by
  classical
  obtain ⟨G, -, hG⟩ := exists_mem_notMem_of_card_lt_card (card_exists_not_inducedArrows_lt hr k)
  exact ⟨G, fun H ↦ by_contra fun hH ↦ hG (mem_filter.2 ⟨mem_univ _, H, hH⟩)⟩

end SimpleGraph

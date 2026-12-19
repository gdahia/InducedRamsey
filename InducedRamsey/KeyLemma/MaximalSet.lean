/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.KeyLemma.Events
import InducedRamsey.KeyLemma.Copies
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finding a set `U` to apply the extension lemma

Lemmas 6.4 and 6.5 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. Let `(S, c)` witness `G[W] ∈ 𝓑'(H)`.

## Main statements

* `InducedRamsey.isJanson_deleteLast` (Lemma 6.4): if also `G[W] ∈ 𝓔(s)`, then for every color `i`
  the copies of `H i⁻` in every large `W' ⊆ S` are `(p, p * #W')`-Janson.
* `InducedRamsey.exists_isJanson_forall_not_isJanson_insert` (Lemma 6.5): there are `U ⊆ S` and
  `R i ≤ p * #U / (2 ^ 10 * r)` with `#U = u₀ + ∑ i, R i` such that the copies of `H i` in `U` are
  `(p, R i)`-Janson and adding any vertex of `S \ U` does not make them `(p, R i + 1)`-Janson.
-/

public section

open Finset SimpleGraph
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} {r k : ℕ} {s : Fin r → ℕ} {H : ∀ i, SimpleGraph (Fin (s i))}
  {G : SimpleGraph V} {W S : Finset V} {c : Sym2 V → Fin r}

/-! ### Lemma 6.4 -/

/-- Decreasing one positive entry of `s` by one decreases the sum by one. -/
private lemma sum_update_sub_one_add_one {i : Fin r} (hsi : 1 ≤ s i) :
    ∑ j, Function.update s i (s i - 1) j + 1 = ∑ j, s j := by
  rw [sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i), ← sdiff_singleton_eq_erase]
  grind

/-- `p * δ * w / (2 ^ 10 * r) ≤ p * w'` when `δ * w / (16 * r) ≤ w'`. -/
private lemma p_mul_δ_mul_div_le (hr : 1 ≤ r) (hp : 0 < p k r) {w w' : ℝ} (hw : 0 ≤ w)
    (hw' : δ r / (16 * r) * w ≤ w') : p k r * δ r * w / (2 ^ 10 * r) ≤ p k r * w' := by
  have hδ := δ_pos hr
  grw [← hw', mul_assoc, mul_div_assoc, div_mul_eq_mul_div]
  gcongr
  norm_num

/-- **Lemma 6.4.** If `G[W] ∈ 𝓔(s)` and `(S, c)` witnesses `G[W] ∈ 𝓑'(H)`, then for every color `i`
with `1 ≤ s i` and every `W' ⊆ S` with `δ * #W / (16 * r) ≤ #W'`, the copies of `H i⁻` of color `i`
in `G[W']` are `(p, p * #W')`-Janson. -/
lemma isJanson_deleteLast (hr : 1 ≤ r) (hG : IsInductive r k s G W)
    (hS : IsBadPair r k H G W S c) (hp : 0 < p k r) (i : Fin r) (hsi : 1 ≤ s i) {W' : Finset V}
    (hW'S : W' ⊆ S) (hW' : δ r / (16 * r) * #W ≤ #W') :
    ((inducedCopies (H i).deleteLast (G.colorClass c i) G).induce W').IsJanson (p k r)
      (p k r * #W') := by
  classical
  obtain ⟨hSW, -, hSnot⟩ := hS
  have hti : Function.update s i (s i - 1) i = s i - 1 := Function.update_self ..
  have htj (j : Fin r) (hj : j ≠ i) : Function.update s i (s i - 1) j = s j :=
    Function.update_of_ne hj ..
  let F : ∀ j, SimpleGraph (Fin (Function.update s i (s i - 1) j)) := fun j ↦
    if hj : j = i then cast (congrArg (fun n ↦ SimpleGraph (Fin n)) (by rw [hj, hti]))
      (H j).deleteLast
    else cast (congrArg (fun n ↦ SimpleGraph (Fin n)) (htj j hj).symm) (H j)
  obtain ⟨ℓ, hℓ⟩ := hG _ F (sum_update_sub_one_add_one hsi) (by grind) W' (hW'S.trans hSW) hW' c
  obtain rfl | hne := eq_or_ne ℓ i
  · have hF : F ℓ = _ := dite_eq_left rfl
    rwa [hF, inducedCopies_cast hti.symm] at hℓ
  · have hF : F ℓ = _ := dite_eq_right hne
    rw [hF, inducedCopies_cast (htj ℓ hne).symm] at hℓ
    exact absurd ((hℓ.mono_param W'.finite_toSet hp le_rfl (p_mul_δ_mul_div_le hr hp
      (Nat.cast_nonneg _) hW')).induce_mono (coe_subset.2 hW'S)) (hSnot ℓ)

/-! ### Lemma 6.5 -/

/-- The invariant of the proof of Lemma 6.5 for a set `U ⊆ S` and numbers `R i`:
`#U = u₀ + ∑ i, R i` and every `𝒥 i` induces a `(p, R i)`-Janson hypergraph on `U`. -/
private def IsAdmissible (𝒥 : Fin r → Hypergraph V) (p : ℝ) (S : Finset V) (u₀ : ℕ) (U : Finset V)
    (R : Fin r → ℕ) : Prop :=
  U ⊆ S ∧ #U = u₀ + ∑ i, R i ∧ ∀ i, ((𝒥 i).induce U).IsJanson p (R i)

variable [DecidableEq V] {𝒥 : Fin r → Hypergraph V} {p' : ℝ} {u₀ : ℕ} {U : Finset V}
  {R : Fin r → ℕ}

/-- Adding a vertex that makes `𝒥 i` a `(p, R i + 1)`-Janson hypergraph keeps the invariant. -/
private lemma IsAdmissible.insert (h : IsAdmissible 𝒥 p' S u₀ U R) {i : Fin r} {v : V}
    (hv : v ∈ S \ U) (hJ : ((𝒥 i).induce (insert v (U : Set V))).IsJanson p' (R i + 1)) :
    IsAdmissible 𝒥 p' S u₀ (insert v U) (Function.update R i (R i + 1)) := by
  obtain ⟨hUS, hcard, hJU⟩ := h
  obtain ⟨hvS, hvU⟩ := mem_sdiff.1 hv
  refine ⟨insert_subset hvS hUS, ?_, ?_⟩
  · rw [card_insert_of_notMem hvU, hcard, sum_update_of_mem (mem_univ i),
      ← add_sum_erase _ _ (mem_univ i), ← sdiff_singleton_eq_erase]
    ring
  · intro j
    obtain rfl | hj := eq_or_ne j i
    · simpa using hJ
    · rw [Function.update_of_ne hj, coe_insert]
      exact (hJU j).induce_mono (Set.subset_insert _ _)

/-- A set `U` of maximal size among those that satisfy the invariant cannot be extended. -/
private lemma exists_isAdmissible_forall_not_isJanson_insert (𝒥 : Fin r → Hypergraph V) (p' : ℝ)
    (hu₀ : u₀ ≤ #S) : ∃ U R, IsAdmissible 𝒥 p' S u₀ U R ∧
      ∀ i, ∀ v ∈ S \ U, ¬ ((𝒥 i).induce (insert v (U : Set V))).IsJanson p' (R i + 1) := by
  classical
  obtain ⟨U₀, hU₀S, hU₀⟩ := exists_subset_card_eq hu₀
  have h₀ : IsAdmissible 𝒥 p' S u₀ U₀ 0 :=
    ⟨hU₀S, by simp [hU₀], fun i ↦ Hypergraph.isJanson_of_nonpos (by simp)⟩
  obtain ⟨U, hU, hmax⟩ := exists_max_image {U ∈ S.powerset | ∃ R, IsAdmissible 𝒥 p' S u₀ U R}
    card ⟨U₀, mem_filter.2 ⟨mem_powerset.2 hU₀S, 0, h₀⟩⟩
  obtain ⟨-, R, hR⟩ := mem_filter.1 hU
  refine ⟨U, R, hR, ?_⟩
  intro i v hv hJ
  have hins := hR.insert hv hJ
  have ⟨hvS, _⟩ := hins
  grind [hmax (insert v U) (mem_filter.2 ⟨mem_powerset.2 hvS, _, hins⟩)]

/-- **Lemma 6.5.** Let `(S, c)` witness `G[W] ∈ 𝓑'(H)` and let `δ * #W ≤ u₀ ≤ #S`. There are
`U ⊆ S` and `R : Fin r → ℕ` with `#U = u₀ + ∑ i, R i` and `R i ≤ p * #U / (2 ^ 10 * r)`, such that
the copies of `H i` of color `i` in `U` are `(p, R i)`-Janson and those in `U ∪ {v}` are not
`(p, R i + 1)`-Janson for any `v ∈ S \ U`. -/
lemma exists_isJanson_forall_not_isJanson_insert (hS : IsBadPair r k H G W S c) (hp : 0 < p k r)
    (hu₀S : u₀ ≤ #S) (hu₀ : δ r * #W ≤ u₀) :
    ∃ U ⊆ S, ∃ R : Fin r → ℕ, #U = u₀ + ∑ i, R i ∧ (∀ i, R i ≤ p k r * #U / (2 ^ 10 * r)) ∧
      (∀ i, ((inducedCopies (H i) (G.colorClass c i) G).induce U).IsJanson (p k r) (R i)) ∧
      ∀ i, ∀ v ∈ S \ U, ¬ ((inducedCopies (H i) (G.colorClass c i) G).induce
        (insert v (U : Set V))).IsJanson (p k r) (R i + 1) := by
  obtain ⟨-, -, hSnot⟩ := hS
  obtain ⟨U, R, ⟨hUS, hcard, hJ⟩, hmax⟩ := exists_isAdmissible_forall_not_isJanson_insert
    (fun i ↦ inducedCopies (H i) (G.colorClass c i) G) (p k r) hu₀S
  refine ⟨U, hUS, R, hcard, ?_, hJ, hmax⟩
  intro i
  by_contra! hlt
  have hU : (u₀ : ℝ) ≤ #U := by exact_mod_cast (by grind : u₀ ≤ #U)
  refine hSnot i (((hJ i).mono_param U.finite_toSet hp le_rfl ?_).induce_mono (coe_subset.2 hUS))
  grw [← hlt, ← hU, ← hu₀, mul_assoc]

end InducedRamsey

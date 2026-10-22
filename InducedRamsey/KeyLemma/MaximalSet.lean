/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.KeyLemma.Copies
public import InducedRamsey.KeyLemma.Events
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Finding a set `U` to apply the extension lemma

Lemmas 6.4 and 6.5 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. Let `(S, c)` witness `G[W] ∈ 𝓑'(H)`.

* `InducedRamsey.isJanson_deleteLast` (Lemma 6.4): if also `G[W] ∈ 𝓔(s)`, then for every colour
  `i` the copies of `H i⁻` in every large `W' ⊆ S` are `(p, p |W'|)`-Janson.
* `InducedRamsey.exists_maximal` (Lemma 6.5): there are `U ⊆ S` and `R i ≤ p |U| / (2¹⁰ r)` with
  `|U| = u₀ + ∑ R i` such that the copies of `H i` in `U` are `(p, R i)`-Janson and adding any
  vertex of `S \ U` does not make them `(p, R i + 1)`-Janson.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} {r k : ℕ} {s : Fin r → ℕ} {H : ∀ i, SimpleGraph (Fin (s i))}
  {G : SimpleGraph V} {W S : Finset V} {c : Sym2 V → Fin r}

/-- Decreasing one entry of `s` by one decreases the sum by one. -/
lemma sum_update_sub_one_add_one {i : Fin r} (hsi : 1 ≤ s i) :
    ∑ j, Function.update s i (s i - 1) j + 1 = ∑ j, s j := by
  rw [sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
    ← sdiff_singleton_eq_erase]
  grind

/-- Increasing one entry of `R` by one increases the sum by one. -/
lemma sum_update_add_one (R : Fin r → ℕ) (i : Fin r) :
    ∑ j, Function.update R i (R i + 1) j = ∑ j, R j + 1 := by
  rw [sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
    ← sdiff_singleton_eq_erase]
  ring

/-- `p δ |W| / (2¹⁰ r) ≤ p |W'|` when `δ |W| / (16 r) ≤ |W'|`. -/
lemma p_mul_δ_mul_div_le (hr : 1 ≤ r) (hp : 0 < p k r) {w w' : ℝ} (hw : 0 ≤ w)
    (hw' : δ r / (16 * r) * w ≤ w') : p k r * δ r * w / (2 ^ 10 * r) ≤ p k r * w' := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hδ := δ_pos hr
  rw [mul_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hw') hp.le
  rw [div_mul_eq_mul_div]
  gcongr
  norm_num

/-- **Lemma 6.4.** If `G[W] ∈ 𝓔(s)` and `(S, c)` witnesses `G[W] ∈ 𝓑'(H)`, then for every colour
`i` with `s i ≥ 1` and every `W' ⊆ S` with `|W'| ≥ δ |W| / (16 r)`, the copies of `H i⁻` in
`G_i[W']` are `(p, p |W'|)`-Janson. -/
lemma isJanson_deleteLast (hr : 1 ≤ r) (hG : IsInductive r k s G W)
    (hS : IsBadPair r k H G W S c) (hp : 0 < p k r) (i : Fin r) (hsi : 1 ≤ s i) {W' : Finset V}
    (hW'S : W' ⊆ S) (hW' : δ r / (16 * r) * #W ≤ #W') :
    ((inducedCopies (H i).deleteLast (G.colourClass c i) G).induce W').IsJanson (p k r)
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
  obtain ⟨ℓ, hℓ⟩ := hG _ F (sum_update_sub_one_add_one hsi)
    (fun j ↦ by by_cases hj : j = i <;> grind) W' (hW'S.trans hSW) hW' c
  obtain rfl | hne := eq_or_ne ℓ i
  · have hF : F ℓ = _ := dite_eq_left rfl
    rwa [hF, inducedCopies_cast hti.symm] at hℓ
  · have hF : F ℓ = _ := dite_eq_right hne
    rw [hF, inducedCopies_cast (htj ℓ hne).symm] at hℓ
    exact absurd ((hℓ.mono_param W'.finite_toSet hp le_rfl (p_mul_δ_mul_div_le hr hp
      (Nat.cast_nonneg _) hW')).mono (H := (inducedCopies (H ℓ) (G.colourClass c ℓ) G).induce S)
      (coe_subset.2 hW'S) fun e he ↦ ⟨he.1, he.2.trans (coe_subset.2 hW'S)⟩) (hSnot ℓ)

variable [DecidableEq V]

/-- **Lemma 6.5.** Let `(S, c)` witness `G[W] ∈ 𝓑'(H)` and let `δ |W| ≤ u₀ ≤ |S|`. There are
`U ⊆ S` and `R : Fin r → ℕ` with `|U| = u₀ + ∑ R i` and `R i ≤ p |U| / (2¹⁰ r)`, such that the
copies of `H i` in `G_i[U]` are `(p, R i)`-Janson and the copies of `H i` in `G_i[U ∪ {v}]` are
not `(p, R i + 1)`-Janson for any `v ∈ S \ U`. -/
lemma exists_maximal (hS : IsBadPair r k H G W S c) (hp : 0 < p k r) {u₀ : ℕ}
    (hu₀S : u₀ ≤ #S) (hu₀ : δ r * #W ≤ u₀) :
    ∃ U ⊆ S, ∃ R : Fin r → ℕ, #U = u₀ + ∑ i, R i ∧
      (∀ i, (R i : ℝ) ≤ p k r * #U / (2 ^ 10 * r)) ∧
      (∀ i, ((inducedCopies (H i) (G.colourClass c i) G).induce U).IsJanson (p k r) (R i)) ∧
      ∀ i, ∀ v ∈ S \ U, ¬ ((inducedCopies (H i) (G.colourClass c i) G).induce
        (insert v (U : Set V))).IsJanson (p k r) (R i + 1) := by
  classical
  obtain ⟨-, -, hSnot⟩ := hS
  set 𝒥 : Fin r → Hypergraph V := fun i ↦ inducedCopies (H i) (G.colourClass c i) G
  set C := (S.powerset ×ˢ Fintype.piFinset fun _ : Fin r ↦ range (#S + 1)).filter fun (U, R) ↦
    #U = u₀ + ∑ i, R i ∧ ∀ i, ((𝒥 i).induce U).IsJanson (p k r) (R i)
  have hC : C.Nonempty := by
    obtain ⟨U₀, hU₀S, hU₀⟩ := exists_subset_card_eq hu₀S
    refine ⟨(U₀, 0), mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 hU₀S,
      Fintype.mem_piFinset.2 fun _ ↦ by simp⟩, by simp [hU₀], ?_⟩⟩
    intro i
    exact Hypergraph.isJanson_of_nonpos (by simp)
  obtain ⟨⟨U, R⟩, hmem, hmax⟩ := exists_max_image C (fun (_, R) ↦ ∑ i, R i) hC
  obtain ⟨hprod, hcard, hJ⟩ := mem_filter.1 hmem
  have hUS : U ⊆ S := mem_powerset.1 (mem_product.1 hprod).1
  refine ⟨U, hUS, R, hcard, ?_, hJ, ?_⟩
  · intro i
    by_contra hlt
    push Not at hlt
    have hr : (0 : ℝ) < r := by exact_mod_cast Fin.pos i
    have hU : δ r * #W ≤ #U := hu₀.trans (by exact_mod_cast (by grind : u₀ ≤ #U))
    refine hSnot i (((hJ i).mono_param U.finite_toSet hp le_rfl ?_).mono ?_ ?_)
    · refine le_trans ?_ hlt.le
      rw [mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU hp.le) (by positivity)
    · exact coe_subset.2 hUS
    · exact fun e he ↦ ⟨he.1, he.2.trans (coe_subset.2 hUS)⟩
  · intro i v hv hJv
    obtain ⟨hvS, hvU⟩ := mem_sdiff.1 hv
    set R' := Function.update R i (R i + 1)
    have hcard' : #(insert v U) = u₀ + ∑ j, R' j := by
      rw [card_insert_of_notMem hvU, sum_update_add_one, hcard]
      ring
    have hmem' : (insert v U, R') ∈ C := by
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 (insert_subset hvS hUS),
        Fintype.mem_piFinset.2 ?_⟩, hcard', ?_⟩
      · intro j
        rw [mem_range]
        grind [single_le_sum (f := R') (fun _ _ ↦ Nat.zero_le _) (mem_univ j),
          card_le_card (insert_subset hvS hUS)]
      · intro j
        by_cases hj : j = i
        · subst hj
          simp only [R', Function.update_self, Nat.cast_add, Nat.cast_one, coe_insert]
          exact hJv
        · simp only [R', Function.update_of_ne hj]
          refine (hJ j).mono ?_ ?_
          · exact coe_subset.2 (subset_insert _ _)
          · exact fun e he ↦ ⟨he.1, he.2.trans (coe_subset.2 (subset_insert _ _))⟩
    grind [hmax _ hmem']

end InducedRamsey

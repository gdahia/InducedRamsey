/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.KeyLemma.Events
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
import InducedRamsey.Extension
import InducedRamsey.KeyLemma.Copies
import InducedRamsey.KeyLemma.Numerics
import InducedRamsey.KeyLemma.Witness
import InducedRamsey.SmallSubsets
import InducedRamsey.UnionBound

/-!
# The key lemma

Lemma 2.6 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. The events `InducedRamsey.IsBad` and
`InducedRamsey.IsInductive` are defined in `InducedRamsey.KeyLemma.Events`.

The key lemma bounds the number of graphs on `V` for which both events hold by
`2 ^ (-(δ ^ 2 * #W ^ 2))` times the number of all graphs on `V`. Every such graph has a witness
(`InducedRamsey.exists_witness`): sets `S`, `U` and `A` such that every vertex of `A` has few
neighbors in `U`, or every vertex of `A` is a bad extension of `U` in the sense of Lemma 5.1. The
neighborhoods in `U` of the vertices of `A` are independent
(`SimpleGraph.card_filter_nbrIn_mem_le`), so each witness occurs with probability at most
`2 ^ (-(#U * #A / (32 * r)))`, and a union bound over the witnesses proves the lemma. The exponent
`#U * #A / (32 * r)` is at least `#W ^ 2 / (2 ^ 7 * r ^ 85)`, which exceeds the exponent
`5 * #W + 16 * δ ^ 2 * #W ^ 2` of the number of witnesses.

## Main statements

* `InducedRamsey.card_isBad_isInductive_le`: Lemma 2.6.
-/

public section

open Finset SimpleGraph Real
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] {r k n : ℕ} {U A W : Finset V}

/-! ### The graphs with a witness -/

open scoped Classical in
/-- The graphs `G.restrict U` that a graph on `V` induces on `U`. -/
private noncomputable def restrictions (U : Finset V) : Finset (SimpleGraph V) :=
  univ.image fun G : SimpleGraph V ↦ G.restrict U

private lemma restrict_mem_restrictions (G : SimpleGraph V) (U : Finset V) :
    G.restrict U ∈ restrictions U := by
  classical
  simp [restrictions]

open scoped Classical in
/-- The witnesses `(S, U, A)` of the first kind in `InducedRamsey.exists_witness`. -/
private noncomputable def lowDegreeWitnesses (r : ℕ) (W : Finset V) :
    Finset (Finset V × Finset V × Finset V) :=
  (W.powerset ×ˢ W.powerset ×ˢ W.powerset).filter fun (S, U, A) ↦ Disjoint A U ∧
    (#W : ℝ) / r ^ 33 ≤ #S ∧ δ r * #W ≤ #U ∧ (#S : ℝ) / 2 ≤ #A

open scoped Classical in
/-- The graphs in which every vertex of `A` has at most `#U / 4` neighbors in `U`. -/
private noncomputable def lowDegreeGraphs (U A : Finset V) : Finset (SimpleGraph V) :=
  {G | ∀ v ∈ A, 4 * #(G.nbrIn U v) ≤ #U}

open scoped Classical in
/-- The witnesses `(S, U, A, ℓ, R')` of the second kind in `InducedRamsey.exists_witness`. -/
private noncomputable def extensionWitnesses (k r : ℕ) (W : Finset V) :
    Finset (Finset V × Finset V × Finset V × Fin r × ℕ) :=
  (W.powerset ×ˢ W.powerset ×ˢ W.powerset ×ˢ (univ : Finset (Fin r)) ×ˢ range (#W + 1)).filter
    fun (S, U, A, _, R') ↦ Disjoint A U ∧ (#W : ℝ) / r ^ 33 ≤ #S ∧ δ r * #W ≤ #U ∧
      #U ≤ 4 * (δ r * #W) ∧ (#S : ℝ) / (4 * r) ≤ #A ∧ R' ≤ p k r * #U / (2 ^ 10 * r)

open scoped Classical in
/-- The graphs that agree with a graph `G₀` on `U` for which `G₀'` and `G₀` satisfy the hypotheses
of Lemma 5.1, and in which every vertex of `A` is a bad extension of `U`. -/
private noncomputable def extensionGraphs (k r : ℕ) (F : SimpleGraph (Fin n)) (U A : Finset V)
    (R' : ℕ) (G₀' : SimpleGraph V) : Finset (SimpleGraph V) :=
  {G₀ ∈ restrictions U | ExtensionHyp k r F U R' G₀' G₀}.biUnion
    (extensionSet k r F U A R' G₀')

open scoped Classical in
/-- **Claims 6.8 to 6.10.** Every graph `G` with `G[W] ∈ 𝓑(H) ∩ 𝓔(s)` has a witness of one of the
two kinds. -/
private lemma filter_isBad_isInductive_subset (hr : 2 ≤ r) (hk : 1 ≤ k) {s : Fin r → ℕ}
    (hs : ∀ i, 1 ≤ s i) (H : ∀ i, SimpleGraph (Fin (s i)))
    (hW : r ^ (300 * k + 50) ≤ (#W : ℝ)) :
    ({G | IsBad r k H G W ∧ IsInductive r k s G W} : Finset (SimpleGraph V)) ⊆
      (lowDegreeWitnesses r W).biUnion (fun (_, U, A) ↦ lowDegreeGraphs U A) ∪
        (extensionWitnesses k r W).biUnion fun (_, U, A, ℓ, R') ↦
          (restrictions U).biUnion (extensionGraphs k r (H ℓ) U A R') := by
  intro G hG
  obtain ⟨hbad, hind⟩ := mem_filter_univ _ |>.1 hG
  obtain ⟨S, hSW, U, hUS, A, hAS, hS, hUδ, hU, h⟩ := exists_witness hr hk hs hW hbad hind
  have hUW := hUS.trans hSW
  have hAW := (hAS.trans sdiff_subset).trans hSW
  have hAU := disjoint_sdiff_self_left.mono_left hAS
  rcases h with ⟨hA, hlow⟩ | ⟨hA, ℓ, R', hR'W, hR', G₁, hhyp, hmem⟩
  · refine mem_union_left _ (mem_biUnion.2 ⟨(S, U, A), mem_filter.2 ⟨?_, hAU, hS, hUδ, hA⟩,
      (mem_filter_univ _).2 hlow⟩)
    simp [hSW, hUW, hAW]
  · refine mem_union_right _ (mem_biUnion.2 ⟨(S, U, A, ℓ, R'),
      mem_filter.2 ⟨?_, hAU, hS, hUδ, hU, hA, hR'⟩, mem_biUnion.2 ⟨G₁.restrict U,
        restrict_mem_restrictions G₁ U, mem_biUnion.2 ⟨G.restrict U,
          mem_filter.2 ⟨restrict_mem_restrictions G U, hhyp⟩, hmem⟩⟩⟩)
    simp [hSW, hUW, hAW, Nat.lt_succ_of_le hR'W]

/-! ### The probability of one witness -/

private lemma two_rpow_pow (a : ℝ) (n : ℕ) : ((2 : ℝ) ^ a) ^ n = 2 ^ (a * n) := by
  rw [← rpow_natCast, ← rpow_mul (by norm_num)]

private lemma three_div_two_le_two_rpow : (3 / 2 : ℝ) ≤ 2 ^ (13 / 20 : ℝ) := by
  refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 20 ≠ 0)).1 ?_
  rw [two_rpow_pow]
  norm_num

omit [Fintype V] [DecidableEq V] in
/-- At most a `2 ^ (-#U / 10)` fraction of the subsets of `U` have at most `#U / 4` elements. -/
private lemma card_filter_four_mul_card_le (U : Finset V) :
    #{M ∈ U.powerset | 4 * #M ≤ #U} ≤ (2 : ℝ) ^ (-(#U / 10 : ℝ)) * 2 ^ #U := by
  have h : {M ∈ U.powerset | 4 * #M ≤ #U} ⊆ {M ∈ U.powerset | (#M : ℝ) ≤ #U / 4} := by
    refine monotone_filter_right _ ?_
    intro M _ hM
    rw [le_div_iff₀' (by norm_num)]
    exact_mod_cast hM
  grw [h, card_filter_card_le_le_rpow_mul_pow U (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]
  rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num), neg_neg,
    (by norm_num : (1 + 2⁻¹ : ℝ) = 3 / 2)]
  grw [three_div_two_le_two_rpow]
  rw [two_rpow_pow, ← rpow_natCast 2 #U, ← rpow_add two_pos, ← rpow_add two_pos]
  exact le_of_eq (by ring_nf)

/-- **Observation 6.6.** At most a `2 ^ (-(#U * #A / 10))` fraction of the graphs give every vertex
of `A` at most `#U / 4` neighbors in `U`. -/
private lemma card_lowDegreeGraphs_le (hAU : Disjoint A U) :
    #(lowDegreeGraphs U A) ≤
      (2 : ℝ) ^ (-(#U * #A / 10 : ℝ)) * Fintype.card (SimpleGraph V) := by
  classical
  have h := card_filter_nbrIn_mem_le hAU (P := fun _ ↦ True) (by simp)
    (fun _ _ ↦ filter_subset _ _) fun _ _ ↦ card_filter_four_mul_card_le U
  rw [two_rpow_pow, neg_mul, div_mul_eq_mul_div] at h
  simpa [lowDegreeGraphs, nbrIn_subset] using h

open scoped Classical in
/-- **Claims 6.11 and 6.12.** For each pair `G₀'`, `G₀` that satisfies the hypotheses of Lemma 5.1,
at most a `2 ^ (-(#U * #A / (32 * r)))` fraction of the graphs that agree with `G₀` on `U` make
every vertex of `A` a bad extension of `U`. -/
private lemma card_extensionSet_le (hr : 2 ≤ r) (hn : 2 ≤ n) (hnk : n ≤ k)
    {F : SimpleGraph (Fin n)} (hAU : Disjoint A U) (hU : r ^ (300 * k) ≤ (#U : ℝ)) {R' : ℕ}
    (hR' : R' ≤ p k r * #U / (2 ^ 10 * r)) {G₀' G₀ : SimpleGraph V}
    (hyp : ExtensionHyp k r F U R' G₀' G₀) :
    #(extensionSet k r F U A R' G₀' G₀) ≤
      (2 : ℝ) ^ (-(#U * #A / (32 * r) : ℝ)) * #{G : SimpleGraph V | G.restrict U = G₀} := by
  obtain ⟨hJ, hJ'⟩ := hyp
  have hkU : k ≤ #U := by exact_mod_cast (natCast_le_pow_mul hr k).trans hU
  rw [← div_mul_eq_mul_div, ← neg_mul, ← two_rpow_pow]
  refine card_filter_nbrIn_mem_le hAU (P := fun G ↦ G.restrict U = G₀)
    (𝒩 := fun v ↦ badNbrs k r F U v R' G₀' G₀) ?_ (fun _ _ ↦ filter_subset _ _) ?_
  · intro G G' h
    rw [restrict_eq_restrict_iff.2 h]
  · intro v hv
    rw [mul_comm]
    exact card_not_isJanson_extension_le (disjoint_left.1 hAU hv) hr hn hnk hkU rfl hU
      (Nat.cast_nonneg R') hR' F hJ hJ'

open scoped Classical in
/-- Every graph agrees on `U` with exactly one graph of `restrictions U`. -/
private lemma sum_card_restrict_eq (U : Finset V) :
    ∑ G₀ ∈ restrictions U, #{G : SimpleGraph V | G.restrict U = G₀} =
      Fintype.card (SimpleGraph V) := by
  rw [← card_univ, card_eq_sum_card_image (·.restrict (U : Set V)) univ, restrictions]

/-- The bound of `InducedRamsey.card_extensionSet_le`, summed over the graphs `G₀` on `U`. -/
private lemma card_extensionGraphs_le (hr : 2 ≤ r) (hn : 2 ≤ n) (hnk : n ≤ k)
    (F : SimpleGraph (Fin n)) (hAU : Disjoint A U) (hU : r ^ (300 * k) ≤ (#U : ℝ)) {R' : ℕ}
    (hR' : R' ≤ p k r * #U / (2 ^ 10 * r)) (G₀' : SimpleGraph V) :
    #(extensionGraphs k r F U A R' G₀') ≤
      (2 : ℝ) ^ (-(#U * #A / (32 * r) : ℝ)) * Fintype.card (SimpleGraph V) := by
  classical
  calc (#(extensionGraphs k r F U A R' G₀') : ℝ)
      ≤ ∑ G₀ ∈ restrictions U with ExtensionHyp k r F U R' G₀' G₀,
          (#(extensionSet k r F U A R' G₀' G₀) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ G₀ ∈ restrictions U with ExtensionHyp k r F U R' G₀' G₀,
          (2 : ℝ) ^ (-(#U * #A / (32 * r) : ℝ)) * #{G : SimpleGraph V | G.restrict U = G₀} := by
        gcongr with G₀ hG₀
        exact card_extensionSet_le hr hn hnk hAU hU hR' (mem_filter.1 hG₀).2
    _ ≤ ∑ G₀ ∈ restrictions U,
          (2 : ℝ) ^ (-(#U * #A / (32 * r) : ℝ)) * #{G : SimpleGraph V | G.restrict U = G₀} := by
        gcongr
        exact filter_subset _ _
    _ = (2 : ℝ) ^ (-(#U * #A / (32 * r) : ℝ)) * Fintype.card (SimpleGraph V) := by
        rw [← mul_sum, ← Nat.cast_sum, sum_card_restrict_eq]

/-! ### The number of witnesses -/

/-- At most `2 ^ (16 * δ ^ 2 * N ^ 2)` graphs are induced on a set `U` with `#U ≤ 4 * δ * N`. -/
private lemma card_restrictions_le {N : ℝ} (hU : #U ≤ 4 * (δ r * N)) :
    #(restrictions U) ≤ (2 : ℝ) ^ (16 * (δ r ^ 2 * N ^ 2)) := by
  classical
  have hN : 0 ≤ 4 * (δ r * N) := (Nat.cast_nonneg _).trans hU
  calc (#(restrictions U) : ℝ) ≤ 2 ^ (#U * #U) := by exact_mod_cast card_image_restrict_le U
    _ = (2 : ℝ) ^ (#U * #U : ℝ) := by rw [← rpow_natCast, Nat.cast_mul]
    _ ≤ 2 ^ (4 * (δ r * N) * (4 * (δ r * N))) := by
        gcongr
        norm_num
    _ = 2 ^ (16 * (δ r ^ 2 * N ^ 2)) := by ring_nf

private lemma two_rpow_five_mul (n : ℕ) : (2 : ℝ) ^ (5 * n : ℝ) = (32 ^ n : ℕ) := by
  rw [rpow_mul (by norm_num), rpow_natCast]
  norm_num

omit [Fintype V] in
/-- There are at most `2 ^ (5 * #W)` witnesses of the first kind. -/
private lemma card_lowDegreeWitnesses_le (r : ℕ) (W : Finset V) :
    #(lowDegreeWitnesses r W) ≤ (2 : ℝ) ^ (5 * #W : ℝ) := by
  rw [two_rpow_five_mul, Nat.cast_le]
  grw [lowDegreeWitnesses, card_filter_le]
  simp only [card_product, card_powerset, ← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) _

omit [Fintype V] in
/-- There are at most `2 ^ (5 * #W)` witnesses of the second kind when `r ≤ #W`. -/
private lemma card_extensionWitnesses_le (k : ℕ) (hrW : r ≤ #W) :
    #(extensionWitnesses k r W) ≤ (2 : ℝ) ^ (5 * #W : ℝ) := by
  rw [two_rpow_five_mul, Nat.cast_le]
  grw [extensionWitnesses, card_filter_le]
  simp only [card_product, card_powerset, card_univ, Fintype.card_fin, card_range]
  have h : #W + 1 ≤ 2 ^ #W := Nat.lt_two_pow_self
  grw [(by grind : r ≤ 2 ^ #W), h]
  simp only [← mul_pow]
  norm_num

/-! ### The union bound -/

/-- The union bound over the witnesses of the first kind. -/
private lemma card_biUnion_lowDegreeGraphs_le [DecidableEq (SimpleGraph V)] (hr : 2 ≤ r) :
    #((lowDegreeWitnesses r W).biUnion fun (_, U, A) ↦ lowDegreeGraphs U A) ≤
      (2 : ℝ) ^ (5 * #W : ℝ) * (2 ^ (-(#W ^ 2 / (2 ^ 7 * r ^ 85) : ℝ)) *
        Fintype.card (SimpleGraph V)) := by
  refine card_le_mul_of_subset_biUnion (by positivity) subset_rfl (card_lowDegreeWitnesses_le r W)
    ?_
  rintro ⟨S, U, A⟩ hmem
  obtain ⟨-, hAU, hS, hU, hA⟩ := mem_filter.1 hmem
  grw [card_lowDegreeGraphs_le hAU, sq_div_le_mul_div_ten (by exact_mod_cast hr : (2 : ℝ) ≤ r)
    (Nat.cast_nonneg #W) hU hA hS]
  norm_num

/-- The union bound over the witnesses of the second kind and the graphs on `U`. -/
private lemma card_biUnion_extensionGraphs_le [DecidableEq (SimpleGraph V)] (hr : 2 ≤ r)
    {s : Fin r → ℕ} (hs : ∀ i, s i ≤ k) (hs₂ : ∀ i, 2 ≤ s i) (H : ∀ i, SimpleGraph (Fin (s i)))
    (hδW : r ^ (300 * k) ≤ δ r * #W) (hrW : r ≤ #W) :
    #((extensionWitnesses k r W).biUnion fun (_, U, A, ℓ, R') ↦
        (restrictions U).biUnion (extensionGraphs k r (H ℓ) U A R')) ≤
      (2 : ℝ) ^ (5 * #W : ℝ) * (2 ^ (16 * (δ r ^ 2 * #W ^ 2)) *
        (2 ^ (-(#W ^ 2 / (2 ^ 7 * r ^ 85) : ℝ)) * Fintype.card (SimpleGraph V))) := by
  refine card_le_mul_of_subset_biUnion (by positivity) subset_rfl
    (card_extensionWitnesses_le k hrW) ?_
  rintro ⟨S, U, A, ℓ, R'⟩ hmem
  obtain ⟨-, hAU, hS, hU, hU₄, hA, hR'⟩ := mem_filter.1 hmem
  refine card_le_mul_of_subset_biUnion (by positivity) subset_rfl (card_restrictions_le hU₄) ?_
  intro G₀' _
  grw [card_extensionGraphs_le hr (hs₂ ℓ) (hs ℓ) (H ℓ) hAU (hδW.trans hU) hR' G₀',
    sq_div_le_mul_div (by exact_mod_cast hr : (2 : ℝ) ≤ r) (Nat.cast_nonneg #W) hU hA hS]
  norm_num

/-- The two union bounds add up to at most `2 ^ (-D) * X` if `1 + 5 * N + 17 * D ≤ E`. -/
private lemma two_rpow_add_two_rpow_le {N D E X : ℝ} (hD : 0 ≤ D) (hX : 0 ≤ X)
    (h : 1 + 5 * N + 17 * D ≤ E) :
    2 ^ (5 * N) * (2 ^ (-E) * X) + 2 ^ (5 * N) * (2 ^ (16 * D) * (2 ^ (-E) * X)) ≤
      2 ^ (-D) * X := by
  have hD' : (1 : ℝ) ≤ 2 ^ (16 * D) := Real.one_le_rpow (by norm_num) (by positivity)
  calc 2 ^ (5 * N) * (2 ^ (-E) * X) + 2 ^ (5 * N) * (2 ^ (16 * D) * (2 ^ (-E) * X))
      ≤ 2 ^ (5 * N) * (2 ^ (16 * D) * (2 ^ (-E) * X)) +
          2 ^ (5 * N) * (2 ^ (16 * D) * (2 ^ (-E) * X)) := by
        gcongr _ * ?_ + _
        exact le_mul_of_one_le_left (by positivity) hD'
    _ = 2 ^ (1 + 5 * N + 16 * D + -E) * X := by
        rw [rpow_add two_pos, rpow_add two_pos, rpow_add two_pos, rpow_one]
        ring
    _ ≤ 2 ^ (-D) * X := by
        gcongr
        · norm_num
        · linarith

open scoped Classical in
/-- The key lemma when every `H i` has at least two vertices. -/
private lemma card_isBad_isInductive_le_of_two_le (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs : ∀ i, s i ≤ k) (hs₂ : ∀ i, 2 ≤ s i) (H : ∀ i, SimpleGraph (Fin (s i)))
    (hW : r ^ (300 * k + 50) ≤ (#W : ℝ)) :
    #{G : SimpleGraph V | IsBad r k H G W ∧ IsInductive r k s G W} ≤
      (2 : ℝ) ^ (-(δ r ^ 2 * #W ^ 2)) * Fintype.card (SimpleGraph V) := by
  have hk : 2 ≤ k := (hs₂ ⟨0, by grind⟩).trans (hs _)
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast (by grind : 1 ≤ r)
  have hrW : r ≤ #W := by exact_mod_cast (le_self_pow₀ hr₁ (by grind)).trans hW
  have hW₉₆ : r ^ 96 ≤ (#W : ℝ) := (pow_le_pow_right₀ hr₁ (by grind)).trans hW
  grw [filter_isBad_isInductive_subset hr (by grind) (by grind) H hW, card_union_le]
  rw [Nat.cast_add]
  grw [card_biUnion_lowDegreeGraphs_le hr,
    card_biUnion_extensionGraphs_le hr hs hs₂ H (pow_mul_le_δ_mul (by grind) hW) hrW]
  exact two_rpow_add_two_rpow_le (by positivity) (by positivity)
    (add_le_sq_div (by exact_mod_cast hr) hW₉₆)

open scoped Classical in
/-- **Lemma 2.6** (the key lemma). Let `2 ≤ r`, let `H i` be graphs on `s i ≤ k` vertices and let
`W` be a set of at least `r ^ (300 * (k + ∑ i, s i))` vertices. At most a
`2 ^ (-(δ ^ 2 * #W ^ 2))` fraction of the graphs `G` on `V` satisfy `G[W] ∈ 𝓑(H) ∩ 𝓔(s)`. -/
lemma card_isBad_isInductive_le (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, s i ≤ k)
    (H : ∀ i, SimpleGraph (Fin (s i))) (hW : r ^ (300 * (k + ∑ i, s i)) ≤ (#W : ℝ)) :
    #{G : SimpleGraph V | IsBad r k H G W ∧ IsInductive r k s G W} ≤
      (2 : ℝ) ^ (-(δ r ^ 2 * #W ^ 2)) * Fintype.card (SimpleGraph V) := by
  by_cases hs₂ : ∀ i, 2 ≤ s i
  · exact card_isBad_isInductive_le_of_two_le hr hs hs₂ H
      (pow_mul_add_fifty_le (by grind) (by grind [two_mul_le_sum hs₂]) hW)
  · push Not at hs₂
    obtain ⟨i, hi⟩ := hs₂
    have hW₀ : W.Nonempty := card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hW))
    rw [filter_eq_empty_iff.2, card_empty, Nat.cast_zero]
    · positivity
    · rintro G - ⟨⟨c, hc⟩, -⟩
      exact hc i (isJanson_induce_inducedCopies_of_le_one (by grind) _ hW₀)

end InducedRamsey

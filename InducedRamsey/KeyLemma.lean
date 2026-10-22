/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension
public import InducedRamsey.KeyLemma.Witness

/-!
# The key lemma

Lemma 2.6 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. The events `InducedRamsey.IsBad` and
`InducedRamsey.IsInductive` are defined in `InducedRamsey.KeyLemma.Events`.

The key lemma bounds the number of graphs on `V` for which both events hold by
`2 ^ (-δ² |W|²)` times the number of all graphs on `V`. Every such graph has a witness
(`InducedRamsey.exists_witness`): sets `S`, `U` and `A`, and either every vertex of `A` has few
neighbours in `U`, or every vertex of `A` is a bad extension of `U` in the sense of Lemma 5.1.
The graphs with a witness of each kind are `InducedRamsey.lowDegreeGraphs` and
`InducedRamsey.extensionGraphs`. The neighbourhoods in `U` of the vertices of `A` are independent
(`SimpleGraph.card_filter_nbrIn_mem_le`), so each witness occurs with probability at most
`2 ^ (-|U| |A| / (32 r))`, and a union bound over the witnesses proves the lemma. The exponent
`|U| |A| / (32 r)` is at least `|W|² / (2⁷ r⁸⁵)`, which beats the `2 ^ (5 |W| + 16 δ² |W|²)`
choices of the witness.
-/

@[expose] public section

open Finset SimpleGraph Real
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma two_rpow_pow (a : ℝ) (n : ℕ) : ((2 : ℝ) ^ a) ^ n = 2 ^ (a * n) := by
  rw [← rpow_natCast, ← rpow_mul (by norm_num)]

/-! ### The graphs with a witness -/

open scoped Classical in
/-- The graphs `G.restrict U` that a graph on `V` induces on `U`. -/
noncomputable def restrictions (U : Finset V) : Finset (SimpleGraph V) :=
  univ.image fun G : SimpleGraph V ↦ G.restrict U

lemma restrict_mem_restrictions (G : SimpleGraph V) (U : Finset V) :
    G.restrict U ∈ restrictions U := by
  classical
  simp [restrictions]

open scoped Classical in
/-- The witnesses `(S, U, A)` of the first kind in `InducedRamsey.exists_witness`. -/
noncomputable def lowDegreeWitnesses (r : ℕ) (W : Finset V) :
    Finset (Finset V × Finset V × Finset V) :=
  (W.powerset ×ˢ W.powerset ×ˢ W.powerset).filter fun (S, U, A) ↦ Disjoint A U ∧
    δ r * #W ≤ #U ∧ (#S : ℝ) / 2 ≤ #A ∧ (#W : ℝ) / r ^ 33 ≤ #S

open scoped Classical in
/-- The graphs in which every vertex of `A` has at most `|U| / 4` neighbours in `U`. -/
noncomputable def lowDegreeGraphs (U A : Finset V) : Finset (SimpleGraph V) :=
  {G | ∀ v ∈ A, G.nbrIn U v ∈ U.powerset.filter fun M ↦ 4 * #M ≤ #U}

open scoped Classical in
/-- The witnesses `(S, U, A, ℓ, R')` of the second kind in `InducedRamsey.exists_witness`. -/
noncomputable def extensionWitnesses (k r : ℕ) (W : Finset V) :
    Finset (Finset V × Finset V × Finset V × Fin r × ℕ) :=
  (W.powerset ×ˢ W.powerset ×ˢ W.powerset ×ˢ (univ : Finset (Fin r)) ×ˢ range (#W + 1)).filter
    fun (S, U, A, _, R') ↦ Disjoint A U ∧ δ r * #W ≤ #U ∧ (#U : ℝ) ≤ 4 * (δ r * #W) ∧
      (#S : ℝ) / (4 * r) ≤ #A ∧ (#W : ℝ) / r ^ 33 ≤ #S ∧ (R' : ℝ) ≤ p k r * #U / (2 ^ 10 * r)

open scoped Classical in
/-- The graphs in which every vertex of `A` is a bad extension of `U` for Lemma 5.1, for some pair
`G₀'`, `G₀` of graphs on `U` satisfying its hypotheses. -/
noncomputable def extensionGraphs (k r : ℕ) {n : ℕ} (F : SimpleGraph (Fin n)) (U A : Finset V)
    (R' : ℕ) : Finset (SimpleGraph V) :=
  (restrictions U).biUnion fun G₀' ↦
    ((restrictions U).filter fun G₀ ↦ ExtensionHyp k r F U R' G₀' G₀).biUnion fun G₀ ↦
      extensionSet k r F U A R' G₀' G₀

open scoped Classical in
/-- **Claims 6.8–6.10.** Every graph `G` with `G[W] ∈ 𝓑(H) ∩ 𝓔(s)` has a witness of one of the
two kinds. -/
lemma filter_isBad_isInductive_subset {r k : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs : ∀ i, s i ≤ k) (hs2 : ∀ i, 2 ≤ s i) (H : ∀ i, SimpleGraph (Fin (s i))) (W : Finset V)
    (hW : (r : ℝ) ^ (300 * (k + ∑ i, s i)) ≤ #W) :
    ({G : SimpleGraph V | IsBad r k H G W ∧ IsInductive r k s G W} : Finset _) ⊆
      (lowDegreeWitnesses r W).biUnion (fun (_, U, A) ↦ lowDegreeGraphs U A) ∪
        (extensionWitnesses k r W).biUnion fun (_, U, A, ℓ, R') ↦
          extensionGraphs k r (H ℓ) U A R' := by
  intro G hG
  obtain ⟨hbad, hind⟩ := (mem_filter.1 hG).2
  obtain ⟨S, U, A, hSW, hUW, hAW, hAU, hS, hUδ, hU4, hcase⟩ :=
    exists_witness hr hs hs2 H W hW hbad hind
  rcases hcase with ⟨hA, hlow⟩ | ⟨hA, ℓ, R', hR'W, hR', G₁, hhyp, hmem⟩
  · refine mem_union_left _ (mem_biUnion.2 ⟨(S, U, A), mem_filter.2 ⟨?_, hAU, hUδ, hA, hS⟩,
      mem_filter.2 ⟨mem_univ _, hlow⟩⟩)
    simp [hSW, hUW, hAW]
  · refine mem_union_right _ (mem_biUnion.2 ⟨(S, U, A, ℓ, R'),
      mem_filter.2 ⟨?_, hAU, hUδ, hU4, hA, hS, hR'⟩, mem_biUnion.2 ⟨G₁.restrict U,
        restrict_mem_restrictions G₁ U, mem_biUnion.2 ⟨G.restrict U,
          mem_filter.2 ⟨restrict_mem_restrictions G U, hhyp⟩, hmem⟩⟩⟩)
    simp [hSW, hUW, hAW, Nat.lt_succ_of_le hR'W]

open scoped Classical in
/-- If some `H i` has at most one vertex, then no graph satisfies `G[W] ∈ 𝓑(H)`. -/
lemma filter_isBad_isInductive_eq_empty {r k : ℕ} {s : Fin r → ℕ}
    (H : ∀ i, SimpleGraph (Fin (s i))) {W : Finset V} (hW : W.Nonempty) {i : Fin r}
    (hi : s i ≤ 1) :
    ({G : SimpleGraph V | IsBad r k H G W ∧ IsInductive r k s G W} : Finset _) = ∅ :=
  filter_eq_empty_iff.2 fun _ _ ⟨⟨_, hc⟩, _⟩ ↦
    hc i (isJanson_induce_inducedCopies_of_le_one hi _ hW)

/-! ### Counting the graphs with a witness of each kind -/

open scoped Classical in
/-- **Observation 6.6.** At most a `2 ^ (-|U| |A| / 10)` fraction of the graphs give every vertex
of `A` at most `|U| / 4` neighbours in `U`. -/
lemma card_lowDegreeGraphs_le {U A : Finset V} (hAU : Disjoint A U) :
    (#(lowDegreeGraphs U A) : ℝ) ≤
      2 ^ (-(1 / 10 : ℝ) * #U * #A) * Fintype.card (SimpleGraph V) := by
  have h := card_filter_nbrIn_mem_le hAU (fun _ ↦ True) (by simp)
    (fun _ ↦ U.powerset.filter fun M ↦ 4 * #M ≤ #U) (fun _ _ ↦ filter_subset _ _)
    fun _ _ ↦ card_filter_four_mul_card_le U
  rw [two_rpow_pow, two_rpow_pow] at h
  simpa [lowDegreeGraphs] using h

open scoped Classical in
/-- **Claims 6.11 and 6.12.** For each pair `G₀'`, `G₀` satisfying the hypotheses of Lemma 5.1,
at most a `2 ^ (-|U| |A| / (32 r))` fraction of the graphs that agree with `G₀` on `U` make every
vertex of `A` a bad extension of `U`. -/
lemma card_extensionSet_le {r k n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) (hnk : n ≤ k)
    {F : SimpleGraph (Fin n)} {U A : Finset V} (hAU : Disjoint A U) (hkU : k ≤ #U)
    (hU : (r : ℝ) ^ (300 * k) ≤ #U) {R' : ℕ} (hR' : (R' : ℝ) ≤ p k r * #U / (2 ^ 10 * r))
    {G₀' G₀ : SimpleGraph V} (hyp : ExtensionHyp k r F U R' G₀' G₀) :
    (#(extensionSet k r F U A R' G₀' G₀) : ℝ) ≤
      2 ^ (-(#U / (32 * r) : ℝ) * #A) * #{G : SimpleGraph V | G.restrict U = G₀} := by
  rw [← two_rpow_pow]
  refine card_filter_nbrIn_mem_le hAU (fun G ↦ G.restrict U = G₀)
    (fun G G' h ↦ by simp only [restrict_eq_restrict_iff.2 h])
    (fun v ↦ badNbrs k r F U v R' G₀' G₀) (fun _ _ ↦ filter_subset _ _) ?_
  intro v hv
  rw [mul_comm]
  exact card_not_isJanson_extension_le (disjoint_left.1 hAU hv) hr hn hnk hkU rfl hU
    (Nat.cast_nonneg R') hR' F hyp.1 hyp.2

open scoped Classical in
/-- The number of graphs that agree with some `G₀` on `U`, summed over the restrictions `G₀`, is
the number of all graphs. -/
lemma sum_card_restrict_eq (U : Finset V) :
    ∑ G₀ ∈ restrictions U, #{G : SimpleGraph V | G.restrict U = G₀} =
      Fintype.card (SimpleGraph V) := by
  rw [← card_univ, card_eq_sum_card_image (·.restrict (U : Set V)) univ, restrictions]

open scoped Classical in
/-- Summing the bound of `InducedRamsey.card_extensionSet_le` over the pairs `G₀'`, `G₀`. -/
lemma card_extensionGraphs_le {r k n : ℕ} (hr : 2 ≤ r) (hn : 2 ≤ n) (hnk : n ≤ k)
    (F : SimpleGraph (Fin n)) {U A : Finset V} (hAU : Disjoint A U) (hkU : k ≤ #U)
    (hU : (r : ℝ) ^ (300 * k) ≤ #U) {R' : ℕ} (hR' : (R' : ℝ) ≤ p k r * #U / (2 ^ 10 * r)) :
    (#(extensionGraphs k r F U A R') : ℝ) ≤
      #(restrictions U) * (2 ^ (-(#U / (32 * r) : ℝ) * #A) * Fintype.card (SimpleGraph V)) := by
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  refine (sum_le_card_nsmul _ _ ((2 : ℝ) ^ (-(#U / (32 * r) : ℝ) * #A) *
    Fintype.card (SimpleGraph V)) ?_).trans (nsmul_eq_mul ..).le
  intro G₀' _
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  refine (sum_le_sum fun G₀ hG₀ ↦ card_extensionSet_le hr hn hnk hAU hkU hU hR'
    (mem_filter.1 hG₀).2).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans ?_
  rw [← mul_sum, ← Nat.cast_sum, sum_card_restrict_eq U]

open scoped Classical in
/-- At most `2 ^ (16 δ² N²)` graphs are induced on a set `U` with `|U| ≤ 4 δ N`. -/
lemma card_restrictions_le {U : Finset V} {r : ℕ} {N : ℝ} (hU : (#U : ℝ) ≤ 4 * (δ r * N)) :
    (#(restrictions U) : ℝ) ≤ 2 ^ (16 * (δ r ^ 2 * N ^ 2)) := by
  refine (Nat.cast_le.2 (card_image_restrict_le U)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast]
  refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg #U : (0 : ℝ) ≤ #U)]

/-- `2 ^ (-(u / c) a) ≤ 2 ^ (-θ)` when `θ ≤ u a / c`. -/
lemma rpow_neg_div_mul_le {u a c θ : ℝ} (hθ : θ ≤ u * a / c) :
    (2 : ℝ) ^ (-(u / c) * a) ≤ 2 ^ (-θ) :=
  rpow_le_rpow_of_exponent_le (by norm_num) (by rw [neg_mul, div_mul_eq_mul_div]; linarith)

open scoped Classical in
/-- There are at most `2 ^ (5 |W|)` witnesses of the first kind. -/
lemma two_rpow_five_mul (n : ℕ) : (2 : ℝ) ^ (5 * (n : ℝ)) = ((32 ^ n : ℕ) : ℝ) := by
  rw [rpow_mul (by norm_num), rpow_natCast]
  norm_num

omit [Fintype V] in
open scoped Classical in
/-- There are at most `2 ^ (5 |W|)` witnesses of the first kind. -/
lemma card_lowDegreeWitnesses_le (r : ℕ) (W : Finset V) :
    (#(lowDegreeWitnesses r W) : ℝ) ≤ 2 ^ (5 * (#W : ℝ)) := by
  rw [two_rpow_five_mul, Nat.cast_le]
  refine (card_filter_le _ _).trans ?_
  simp only [card_product, card_powerset]
  rw [(by norm_num : 32 = 2 ^ 5), ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by grind)

omit [Fintype V] in
open scoped Classical in
/-- There are at most `2 ^ (5 |W|)` witnesses of the second kind when `r ≤ |W|`. -/
lemma card_extensionWitnesses_le (k : ℕ) {r : ℕ} {W : Finset V} (hrW : r ≤ #W) :
    (#(extensionWitnesses k r W) : ℝ) ≤ 2 ^ (5 * (#W : ℝ)) := by
  rw [two_rpow_five_mul, Nat.cast_le]
  refine (card_filter_le _ _).trans ?_
  simp only [card_product, card_powerset, card_univ, Fintype.card_fin, card_range]
  calc 2 ^ #W * (2 ^ #W * (2 ^ #W * (r * (#W + 1))))
      ≤ 2 ^ #W * (2 ^ #W * (2 ^ #W * (2 ^ #W * 2 ^ #W))) := by
        gcongr
        exacts [hrW.trans Nat.lt_two_pow_self.le, Nat.lt_two_pow_self]
    _ = 32 ^ #W := by rw [(by norm_num : 32 = 2 ^ 5), ← pow_mul]; ring

open scoped Classical in
/-- **Observation 6.6** with the union bound over the witnesses of the first kind. -/
lemma card_biUnion_lowDegreeGraphs_le {r : ℕ} (hr : 2 ≤ r) {W : Finset V} :
    (#((lowDegreeWitnesses r W).biUnion fun (_, U, A) ↦ lowDegreeGraphs U A) : ℝ) ≤
      2 ^ (5 * (#W : ℝ)) * (2 ^ (-((#W : ℝ) ^ 2 / (2 ^ 7 * r ^ 85))) *
        Fintype.card (SimpleGraph V)) := by
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  refine (sum_le_card_nsmul _ _ ((2 : ℝ) ^ (-((#W : ℝ) ^ 2 / (2 ^ 7 * r ^ 85))) *
    Fintype.card (SimpleGraph V)) ?_).trans ?_
  · rintro ⟨S, U, A⟩ hmem
    obtain ⟨-, hAU, hU, hA, hS⟩ := mem_filter.1 hmem
    refine (card_lowDegreeGraphs_le hAU).trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (by norm_num) ?_) (Nat.cast_nonneg _))
    have := sq_div_le_mul_div_ten (by exact_mod_cast hr : (2 : ℝ) ≤ r) (Nat.cast_nonneg #W) hU
      hA hS
    linarith
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_lowDegreeWitnesses_le r W) (by positivity)

open scoped Classical in
/-- **Claims 6.11 and 6.12** with the union bound over the witnesses of the second kind. -/
lemma card_biUnion_extensionGraphs_le {r k : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs : ∀ i, s i ≤ k) (hs2 : ∀ i, 2 ≤ s i) (H : ∀ i, SimpleGraph (Fin (s i)))
    {W : Finset V} (hδN : (r : ℝ) ^ (300 * k) ≤ δ r * #W) (hrW : r ≤ #W) :
    (#((extensionWitnesses k r W).biUnion fun (_, U, A, ℓ, R') ↦
        extensionGraphs k r (H ℓ) U A R') : ℝ) ≤
      2 ^ (5 * (#W : ℝ)) * (2 ^ (16 * (δ r ^ 2 * (#W : ℝ) ^ 2)) *
        (2 ^ (-((#W : ℝ) ^ 2 / (2 ^ 7 * r ^ 85))) * Fintype.card (SimpleGraph V))) := by
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  refine (sum_le_card_nsmul _ _ ((2 : ℝ) ^ (16 * (δ r ^ 2 * (#W : ℝ) ^ 2)) *
    ((2 : ℝ) ^ (-((#W : ℝ) ^ 2 / (2 ^ 7 * r ^ 85))) * Fintype.card (SimpleGraph V))) ?_).trans ?_
  · rintro ⟨S, U, A, ℓ, R'⟩ hmem
    obtain ⟨-, hAU, hU, hU4, hA, hS, hR'⟩ := mem_filter.1 hmem
    have hUpow : (r : ℝ) ^ (300 * k) ≤ #U := hδN.trans hU
    refine (card_extensionGraphs_le hr (hs2 ℓ) (hs ℓ) (H ℓ) hAU
      (by exact_mod_cast (natCast_le_pow_mul hr k).trans hUpow) hUpow hR').trans ?_
    exact mul_le_mul (card_restrictions_le hU4) (mul_le_mul_of_nonneg_right (rpow_neg_div_mul_le
      (sq_div_le_mul_div (by exact_mod_cast hr) (Nat.cast_nonneg _) hU hA hS)) (Nat.cast_nonneg _))
      (by positivity) (by positivity)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_extensionWitnesses_le k hrW) (by positivity)

/-- The final arithmetic of the key lemma: `2 ^ (5N) θ' + 2 ^ (5N) 2 ^ (16 δ² N²) θ'` is at most
`2 ^ (-δ² N²)`, where `θ' = 2 ^ (-N² / (2⁷ r⁸⁵))` and `N ≥ r ^ 96`. -/
lemma add_rpow_le {r : ℕ} (hr : 2 ≤ r) {N X : ℝ} (hN : (r : ℝ) ^ 96 ≤ N) (hX : 0 ≤ X) :
    2 ^ (5 * N) * (2 ^ (-(N ^ 2 / (2 ^ 7 * r ^ 85))) * X) +
        2 ^ (5 * N) * (2 ^ (16 * (δ r ^ 2 * N ^ 2)) * (2 ^ (-(N ^ 2 / (2 ^ 7 * r ^ 85))) * X)) ≤
      2 ^ (-(δ r ^ 2 * N ^ 2)) * X := by
  have hkey := add_le_sq_div (by exact_mod_cast hr : (2 : ℝ) ≤ r) hN
  have h1 : (1 : ℝ) ≤ 2 ^ (16 * (δ r ^ 2 * N ^ 2)) := Real.one_le_rpow (by norm_num) (by positivity)
  calc 2 ^ (5 * N) * (2 ^ (-(N ^ 2 / (2 ^ 7 * r ^ 85))) * X) +
        2 ^ (5 * N) * (2 ^ (16 * (δ r ^ 2 * N ^ 2)) * (2 ^ (-(N ^ 2 / (2 ^ 7 * r ^ 85))) * X))
      ≤ 2 ^ (1 + 5 * N + 16 * (δ r ^ 2 * N ^ 2) + -(N ^ 2 / (2 ^ 7 * r ^ 85))) * X := by
        rw [rpow_add two_pos, rpow_add two_pos, rpow_add two_pos, rpow_one]
        nlinarith [mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (5 * N))
          (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(N ^ 2 / (2 ^ 7 * r ^ 85))))) hX]
    _ ≤ 2 ^ (-(δ r ^ 2 * N ^ 2)) * X := by
        refine mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) ?_) hX
        unfold δ
        linarith

open scoped Classical in
/-- **Lemma 2.6** (the key lemma). Let `r ≥ 2`, let `H i` be graphs on `s i ≤ k` vertices and
let `W` be a set of at least `r ^ (300 (k + t))` vertices, where `t = ∑ s i`. At most a
`2 ^ (-δ² |W|²)` fraction of the graphs `G` on `V` satisfy `G[W] ∈ 𝓑(H) ∩ 𝓔(s)`. -/
theorem card_isBad_isInductive_le {r k : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, s i ≤ k)
    (H : ∀ i, SimpleGraph (Fin (s i))) (W : Finset V)
    (hW : (r : ℝ) ^ (300 * (k + ∑ i, s i)) ≤ #W) :
    (#{G : SimpleGraph V | IsBad r k H G W ∧ IsInductive r k s G W} : ℝ) ≤
      2 ^ (-(δ r ^ 2 * #W ^ 2)) * Fintype.card (SimpleGraph V) := by
  have hWpos : (0 : ℝ) < #W := lt_of_lt_of_le (by positivity) hW
  by_cases hs2 : ∀ i, 2 ≤ s i
  swap
  · push Not at hs2
    obtain ⟨i, hi⟩ := hs2
    rw [filter_isBad_isInductive_eq_empty H (card_pos.1 (by exact_mod_cast hWpos))
      (by grind : s i ≤ 1), card_empty, Nat.cast_zero]
    positivity
  have hN := pow_mul_add_fifty_le (by grind) ((by grind : 1 ≤ 2 * r).trans (two_mul_le_sum hs2)) hW
  have hN96 : (r : ℝ) ^ 96 ≤ #W := (pow_le_pow_right₀ (by exact_mod_cast (by grind : 1 ≤ r))
    (by grind [hs2 ⟨0, by grind⟩, hs ⟨0, by grind⟩])).trans hN
  have hrW : r ≤ #W := Nat.cast_le.1
    ((le_self_pow₀ (by exact_mod_cast (by grind : 1 ≤ r)) (by norm_num)).trans hN96)
  refine (Nat.cast_le.2 ((card_le_card (filter_isBad_isInductive_subset hr hs hs2 H W hW)).trans
    (card_union_le _ _))).trans ?_
  push_cast
  exact (add_le_add (card_biUnion_lowDegreeGraphs_le hr)
    (card_biUnion_extensionGraphs_le hr hs hs2 H (pow_mul_le_δ_mul (by grind) hN) hrW)).trans
    (add_rpow_le hr hN96 (Nat.cast_nonneg _))

end InducedRamsey

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.UpperBound

/-!
# Induced Ramsey graphs that are universal in one colour

Theorem 1.2 of *Induced Ramsey graphs that are universal in one colour*: for `r ≥ 2` and
`n ≥ r ^ (1500 r k)`, all but a `2 ^ (-n)` fraction of the graphs on `n` vertices have the
following property. In every colouring of their edges with `r` colours, a single colour contains
a monochromatic induced copy of every graph on at most `k` vertices.

The key lemma of Aragão, Campos, Dahia, Filipe and Marciano,
`InducedRamsey.card_isBad_isInductive_le`, is stated for tuples `H` of possibly different graphs,
and so is Claim 2.9,
`InducedRamsey.exists_isBad_isInductive`. A union bound over the sets `W` and the tuples of graphs
on at most `k` vertices shows that at most a `2 ^ (-n)` fraction of the graphs on `n` vertices lie
in `𝓑(H)` for some tuple `H` (Theorem 3.2). If in some colouring every colour `i` misses a graph
`H i`, then the graph lies in `𝓑(H)`.

* `InducedRamsey.card_exists_isBad_mul_le`: Theorem 3.2.
* `SimpleGraph.card_not_inducedArrowsUniversal_mul_le`: Theorem 1.2.
* `SimpleGraph.exists_inducedArrowsUniversal`: some graph on `r ^ (1500 r k)` vertices has the
  property of Theorem 1.2.
-/

@[expose] public section

open Finset Real SimpleGraph

namespace InducedRamsey

/-- `3 ≤ δ ^ (4 r k + 2) n` for `n ≥ r ^ (1500 r k)`. -/
lemma three_le_δ_pow_mul {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r ^ (1500 * r * k) ≤ n) :
    3 ≤ δ r ^ (4 * r * k + 2) * n := by
  have h : 3 * r ^ (50 * (4 * r * k + 2)) ≤ n :=
    calc 3 * r ^ (50 * (4 * r * k + 2)) ≤ r ^ 2 * r ^ (50 * (4 * r * k + 2)) := by
          gcongr
          nlinarith
      _ = r ^ (200 * r * k + 102) := by ring
      _ ≤ n := (Nat.pow_le_pow_right (by grind) (by nlinarith)).trans hn
  have : (0 : ℝ) < r := by exact_mod_cast (by grind : 0 < r)
  unfold δ
  rw [one_div, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast h

/-- `r ^ (1400 r k) ≤ δ ^ (2 r k) n` for `n ≥ r ^ (1500 r k)`. -/
lemma pow_le_δ_pow_mul {r k n : ℕ} (hr : 1 ≤ r) (hn : r ^ (1500 * r * k) ≤ n) :
    (r : ℝ) ^ (1400 * r * k) ≤ δ r ^ (2 * r * k) * n := by
  rw [← δ_pow_mul_pow hr k]
  gcongr
  · exact pow_nonneg (δ_pos hr).le _
  · exact_mod_cast hn

/-- `2 ^ (3 n) 2 ^ (-δ ^ (4 r k + 2) n²) ≤ 1` for `n ≥ r ^ (1500 r k)`. -/
lemma two_pow_mul_two_rpow_neg_le_one {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : r ^ (1500 * r * k) ≤ n) :
    (2 : ℝ) ^ (3 * n) * 2 ^ (-(δ r ^ (4 * r * k + 2) * n ^ 2)) ≤ 1 := by
  rw [← rpow_natCast 2 (3 * n), ← rpow_add two_pos]
  refine rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
  push_cast
  nlinarith [three_le_δ_pow_mul hr hk hn, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The choices of sizes `s i ≤ k` and graphs `H i` on `Fin (s i)`, for `r` colours, number at
most `(k + 1) ^ r 2 ^ (k² r) ≤ 2 ^ n` for `n ≥ r ^ (1500 r k)`. -/
lemma pow_mul_pow_le_two_pow {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : r ^ (1500 * r * k) ≤ n) :
    (k + 1) ^ r * (2 ^ (k * k)) ^ r ≤ 2 ^ n := by
  have hkr : k < r ^ k := Nat.lt_pow_self (by grind)
  have hN : r * k * (k + 1) ≤ n :=
    calc r * k * (k + 1) ≤ r * r ^ k * r ^ k := by gcongr; grind
      _ = r ^ (2 * k + 1) := by ring
      _ ≤ r ^ (1500 * r * k) := Nat.pow_le_pow_right (by grind) (by nlinarith)
      _ ≤ n := hn
  calc (k + 1) ^ r * (2 ^ (k * k)) ^ r ≤ (2 ^ k) ^ r * (2 ^ (k * k)) ^ r := by
        gcongr
        exact k.lt_two_pow_self
    _ = 2 ^ (r * k * (k + 1)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hN

open scoped Classical in
/-- The key lemma for one choice of sizes `s i ≤ k`, graphs `H i` and a set `W` of at least
`δ ^ (2 r k) n` vertices of `Fin n`, where `n ≥ r ^ (1500 r k)`. -/
lemma card_isBad_isInductive_le_two_rpow {r k n : ℕ} (hr : 2 ≤ r) (hn : r ^ (1500 * r * k) ≤ n)
    {s : Fin r → Fin (k + 1)} (H : ∀ i, SimpleGraph (Fin (s i))) {W : Finset (Fin n)}
    (hW : δ r ^ (2 * r * k) * n ≤ #W) :
    (#{G : SimpleGraph (Fin n) | IsBad r k H G W ∧ IsInductive r k (fun i ↦ (s i : ℕ)) G W} : ℝ) ≤
      2 ^ (-(δ r ^ (4 * r * k + 2) * n ^ 2)) * Fintype.card (SimpleGraph (Fin n)) := by
  have hsum : ∑ i, (s i : ℕ) ≤ r * k :=
    (sum_le_sum fun i _ ↦ Nat.lt_succ_iff.1 (s i).2).trans (by simp)
  have hδ := pow_le_δ_pow_mul (by grind) hn
  refine (card_isBad_isInductive_le hr (fun i ↦ Nat.lt_succ_iff.1 (s i).2) H W
    ((pow_le_pow_right₀ (by exact_mod_cast (by grind : 1 ≤ r)) (by nlinarith)).trans
      (hδ.trans hW))).trans ?_
  refine mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (Nat.cast_nonneg _)
  rw [neg_le_neg_iff, show δ r ^ (4 * r * k + 2) * (n : ℝ) ^ 2 =
    δ r ^ 2 * (δ r ^ (2 * r * k) * n) ^ 2 by ring]
  gcongr
  exact (by positivity : (0 : ℝ) ≤ r ^ (1400 * r * k)).trans hδ

open scoped Classical in
/-- **Theorem 3.2** of *Induced Ramsey graphs that are universal in one colour*. For `r ≥ 2`,
`k ≥ 1` and `n ≥ r ^ (1500 r k)`, at most a `2 ^ (-n)` fraction of the graphs on `Fin n` lie in
`𝓑(H)` for some graphs `H i` on at most `k` vertices. -/
theorem card_exists_isBad_mul_le {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : r ^ (1500 * r * k) ≤ n) :
    #{G : SimpleGraph (Fin n) | ∃ (s : Fin r → ℕ) (_ : ∀ i, s i ≤ k)
        (H : ∀ i, SimpleGraph (Fin (s i))), IsBad r k H G univ} * 2 ^ n ≤
      Fintype.card (SimpleGraph (Fin n)) := by
  let idx : Finset (Σ s : Fin r → Fin (k + 1), (∀ i, SimpleGraph (Fin (s i))) × Finset (Fin n)) :=
    {x | δ r ^ (2 * r * k) * n ≤ #x.2.2}
  have hsub : ({G : SimpleGraph (Fin n) | ∃ (s : Fin r → ℕ) (_ : ∀ i, s i ≤ k)
      (H : ∀ i, SimpleGraph (Fin (s i))), IsBad r k H G univ} : Finset _) ⊆
      idx.biUnion fun x ↦
        {G | IsBad r k x.2.1 G x.2.2 ∧ IsInductive r k (fun i ↦ (x.1 i : ℕ)) G x.2.2} := by
    intro G hG
    obtain ⟨s, hs, H, hbad⟩ := (mem_filter.1 hG).2
    exact filter_isBad_subset_biUnion hr hs H (mem_filter.2 ⟨mem_univ _, hbad⟩)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  calc _ ≤ (∑ x ∈ idx, (#{G : SimpleGraph (Fin n) | IsBad r k x.2.1 G x.2.2 ∧
          IsInductive r k (fun i ↦ (x.1 i : ℕ)) G x.2.2} : ℝ)) * 2 ^ n := by
        gcongr
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ #idx * (2 ^ (-(δ r ^ (4 * r * k + 2) * n ^ 2)) *
          Fintype.card (SimpleGraph (Fin n))) * 2 ^ n := by
        gcongr
        simpa using sum_le_sum fun x (hx : x ∈ idx) ↦
          card_isBad_isInductive_le_two_rpow hr hn x.2.1 (mem_filter.1 hx).2
    _ ≤ 2 ^ n * 2 ^ n * (2 ^ (-(δ r ^ (4 * r * k + 2) * n ^ 2)) *
          Fintype.card (SimpleGraph (Fin n))) * 2 ^ n := by
        gcongr
        exact_mod_cast (card_le_univ idx).trans ((card_sigma_le r k n).trans
          (Nat.mul_le_mul_right _ (pow_mul_pow_le_two_pow hr hk hn)))
    _ = 2 ^ (3 * n) * 2 ^ (-(δ r ^ (4 * r * k + 2) * n ^ 2)) *
          Fintype.card (SimpleGraph (Fin n)) := by ring
    _ ≤ Fintype.card (SimpleGraph (Fin n)) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) (two_pow_mul_two_rpow_neg_le_one hr hk hn)

/-- A graph without the property of Theorem 1.2 lies in `𝓑(H)` for some graphs `H i` on at most
`k` vertices. -/
lemma exists_isBad_of_not_inducedArrowsUniversal {V : Type*} [Fintype V] [Nonempty V] {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) {G : SimpleGraph V} (h : ¬ G.InducedArrowsUniversal k (Fin r)) :
    ∃ (s : Fin r → ℕ) (_ : ∀ i, s i ≤ k) (H : ∀ i, SimpleGraph (Fin (s i))),
      IsBad r k H G univ := by
  by_contra hbad
  refine h ?_
  intro C
  by_contra hC
  simp only [not_exists, not_forall] at hC
  choose s hs H hH using hC
  refine hbad ⟨s, hs, H, isBad_of_forall_not_exists_embedding hr hk C ?_⟩
  rintro i ⟨f, hf⟩
  obtain ⟨x, y, hxy, hne⟩ := hH i f
  exact hne (hf hxy)

end InducedRamsey

namespace SimpleGraph

/-- Every graph has the property of Theorem 1.2 for `k = 0`. -/
lemma inducedArrowsUniversal_zero {V κ : Type*} [Nonempty κ] (G : SimpleGraph V) :
    G.InducedArrowsUniversal 0 κ := by
  intro C
  refine ⟨Classical.arbitrary κ, ?_⟩
  intro n hn F
  obtain rfl : n = 0 := by grind
  exact ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩, fun x ↦ isEmptyElim x⟩

open scoped Classical in
/-- **Theorem 1.2** of *Induced Ramsey graphs that are universal in one colour*. For `r ≥ 2` and
`n ≥ r ^ (1500 r k)`, at most a `2 ^ (-n)` fraction of the graphs on `Fin n` have a colouring of
their edges with `r` colours in which no single colour contains a monochromatic induced copy of
every graph on at most `k` vertices. -/
theorem card_not_inducedArrowsUniversal_mul_le {r : ℕ} (hr : 2 ≤ r) {k n : ℕ}
    (hn : r ^ (1500 * r * k) ≤ n) :
    #{G : SimpleGraph (Fin n) | ¬ G.InducedArrowsUniversal k (Fin r)} * 2 ^ n ≤
      Fintype.card (SimpleGraph (Fin n)) := by
  have : Nonempty (Fin r) := ⟨⟨0, by grind⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [inducedArrowsUniversal_zero]
  have : Nonempty (Fin n) := ⟨⟨0, (pow_pos (by grind) _).trans_le hn⟩⟩
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans
    (InducedRamsey.card_exists_isBad_mul_le hr hk hn)
  intro G hG
  simp only [mem_filter, mem_univ, true_and] at hG ⊢
  exact InducedRamsey.exists_isBad_of_not_inducedArrowsUniversal (by grind) hk hG

/-- For `r ≥ 2`, some graph on `r ^ (1500 r k)` vertices has, in every colouring of its edges with
`r` colours, a single colour that contains a monochromatic induced copy of every graph on at most
`k` vertices. -/
theorem exists_inducedArrowsUniversal {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), G.InducedArrowsUniversal k (Fin r) := by
  classical
  have hlt : #{G : SimpleGraph (Fin (r ^ (1500 * r * k))) |
      ¬ G.InducedArrowsUniversal k (Fin r)} <
        Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) := by
    nlinarith [card_not_inducedArrowsUniversal_mul_le hr (k := k) le_rfl,
      Nat.one_lt_two_pow (pow_pos (by grind : 0 < r) (1500 * r * k)).ne',
      (Fintype.card_pos : 0 < Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))))]
  obtain ⟨G, -, hG⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨G, by simpa using hG⟩

end SimpleGraph

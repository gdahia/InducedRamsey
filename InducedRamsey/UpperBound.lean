/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.InducedArrows
public import InducedRamsey.KeyLemma

/-!
# An exponential upper bound for induced Ramsey numbers

Theorems 1.1 and 1.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*,
[arXiv:2509.22629](https://arxiv.org/abs/2509.22629), with the constant `5 C = 1500` of their
proof. For every `r ≥ 2` and every graph `H` on `k` vertices, some graph on `r ^ (1500 r k)`
vertices has a monochromatic induced copy of `H` in every colouring of its edges with `r`
colours.

The proof deduces Theorem 1.2 from the key lemma, `InducedRamsey.card_isBad_isInductive_le`. For
a graph `G` with `G ∈ 𝓑(H; r)`, Claim 2.9 chooses a set `W` and graphs `H i` that minimise
`∑ v(H i)` among those with `G[W] ∈ 𝓑(H)` (`InducedRamsey.exists_isBad_isInductive`); then
`G[W] ∈ 𝓔(s)` as well, and a union bound over these choices shows that few graphs lie in
`𝓑(H; r)` (`InducedRamsey.card_isBad_lt`). A graph outside `𝓑(H; r)` arrows `H`
(`InducedRamsey.inducedArrows_of_not_isBad`).
-/

@[expose] public section

open Finset SimpleGraph
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- If a colouring of the edges of `G` with `r` colours has, for every colour `i`, no induced copy
of `H i` in colour `i`, then `G ∈ 𝓑(H)`. -/
lemma isBad_of_forall_not_exists_embedding [Nonempty V] {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {s : Fin r → ℕ} {H : ∀ i, SimpleGraph (Fin (s i))} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin r))
    (h : ∀ i, ¬ ∃ f : H i ↪g G, ∀ ⦃x y⦄, (H i).Adj x y → (C.labelGraph i).Adj (f x) (f y)) :
    IsBad r k H G univ := by
  classical
  refine ⟨fun e ↦ if he : e ∈ G.edgeSet then C ⟨e, he⟩ else ⟨0, by grind⟩, ?_⟩
  intro i hi
  obtain ⟨L, ⟨φ, -, hφ⟩, -⟩ := hi.nonempty (mul_pos (p_pos hk hr)
    (by exact_mod_cast card_pos.2 (univ_nonempty (α := V))))
  refine h i ⟨φ, ?_⟩
  intro x y hxy
  obtain ⟨hadj, hc⟩ := hφ hxy
  rw [EdgeLabeling.labelGraph_adj]
  refine ⟨hadj, ?_⟩
  simpa [hadj] using hc

omit [DecidableEq V] in
/-- A graph that is not in `𝓑(H; r)` has a monochromatic induced copy of `H` in every colouring
of its edges with `r` colours. -/
lemma inducedArrows_of_not_isBad [Nonempty V] {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    {H : SimpleGraph (Fin k)} {G : SimpleGraph V} (h : ¬ IsBad r k (fun _ : Fin r ↦ H) G univ) :
    G →ind[Fin r] H := by
  intro C
  by_contra hC
  refine h (isBad_of_forall_not_exists_embedding (by grind) hk C ?_)
  rintro i ⟨f, hf⟩
  exact hC ⟨f, i, hf⟩

lemma δ_div_nonneg (r : ℕ) : 0 ≤ δ r / (16 * r) := by
  unfold δ
  positivity

lemma δ_div_le_one {r : ℕ} (hr : 1 ≤ r) : δ r / (16 * r) ≤ 1 := by
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold δ
  rw [div_le_one (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [one_le_pow₀ this (n := 50)]

omit [DecidableEq V] in
/-- **Claim 2.9.** If `G ∈ 𝓑(H)` for graphs `H i` on `u i ≤ k` vertices, there are graphs `H' i`
on `s i ≤ k` vertices and a set `W` of at least `(δ / (16 r)) ^ (r k) |V|` vertices with
`G[W] ∈ 𝓑(H') ∩ 𝓔(s)`. The paper states this for `H i = H`; the proof is the same, as noted in
Lemma 3.1 of *Induced Ramsey graphs that are universal in one colour*. -/
lemma exists_isBad_isInductive {r k : ℕ} (hr : 1 ≤ r) {u : Fin r → ℕ} (hu : ∀ i, u i ≤ k)
    {H : ∀ i, SimpleGraph (Fin (u i))} {G : SimpleGraph V} (hG : IsBad r k H G univ) :
    ∃ (s : Fin r → ℕ) (_ : ∀ i, s i ≤ k) (H' : ∀ i, SimpleGraph (Fin (s i))) (W : Finset V),
      (δ r / (16 * r)) ^ (r * k) * Fintype.card V ≤ #W ∧ IsBad r k H' G W ∧
        IsInductive r k s G W := by
  classical
  have hP : ∃ t, ∃ (s : Fin r → ℕ) (_ : ∀ i, s i ≤ k) (_ : ∑ i, s i = t)
      (H' : ∀ i, SimpleGraph (Fin (s i))) (W : Finset V),
      IsBad r k H' G W ∧ (δ r / (16 * r)) ^ (r * k - t) * Fintype.card V ≤ #W := by
    refine ⟨∑ i, u i, u, hu, rfl, H, univ, hG, ?_⟩
    simpa using
      mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (δ_div_nonneg r) (δ_div_le_one hr))
  obtain ⟨s, hs, hst, H', W, hbad, hW⟩ := Nat.find_spec hP
  refine ⟨s, hs, H', W, ?_, hbad, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (δ_div_nonneg r)
      (δ_div_le_one hr) (Nat.sub_le _ _)) (Nat.cast_nonneg _)) hW
  have hsk : ∑ i, s i ≤ r * k := (sum_le_sum fun i _ ↦ hs i).trans (by simp)
  intro t F ht hts W' hW'W hW' c
  by_contra hc
  push Not at hc
  refine Nat.find_min hP (m := ∑ i, t i) (by grind)
    ⟨t, fun i ↦ (hts i).trans (hs i), rfl, F, W', ⟨c, hc⟩, ?_⟩
  rw [show r * k - ∑ i, t i = r * k - Nat.find hP + 1 by grind, pow_succ, mul_comm _ (δ r / _),
    mul_assoc]
  exact (mul_le_mul_of_nonneg_left hW (δ_div_nonneg r)).trans hW'

/-- `δ ^ (2 r k) r ^ (1500 r k) = r ^ (1400 r k)`. -/
lemma δ_pow_mul_pow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    δ r ^ (2 * r * k) * (r : ℝ) ^ (1500 * r * k) = (r : ℝ) ^ (1400 * r * k) := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by grind)
  unfold δ
  rw [one_div, inv_pow, ← pow_mul, show 1500 * r * k = 50 * (2 * r * k) + 1400 * r * k by ring,
    pow_add]
  field_simp

/-- `δ² (r ^ (1400 r k))² = r ^ (2800 r k - 100)`. -/
lemma δ_sq_mul_sq {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    δ r ^ 2 * ((r : ℝ) ^ (1400 * r * k)) ^ 2 = ((r ^ (2800 * r * k - 100) : ℕ) : ℝ) := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by grind)
  have hrk : 1 ≤ r * k := Nat.one_le_iff_ne_zero.2 (by positivity)
  unfold δ
  push_cast
  have h100 : 100 ≤ 2800 * r * k := by nlinarith
  rw [← pow_mul, show 1400 * r * k * 2 = (2800 * r * k - 100) + 50 * 2 by zify [h100]; ring,
    pow_add, pow_mul]
  field_simp

/-- `δ² ≤ δ / (16 r)`. -/
lemma δ_sq_le {r : ℕ} (hr : 2 ≤ r) : δ r ^ 2 ≤ δ r / (16 * r) := by
  have h16 : 16 * r ≤ r ^ 50 :=
    calc 16 * r = 2 ^ 4 * r := by norm_num
      _ ≤ r ^ 4 * r := by gcongr
      _ = r ^ 5 := by ring
      _ ≤ r ^ 50 := Nat.pow_le_pow_right (by grind) (by norm_num)
  have h16' : (16 : ℝ) * r ≤ (r : ℝ) ^ 50 := by exact_mod_cast h16
  have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by grind)
  unfold δ
  rw [div_pow, one_pow, div_div, one_div_le_one_div (by positivity) (by positivity), ← pow_mul]
  calc (r : ℝ) ^ 50 * (16 * r) ≤ (r : ℝ) ^ 50 * (r : ℝ) ^ 50 := by gcongr
    _ = (r : ℝ) ^ (50 * 2) := by ring

/-- A graph on `Fin n` with `n ≤ k` is one of at most `2 ^ (k * k)` graphs. -/
lemma card_simpleGraph_le {n k : ℕ} (h : n ≤ k) :
    Fintype.card (SimpleGraph (Fin n)) ≤ 2 ^ (k * k) := by
  calc Fintype.card (SimpleGraph (Fin n)) ≤ Fintype.card (Fin n → Fin n → Prop) :=
        Fintype.card_le_of_injective _ adj_injective
    _ = 2 ^ (n * n) := by simp [Fintype.card_prop, ← pow_mul]
    _ ≤ 2 ^ (k * k) := Nat.pow_le_pow_right (by norm_num) (by gcongr)

/-- The arithmetic of the union bound: `(k + 1) ^ r 2 ^ (k² r) 2 ^ N < 2 ^ M` for
`N = r ^ (1500 r k)` and `M = r ^ (2800 r k - 100)`. -/
lemma union_bound_lt {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ r ^ (1500 * r * k) <
      2 ^ r ^ (2800 * r * k - 100) := by
  set N := r ^ (1500 * r * k)
  have hkr : k < r ^ k := Nat.lt_pow_self (by grind)
  have hrk : 2 ≤ r * k := by nlinarith
  have hN : r * k * (k + 1) ≤ N :=
    calc r * k * (k + 1) ≤ r * r ^ k * r ^ k := by gcongr; grind
      _ = r ^ (2 * k + 1) := by ring
      _ ≤ N := Nat.pow_le_pow_right (by grind) (by nlinarith)
  have hN₁ : 1 ≤ N := Nat.one_le_pow _ _ (by grind)
  have hM : r ^ 2 * N ≤ r ^ (2800 * r * k - 100) := by
    have : 1500 * r * k + 102 ≤ 2800 * r * k := by nlinarith
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by grind) (by grind)
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  calc (k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ N ≤ (2 ^ k) ^ r * (2 ^ (k * k)) ^ r * 2 ^ N := by
        gcongr
        exact k.lt_two_pow_self
    _ = 2 ^ (r * k * (k + 1) + N) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
    _ < 2 ^ r ^ (2800 * r * k - 100) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- The choices of sizes `s i ≤ k`, graphs `H' i` on `Fin (s i)` and a set `W ⊆ Fin N` number at
most `(k + 1) ^ r 2 ^ (k² r) 2 ^ N`. -/
lemma card_sigma_le (r k N : ℕ) :
    Fintype.card (Σ s : Fin r → Fin (k + 1), (∀ i, SimpleGraph (Fin (s i))) × Finset (Fin N)) ≤
      (k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ N := by
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ ((2 ^ (k * k)) ^ r * 2 ^ N) ?_).trans (by simp [mul_assoc])
  intro s _
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_finset, Fintype.card_fin]
  gcongr
  calc ∏ i, Fintype.card (SimpleGraph (Fin (s i))) ≤ ∏ _i : Fin r, 2 ^ (k * k) :=
        prod_le_prod fun i _ ↦ card_simpleGraph_le (Nat.lt_succ_iff.1 (s i).2)
    _ = (2 ^ (k * k)) ^ r := by simp

/-- `2 ^ (-δ² w²) ≤ 2 ^ (-r ^ (2800 r k - 100))` for `w ≥ r ^ (1400 r k)`. -/
lemma two_rpow_neg_le {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) {w : ℝ}
    (hw : (r : ℝ) ^ (1400 * r * k) ≤ w) :
    (2 : ℝ) ^ (-(δ r ^ 2 * w ^ 2)) ≤ ((2 : ℝ) ^ r ^ (2800 * r * k - 100))⁻¹ := by
  have h := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
    (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2)
      (sq_nonneg (δ r))))
  rw [δ_sq_mul_sq hr hk] at h
  convert h using 1
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

open scoped Classical in
/-- The key lemma for one choice of sizes `s i ≤ k`, graphs `H' i` and a set `W` of at least
`δ ^ (2 r k) N` vertices of `Fin N`, where `N = r ^ (1500 r k)`. -/
lemma card_isBad_isInductive_le_inv {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    {s : Fin r → Fin (k + 1)} (H' : ∀ i, SimpleGraph (Fin (s i)))
    {W : Finset (Fin (r ^ (1500 * r * k)))}
    (hW : δ r ^ (2 * r * k) * ((r ^ (1500 * r * k) : ℕ) : ℝ) ≤ #W) :
    (#{G : SimpleGraph (Fin (r ^ (1500 * r * k))) | IsBad r k H' G W ∧
        IsInductive r k (fun i ↦ (s i : ℕ)) G W} : ℝ) ≤
      ((2 : ℝ) ^ r ^ (2800 * r * k - 100))⁻¹ *
        Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) := by
  rw [Nat.cast_pow, δ_pow_mul_pow (by grind) k] at hW
  have hsum : ∑ i, (s i : ℕ) ≤ r * k :=
    (sum_le_sum fun i _ ↦ Nat.lt_succ_iff.1 (s i).2).trans (by simp)
  refine (card_isBad_isInductive_le hr (fun i ↦ Nat.lt_succ_iff.1 (s i).2) H' W
    ((pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ r by grind)) (by nlinarith)).trans hW)).trans
    (mul_le_mul_of_nonneg_right (two_rpow_neg_le (by grind) hk hW) (Nat.cast_nonneg _))

open scoped Classical in
/-- By Claim 2.9, every graph in `𝓑(H)`, for graphs `H i` on `u i ≤ k` vertices, lies in
`𝓑(H') ∩ 𝓔(s)` relative to some set `W` of at least `δ ^ (2 r k) N` vertices. -/
lemma filter_isBad_subset_biUnion {r k N : ℕ} (hr : 2 ≤ r) {u : Fin r → ℕ} (hu : ∀ i, u i ≤ k)
    (H : ∀ i, SimpleGraph (Fin (u i))) :
    ({G : SimpleGraph (Fin N) | IsBad r k H G univ} : Finset _) ⊆
      ({x : Σ s : Fin r → Fin (k + 1), (∀ i, SimpleGraph (Fin (s i))) × Finset (Fin N) |
          δ r ^ (2 * r * k) * N ≤ #x.2.2} : Finset _).biUnion fun x ↦
        {G | IsBad r k x.2.1 G x.2.2 ∧ IsInductive r k (fun i ↦ (x.1 i : ℕ)) G x.2.2} := by
  intro G hG
  obtain ⟨s, hs, H', W, hW, hbad, hind⟩ := exists_isBad_isInductive (by grind) hu
    (mem_filter.1 hG).2
  refine mem_biUnion.2 ⟨⟨fun i ↦ ⟨s i, Nat.lt_succ_of_le (hs i)⟩, H', W⟩, ?_,
    mem_filter.2 ⟨mem_univ _, hbad, hind⟩⟩
  refine mem_filter.2 ⟨mem_univ _, le_trans ?_ hW⟩
  rw [Fintype.card_fin, show 2 * r * k = 2 * (r * k) by ring, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (δ_sq_le hr) _)
    (Nat.cast_nonneg _)

open scoped Classical in
/-- The union bound: at most a `(k + 1) ^ r 2 ^ (k² r) 2 ^ N / 2 ^ M` fraction of the graphs on
`Fin N` lie in `𝓑(H; r)`, where `N = r ^ (1500 r k)` and `M = r ^ (2800 r k - 100)`. -/
lemma card_isBad_le {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (H : SimpleGraph (Fin k)) :
    (#{G : SimpleGraph (Fin (r ^ (1500 * r * k))) | IsBad r k (fun _ : Fin r ↦ H) G univ} : ℝ) ≤
      (k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ r ^ (1500 * r * k) *
        (((2 : ℝ) ^ r ^ (2800 * r * k - 100))⁻¹ *
          Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k))))) := by
  set N := r ^ (1500 * r * k)
  let idx : Finset (Σ s : Fin r → Fin (k + 1), (∀ i, SimpleGraph (Fin (s i))) × Finset (Fin N)) :=
    {x | δ r ^ (2 * r * k) * N ≤ #x.2.2}
  calc (#{G : SimpleGraph (Fin N) | IsBad r k (fun _ : Fin r ↦ H) G univ} : ℝ)
      ≤ ∑ x ∈ idx, (#{G : SimpleGraph (Fin N) | IsBad r k x.2.1 G x.2.2 ∧
          IsInductive r k (fun i ↦ (x.1 i : ℕ)) G x.2.2} : ℝ) := by
        exact_mod_cast (card_le_card (filter_isBad_subset_biUnion hr (fun _ ↦ le_rfl)
          fun _ ↦ H)).trans card_biUnion_le
    _ ≤ #idx * (((2 : ℝ) ^ r ^ (2800 * r * k - 100))⁻¹ * Fintype.card (SimpleGraph (Fin N))) := by
        simpa using sum_le_sum fun x (hx : x ∈ idx) ↦
          card_isBad_isInductive_le_inv hr hk x.2.1 (mem_filter.1 hx).2
    _ ≤ ((k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ N) *
          (((2 : ℝ) ^ r ^ (2800 * r * k - 100))⁻¹ * Fintype.card (SimpleGraph (Fin N))) := by
        gcongr
        exact_mod_cast (card_le_univ idx).trans (card_sigma_le r k N)

open scoped Classical in
/-- Fewer than all graphs on `Fin N`, `N = r ^ (1500 r k)`, lie in `𝓑(H; r)`. -/
lemma card_isBad_lt {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (H : SimpleGraph (Fin k)) :
    #{G : SimpleGraph (Fin (r ^ (1500 * r * k))) | IsBad r k (fun _ : Fin r ↦ H) G univ} <
      Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) := by
  have hcard : (0 : ℝ) < Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) := by
    exact_mod_cast Fintype.card_pos
  have hlt : ((k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ r ^ (1500 * r * k) : ℝ) <
      2 ^ r ^ (2800 * r * k - 100) := by
    exact_mod_cast union_bound_lt hr hk
  rw [← Nat.cast_lt (α := ℝ)]
  refine (card_isBad_le hr hk H).trans_lt ?_
  calc _ < (2 : ℝ) ^ r ^ (2800 * r * k - 100) * (((2 : ℝ) ^ r ^ (2800 * r * k - 100))⁻¹ *
        Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k))))) := by gcongr
    _ = Fintype.card (SimpleGraph (Fin (r ^ (1500 * r * k)))) := by field_simp

end InducedRamsey

namespace SimpleGraph

/-- **Theorem 1.2.** For every `r ≥ 2` and every graph `H` on `k` vertices, some graph on
`r ^ (1500 r k)` vertices has a monochromatic induced copy of `H` in every colouring of its edges
with `r` colours. -/
theorem exists_inducedArrows {r : ℕ} (hr : 2 ≤ r) {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), G →ind[Fin r] H := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨⊥, fun C ↦ ⟨⟨Function.Embedding.ofIsEmpty, fun {a} ↦ isEmptyElim a⟩, ⟨0, by grind⟩,
      fun x ↦ isEmptyElim x⟩⟩
  have : Nonempty (Fin (r ^ (1500 * r * k))) := ⟨⟨0, pow_pos (by grind) _⟩⟩
  obtain ⟨G, -, hG⟩ := exists_mem_notMem_of_card_lt_card (InducedRamsey.card_isBad_lt hr hk H)
  exact ⟨G, InducedRamsey.inducedArrows_of_not_isBad hr hk (by simpa using hG)⟩

/-- **Theorem 1.1.** For every graph `H` on `k` vertices, some graph on `2 ^ (3000 k)` vertices
has a monochromatic induced copy of `H` in every colouring of its edges with two colours. -/
theorem exists_inducedArrows_two {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (2 ^ (3000 * k))), G →ind[Fin 2] H := by
  simpa [← mul_assoc] using exists_inducedArrows le_rfl H

end SimpleGraph

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.KeyLemma.Events
public import Mathlib.Data.Fintype.Powerset
import InducedRamsey.KeyLemma
import InducedRamsey.UnionBound
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Few graphs are bad

The deduction of Section 2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, from the key lemma
`InducedRamsey.card_isBad_isInductive_le`. It is carried out here for all tuples `H` of graphs on at
most `k` vertices at once.

Suppose that `G ∈ 𝓑(H)`. Claim 2.9 finds a set `W` and graphs `H' i` with `G[W] ∈ 𝓑(H') ∩ 𝓔(s)`:
while the induction hypothesis `𝓔(s)` fails, its failure gives a smaller set and smaller graphs. A
union bound over `W` and `H'` then shows that at most a `2 ^ (-n)` fraction of the graphs on `n`
vertices lie in `𝓑(H)` for some `H`, if `r ^ (1500 * r * k) ≤ n`.

## Main statements

* `InducedRamsey.card_exists_isBad_mul_le`: the bound on the number of graphs in some `𝓑(H)`.
* `InducedRamsey.exists_forall_not_isBad`: some graph on `r ^ (1500 * r * k)` vertices is in no
  `𝓑(H)`.
-/

public section

open Finset Real SimpleGraph

namespace InducedRamsey

variable {V : Type*} {r k n : ℕ} {G : SimpleGraph V}

/-! ### Powers of `δ` -/

private lemma pow_le_δ_pow_mul (hr : 1 ≤ r) {a b : ℕ} (h : r ^ (50 * a + b) ≤ n) :
    (r : ℝ) ^ b ≤ δ r ^ a * n := by
  rw [δ, one_div, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add,
    add_comm]
  exact_mod_cast h

private lemma δ_sq_le (hr : 2 ≤ r) : δ r ^ 2 ≤ δ r / (16 * r) := by
  have h : 16 * r ≤ r ^ 50 := by
    calc 16 * r = 2 ^ 4 * r := by norm_num
      _ ≤ r ^ 4 * r := by gcongr
      _ = r ^ 5 := by ring
      _ ≤ r ^ 50 := Nat.pow_le_pow_right (by grind) (by norm_num)
  have hδ := δ_pos (by grind : 1 ≤ r)
  rw [le_div_iff₀ (by positivity), sq, mul_assoc]
  refine mul_le_of_le_one_right hδ.le ?_
  rw [δ, one_div_mul_eq_div, div_le_one (by positivity)]
  exact_mod_cast h

private lemma δ_div_le_one (hr : 1 ≤ r) : δ r / (16 * r) ≤ 1 := by
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [δ, div_div, div_le_one (by positivity)]
  nlinarith [one_le_pow₀ hr₁ (n := 50)]

/-- `3 * n ≤ δ ^ 2 * w ^ 2` when `δ ^ (2 * r * k) * n ≤ w`. -/
private lemma three_mul_le_δ_sq_mul_sq (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r ^ (1500 * r * k) ≤ n)
    {w : ℝ} (hw : δ r ^ (2 * r * k) * n ≤ w) : (3 * n : ℕ) ≤ δ r ^ 2 * w ^ 2 := by
  have hδ := δ_pos (by grind : 1 ≤ r)
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h : (r : ℝ) ^ 2 ≤ δ r ^ (4 * r * k + 2) * n :=
    pow_le_δ_pow_mul (by grind) ((Nat.pow_le_pow_right (by grind) (by nlinarith)).trans hn)
  calc ((3 * n : ℕ) : ℝ) ≤ δ r ^ (4 * r * k + 2) * n * n := by
        push_cast
        gcongr
        nlinarith
    _ = δ r ^ 2 * (δ r ^ (2 * r * k) * n) ^ 2 := by ring
    _ ≤ δ r ^ 2 * w ^ 2 := by gcongr

/-! ### Claim 2.9 -/

/-- If `G[W] ∈ 𝓑(H)` for graphs `H i` on `s i ≤ k` vertices, then `G[W'] ∈ 𝓑(H') ∩ 𝓔(s')` for some
graphs `H' i` on `s' i ≤ k` vertices and some `W'` with
`(δ / (16 * r)) ^ (∑ i, s i) * #W ≤ #W'`. -/
private lemma exists_isBad_isInductive_of_isBad (hr : 1 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, s i ≤ k)
    {H : ∀ i, SimpleGraph (Fin (s i))} {W : Finset V} (hG : IsBad r k H G W) :
    ∃ s' : Fin r → ℕ, (∀ i, s' i ≤ k) ∧ ∃ (H' : ∀ i, SimpleGraph (Fin (s' i))) (W' : Finset V),
      (δ r / (16 * r)) ^ (∑ i, s i) * #W ≤ #W' ∧ IsBad r k H' G W' ∧ IsInductive r k s' G W' := by
  have hδ := δ_pos hr
  by_cases hind : IsInductive r k s G W
  · exact ⟨s, hs, H, W, mul_le_of_le_one_left (Nat.cast_nonneg _)
      (pow_le_one₀ (by positivity) (δ_div_le_one hr)), hG, hind⟩
  · unfold IsInductive at hind
    push Not at hind
    obtain ⟨t, F, ht, hts, W₁, -, hW₁, c, hc⟩ := hind
    obtain ⟨s', hs', H', W', hW', h⟩ :=
      exists_isBad_isInductive_of_isBad hr (fun i ↦ (hts i).trans (hs i)) ⟨c, hc⟩
    refine ⟨s', hs', H', W', ?_, h⟩
    grw [← hW', ← hW₁]
    rw [← ht, pow_succ, mul_assoc]
termination_by ∑ i, s i
decreasing_by grind

/-- **Claim 2.9.** If `G ∈ 𝓑(H)` for graphs `H i` on `u i ≤ k` vertices, then
`G[W] ∈ 𝓑(H') ∩ 𝓔(s)` for some graphs `H' i` on `s i ≤ k` vertices and some set `W` of at least
`δ ^ (2 * r * k) * #V` vertices. The paper states this for a single graph `H i = H`; the proof is
the same. -/
private lemma exists_isBad_isInductive [Fintype V] (hr : 2 ≤ r) {u : Fin r → ℕ}
    (hu : ∀ i, u i ≤ k) {H : ∀ i, SimpleGraph (Fin (u i))} (hG : IsBad r k H G univ) :
    ∃ s : Fin r → ℕ, (∀ i, s i ≤ k) ∧ ∃ (H' : ∀ i, SimpleGraph (Fin (s i))) (W : Finset V),
      δ r ^ (2 * r * k) * Fintype.card V ≤ #W ∧ IsBad r k H' G W ∧ IsInductive r k s G W := by
  obtain ⟨s, hs, H', W, hW, h⟩ := exists_isBad_isInductive_of_isBad (by grind) hu hG
  refine ⟨s, hs, H', W, ?_, h⟩
  have hδ := δ_pos (by grind : 1 ≤ r)
  have hsum : ∑ i, u i ≤ r * k := by simpa using sum_le_card_nsmul univ u k fun i _ ↦ hu i
  grw [← hW, card_univ, mul_assoc, pow_mul, δ_sq_le hr]
  gcongr ?_ * _
  exact pow_le_pow_of_le_one (by positivity) (δ_div_le_one (by grind)) hsum

/-! ### The union bound -/

/-- The choices of the sizes `s i ≤ k`, the graphs `H i` on `Fin (s i)` and the set `W ⊆ Fin n`. -/
private abbrev Choices (r k n : ℕ) : Type :=
  Σ s : Fin r → Fin (k + 1), (∀ i, SimpleGraph (Fin (s i))) × Finset (Fin n)

private lemma card_simpleGraph_le (h : n ≤ k) :
    Fintype.card (SimpleGraph (Fin n)) ≤ 2 ^ (k * k) := by
  calc Fintype.card (SimpleGraph (Fin n)) ≤ Fintype.card (Fin n → Fin n → Prop) :=
        Fintype.card_le_of_injective _ adj_injective
    _ = 2 ^ (n * n) := by simp [Fintype.card_prop, ← pow_mul]
    _ ≤ 2 ^ (k * k) := Nat.pow_le_pow_right (by norm_num) (by gcongr)

private lemma pow_mul_pow_le_two_pow (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r ^ (1500 * r * k) ≤ n) :
    (k + 1) ^ r * (2 ^ (k * k)) ^ r ≤ 2 ^ n := by
  have hkr : k < r ^ k := Nat.lt_pow_self (by grind)
  calc (k + 1) ^ r * (2 ^ (k * k)) ^ r ≤ (2 ^ k) ^ r * (2 ^ (k * k)) ^ r := by
        gcongr
        exact k.lt_two_pow_self
    _ = 2 ^ (r * k * (k + 1)) := by ring
    _ ≤ 2 ^ (r * r ^ k * r ^ k) := by
        gcongr
        exact hkr
    _ = 2 ^ r ^ (2 * k + 1) := by ring
    _ ≤ 2 ^ n := by
        grw [← hn]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by grind) (by nlinarith))

private lemma card_choices_le (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r ^ (1500 * r * k) ≤ n) :
    Fintype.card (Choices r k n) ≤ 2 ^ n * 2 ^ n := by
  have hgraphs (s : Fin r → Fin (k + 1)) :
      Fintype.card (∀ i, SimpleGraph (Fin (s i))) ≤ (2 ^ (k * k)) ^ r := by
    rw [Fintype.card_pi]
    simpa using prod_le_pow_card univ (fun i ↦ Fintype.card (SimpleGraph (Fin (s i)))) _
      fun i _ ↦ card_simpleGraph_le (Nat.lt_succ_iff.1 (s i).isLt)
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  calc ∑ s : Fin r → Fin (k + 1), Fintype.card (∀ i, SimpleGraph (Fin (s i))) * 2 ^ n
      ≤ ∑ _s : Fin r → Fin (k + 1), (2 ^ (k * k)) ^ r * 2 ^ n := by
        gcongr with s
        exact hgraphs s
    _ = (k + 1) ^ r * (2 ^ (k * k)) ^ r * 2 ^ n := by simp [mul_assoc]
    _ ≤ 2 ^ n * 2 ^ n := by grw [pow_mul_pow_le_two_pow hr hk hn]

open scoped Classical in
/-- The key lemma for one choice of graphs `H i` on `s i ≤ k` vertices and of a set `W` of at least
`δ ^ (2 * r * k) * n` vertices. -/
private lemma card_isBad_isInductive_le_inv (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hn : r ^ (1500 * r * k) ≤ n) {s : Fin r → ℕ} (hs : ∀ i, s i ≤ k)
    (H : ∀ i, SimpleGraph (Fin (s i))) {W : Finset (Fin n)} (hW : δ r ^ (2 * r * k) * n ≤ #W) :
    #{G : SimpleGraph (Fin n) | IsBad r k H G W ∧ IsInductive r k s G W} ≤
      ((2 : ℝ) ^ (3 * n))⁻¹ * Fintype.card (SimpleGraph (Fin n)) := by
  have hsum : ∑ i, s i ≤ r * k := by simpa using sum_le_card_nsmul univ s k fun i _ ↦ hs i
  have hW' : (r : ℝ) ^ (300 * (k + ∑ i, s i)) ≤ #W :=
    (pow_le_δ_pow_mul (by grind)
      ((Nat.pow_le_pow_right (by grind) (by nlinarith)).trans hn)).trans hW
  grw [card_isBad_isInductive_le hr hs H hW', ← three_mul_le_δ_sq_mul_sq hr hk hn hW]
  · rw [rpow_neg two_pos.le, rpow_natCast]
  · norm_num

open scoped Classical in
/-- For `2 ≤ r`, `1 ≤ k` and `r ^ (1500 * r * k) ≤ n`, at most a `2 ^ (-n)` fraction of the graphs
on `Fin n` lie in `𝓑(H)` for some graphs `H i` on at most `k` vertices. -/
lemma card_exists_isBad_mul_le (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r ^ (1500 * r * k) ≤ n) :
    #{G : SimpleGraph (Fin n) | ∃ s : Fin r → ℕ, (∀ i, s i ≤ k) ∧
        ∃ H : ∀ i, SimpleGraph (Fin (s i)), IsBad r k H G univ} * 2 ^ n ≤
      Fintype.card (SimpleGraph (Fin n)) := by
  have hsub : ({G : SimpleGraph (Fin n) | ∃ s : Fin r → ℕ, (∀ i, s i ≤ k) ∧
      ∃ H : ∀ i, SimpleGraph (Fin (s i)), IsBad r k H G univ} : Finset _) ⊆
      ((univ : Finset (Choices r k n)).filter fun ⟨_, _, W⟩ ↦
        δ r ^ (2 * r * k) * n ≤ #W).biUnion fun ⟨s, H, W⟩ ↦
          {G | IsBad r k H G W ∧ IsInductive r k (fun i ↦ s i) G W} := by
    intro G hG
    obtain ⟨u, hu, H, hbad⟩ := (mem_filter_univ _).1 hG
    obtain ⟨s, hs, H', W, hW, h⟩ := exists_isBad_isInductive hr hu hbad
    rw [Fintype.card_fin] at hW
    exact mem_biUnion.2 ⟨⟨fun i ↦ ⟨s i, Nat.lt_succ_of_le (hs i)⟩, H', W⟩,
      (mem_filter_univ _).2 hW, (mem_filter_univ _).2 h⟩
  have hcard := card_le_mul_of_subset_biUnion (a := 2 ^ n * 2 ^ n)
    (b := ((2 : ℝ) ^ (3 * n))⁻¹ * Fintype.card (SimpleGraph (Fin n))) (by positivity) hsub
    (by exact_mod_cast (card_le_univ _).trans (card_choices_le hr hk hn))
    fun ⟨s, H, W⟩ hx ↦ card_isBad_isInductive_le_inv hr hk hn
      (fun i ↦ Nat.lt_succ_iff.1 (s i).isLt) H (mem_filter.1 hx).2
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  grw [hcard]
  exact le_of_eq (by field_simp; ring)

/-- For `2 ≤ r` and `1 ≤ k`, some graph on `r ^ (1500 * r * k)` vertices does not lie in `𝓑(H)` for
any graphs `H i` on at most `k` vertices. -/
lemma exists_forall_not_isBad (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), ∀ s : Fin r → ℕ, (∀ i, s i ≤ k) →
      ∀ H : ∀ i, SimpleGraph (Fin (s i)), ¬ IsBad r k H G univ := by
  classical
  have h := card_exists_isBad_mul_le hr hk le_rfl
  have hn := Nat.one_lt_two_pow (pow_pos (by grind : 0 < r) (1500 * r * k)).ne'
  have hpos := Fintype.card_pos (α := SimpleGraph (Fin (r ^ (1500 * r * k))))
  by_contra! hbad
  rw [filter_eq_self.2 fun G _ ↦ hbad G, card_univ] at h
  nlinarith

end InducedRamsey

/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import InducedRamsey.Containers.JansonSets
import InducedRamsey.SmallSubsets
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A container theorem for sets that are not Janson

Theorem 4.1 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. Every set `L` of vertices of a uniform
hypergraph `H` such that `H[L]` is not Janson lies in one of few containers `X`, and no `H[X]` is
Janson. The proof applies Theorem 4.4 with `p`, `q` and `R` replaced by `t / 64 * p`,
`q + t / 64 * p` and `(t / 64) ^ 2 * R`.

## Main definitions

* `Hypergraph.containerFactor`: the factor `η` between the Janson properties of the sets and of the
  containers.

## Main statements

* `Hypergraph.exists_containers_not_isJanson_of_le`: Theorem 4.1.
-/

public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {U : Set α} {s : ℕ} {c p q t R : ℝ}

/-- The factor `η = (t / 64) ^ 2 * q ^ s / (2 ^ (2 * s + 2) * (t / 64) ^ s)` of Theorem 4.1. -/
@[expose] noncomputable def containerFactor (s : ℕ) (t q : ℝ) : ℝ :=
  (t / 64) ^ 2 * q ^ s / (2 ^ (2 * s + 2) * (t / 64) ^ s)

/-! ### Rescaling the parameters -/

/-- `c ^ 2 * Λ_{c * p}(ν) ≤ Λ_p(ν)` for `1 ≤ c`, since only sets with at least two elements
contribute. -/
private lemma sq_mul_lambda_mul_le (hV : V(H).Finite) (hp : 0 < p) (hc : 1 ≤ c) (ν : Set α → ℝ) :
    c ^ 2 * H.lambda (c * p) ν ≤ H.lambda p ν := by
  rw [lambda_eq_sum hV, lambda_eq_sum hV, mul_sum]
  apply sum_le_sum
  intro L hL
  obtain ⟨-, hL⟩ := (finite_setOf_two_le_ncard hV).mem_toFinset.1 hL
  rw [mul_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  grw [pow_le_pow_right₀ hc hL]
  exact le_of_eq (by ring)

/-- `c ^ s * Λ_p(ν) ≤ Λ_{p / c}(ν)` for `0 < c ≤ 1` on an `s`-uniform hypergraph, since only sets
with at most `s` elements have positive degree. -/
private lemma pow_mul_lambda_le_lambda_div (hV : V(H).Finite) (hH : H.IsUniform s) (hp : 0 < p)
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) (ν : Set α → ℝ) : c ^ s * H.lambda p ν ≤ H.lambda (p / c) ν := by
  rw [lambda_eq_sum hV, lambda_eq_sum hV, mul_sum]
  apply sum_le_sum
  intro L _
  by_cases hd : H.weightedDegree ν L = 0
  · simp [hd]
  obtain ⟨e, ⟨he, hLe⟩, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hd
  rw [div_pow, div_div_eq_mul_div, mul_div_assoc', mul_comm (c ^ s)]
  grw [pow_le_pow_of_le_one hc₀.le hc₁
    (hH e he ▸ Set.ncard_le_ncard hLe (hV.subset he.subset_vertexSet))]

/-- If `H` is not `(c * p, c ^ 2 * R)`-Janson for some `1 ≤ c`, then it is not
`(p, R)`-Janson. -/
private lemma not_isJanson_of_not_isJanson_mul (hV : V(H).Finite) (hp : 0 < p) (hR : 0 < R)
    (hc : 1 ≤ c) (h : ¬ H.IsJanson (c * p) (c ^ 2 * R)) : ¬ H.IsJanson p R := by
  rw [not_isJanson_iff (by positivity)] at h
  rw [not_isJanson_iff hR]
  intro ν hν
  grw [h ν hν, ← sq_mul_lambda_mul_le hV hp hc ν]
  exact le_of_eq (by ring)

/-- The identity `η = (1 - 1 / 2) ^ (2 * s) / 4 * γ ^ 2 * (q / γ) ^ s` for `γ = t / 64`. -/
private lemma containerFactor_eq (ht : 0 < t) :
    containerFactor s t q = (1 - 1 / 2) ^ (2 * s) / 4 * (t / 64) ^ 2 * (q / (t / 64)) ^ s := by
  rw [containerFactor, sub_half, one_div_pow, pow_add, div_pow q]
  field_simp
  norm_num

/-- The bound `γ * p * (2 ^ 10 * s ^ 2) ≤ q` for `γ = t / 64` and `p ≤ q / (16 * t * s ^ 2)`. -/
private lemma div_sixtyFour_mul_mul_le (ht : 0 < t) (hp : p ≤ q / (16 * t * s ^ 2)) (hs : 1 ≤ s) :
    t / 64 * p * (2 ^ 10 * s ^ 2) ≤ q := by
  rw [le_div_iff₀ (by positivity)] at hp
  linarith

/-- A set `L` such that `H[L]` is not `(p, η * R)`-Janson, where `η = containerFactor s t q`, is
independent in the hypergraph to which the rescaled Theorem 4.4 applies. -/
private lemma isIndep_jansonSets_of_not_isJanson (hV : V(H).Finite) (hH : H.IsUniform s)
    (ht : 64 ≤ t) (hq₀ : 0 < q) (hqt : q ≤ t / 64) (hp₀ : 0 < p) (hR₀ : 0 < R) {L : Set α}
    (hLV : L ⊆ V(H)) (hL : ¬ (H.induce L).IsJanson p (containerFactor s t q * R)) :
    (H.jansonSets (t / 64 * p / q) ((1 - 1 / 2) ^ (2 * s) / 4 * ((t / 64) ^ 2 * R))).IsIndep L := by
  have ht₀ : 0 < t := by linarith
  refine ⟨hLV, ?_⟩
  rintro e ⟨-, he⟩ heL
  contrapose! hL
  obtain ⟨ν, hν, hlt⟩ := (isJanson_iff (by positivity)).1 (he.induce_mono heL)
  refine .inr ⟨ν, hν, lt_of_le_of_lt ?_ hlt⟩
  have h := pow_mul_lambda_le_lambda_div (H := H.induce L) (hV.subset hLV)
    (fun e ⟨he, _⟩ ↦ hH e he) hp₀ (by positivity) ((div_le_one (by positivity)).2 hqt) ν
  rw [(by field_simp : p / (q / (t / 64)) = t / 64 * p / q)] at h
  grw [← h, containerFactor_eq ht₀]
  exact le_of_eq (by ring)

/-- **The rescaled Theorem 4.4.** Under the hypotheses of Theorem 4.1, every independent set `I` of
the hypergraph of Theorem 4.4 with the rescaled parameters has fingerprints `(S, T) = g I` with
`S ∪ T ⊆ I ⊆ f (S, T)`, where `S` and `T` have at most `4 * q * n` elements and `H[f (S, T)]` is not
`(p, R)`-Janson. -/
private lemma exists_containers_fingerprints_rescaled (hV : V(H).Finite) (hH : H.IsUniform s)
    (hs : s ≤ V(H).ncard) (ht : 64 ≤ t) (hq : q ≤ 1 / 16) (hp₀ : 0 < p)
    (hp : p ≤ q / (16 * t * s ^ 2)) (hR : V(H).ncard * p / t ≤ R) (hR₀ : 0 < R) :
    ∃ (𝒴 : Set (Set α × Set α)) (g : Set α → Set α × Set α) (f : Set α × Set α → Set α),
      (∀ I, (H.jansonSets (t / 64 * p / q)
          ((1 - 1 / 2) ^ (2 * s) / 4 * ((t / 64) ^ 2 * R))).IsIndep I →
        g I ∈ 𝒴 ∧ (g I).1 ∪ (g I).2 ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S T, (S, T) ∈ 𝒴 → S.ncard ≤ 4 * q * V(H).ncard ∧ T.ncard ≤ 4 * q * V(H).ncard ∧
        f (S, T) ⊆ V(H) ∧ ¬ (H.induce (f (S, T))).IsJanson p R := by
  have ht₀ : 0 < t := by linarith
  have hs₁ := one_le_of_le_div_mul_sq hp₀ hp
  have hs₂ : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ (by exact_mod_cast hs₁)
  have hγp := div_sixtyFour_mul_mul_le ht₀ hp hs₁
  have hγp₀ : 0 < t / 64 * p := by positivity
  have hγpq : t / 64 * p ≤ q := by nlinarith
  have hγR : t / 64 * p * V(H).ncard / 2 ^ 6 ≤ (t / 64) ^ 2 * R := by
    grw [← hR]
    exact le_of_eq (by field_simp; ring)
  have hγp' : t / 64 * p ≤ 1 / (2 ^ 11 * s ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨𝒴, g, f, hgf, h𝒴⟩ := exists_containers_fingerprints_not_isJanson (q := q + t / 64 * p)
    (a := 1 / 2) (η := (1 - 1 / 2) ^ (2 * s) / 4) hV hH hs hγp₀ hγp' (by linarith) (by linarith)
    (by norm_num) hγR (by positivity) le_rfl
  rw [add_sub_cancel_right] at hgf
  refine ⟨𝒴, g, f, hgf, ?_⟩
  intro S T hST
  obtain ⟨hS, hT, hfV, hnot⟩ := h𝒴 S T hST
  refine ⟨?_, ?_, hfV, not_isJanson_of_not_isJanson_mul (hV.subset hfV) hp₀ hR₀ (by linarith) hnot⟩
  · grw [hS, (by linarith : 2 ^ 11 * (t / 64 * p) * s ^ 2 ≤ 4 * q)]
  · grw [hT, hγpq]
    exact le_of_eq (by ring)

/-! ### The number of containers -/

/-- `(1 + x) ^ n ≤ 8 ^ (x * n)` for `0 ≤ x`, since `1 + x ≤ exp x` and `exp 1 < 8`. -/
private lemma one_add_pow_le_eight_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n ≤ (8 : ℝ) ^ (x * n) := by
  calc (1 + x) ^ n ≤ Real.exp x ^ n := by grw [add_comm, Real.add_one_le_exp x]
    _ = Real.exp 1 ^ (x * n) := by rw [← Real.exp_natCast_mul, Real.exp_one_rpow, mul_comm]
    _ ≤ 8 ^ (x * n) := by
        gcongr
        linarith [Real.exp_one_lt_d9]

/-- At most `(2 / q) ^ (4 * q * n)` subsets of a set of `n` elements have at most `4 * q * n`
elements, for `0 < q ≤ 1 / 16`. -/
private lemma ncard_setOf_subset_ncard_le_le_rpow (hU : U.Finite) (hq₀ : 0 < q) (hq : q ≤ 1 / 16) :
    {S | S ⊆ U ∧ S.ncard ≤ 4 * q * U.ncard}.ncard ≤ (2 / q) ^ (4 * q * U.ncard) := by
  grw [Set.ncard_setOf_subset_ncard_le_le_rpow_mul_pow hU (by positivity : 0 < 4 * q) (by linarith),
    one_add_pow_le_eight_rpow (by positivity)]
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
    ← Real.mul_rpow (by positivity) (by norm_num)]
  exact le_of_eq (by congr 1; field_simp; norm_num)

/-- The image of a family of pairs of subsets of `U` with at most `4 * q * U.ncard` elements each
has at most `(2 / q) ^ (8 * q * U.ncard)` elements. -/
private lemma ncard_image_le_rpow {β : Type*} (hU : U.Finite) (hq₀ : 0 < q) (hq : q ≤ 1 / 16)
    {𝒵 : Set (Set α × Set α)} (h𝒵 : 𝒵 ⊆ {S | S ⊆ U ∧ S.ncard ≤ 4 * q * U.ncard} ×ˢ
      {S | S ⊆ U ∧ S.ncard ≤ 4 * q * U.ncard}) (f : Set α × Set α → β) :
    (f '' 𝒵).ncard ≤ (2 / q) ^ (8 * q * U.ncard) := by
  have hfin : {S | S ⊆ U ∧ S.ncard ≤ 4 * q * U.ncard}.Finite :=
    hU.finite_subsets.subset fun S ⟨hS, _⟩ ↦ hS
  grw [Set.ncard_image_le ((hfin.prod hfin).subset h𝒵), Set.ncard_le_ncard h𝒵 (hfin.prod hfin)]
  rw [Set.ncard_prod, Nat.cast_mul, (by ring : 8 * q * U.ncard = 4 * q * U.ncard + 4 * q * U.ncard),
    Real.rpow_add (by positivity)]
  gcongr <;> exact ncard_setOf_subset_ncard_le_le_rpow hU hq₀ hq

/-! ### The container theorem -/

/-- **Theorem 4.1.** Let `H` be an `s`-uniform hypergraph with `n = V(H).ncard ≥ s` vertices, and
let `64 ≤ t`, `0 < q ≤ 1 / 16`, `0 < p ≤ q / (16 * t * s ^ 2)` and `n * p / t ≤ R`. There is a
family `𝒳` of at most `(2 / q) ^ (8 * q * n)` sets of vertices such that no `H[X]` with `X ∈ 𝒳` is
`(p, R)`-Janson, and every `L ⊆ V(H)` such that `H[L]` is not `(p, η * R)`-Janson lies in some
`X ∈ 𝒳`, where `η = containerFactor s t q`. -/
lemma exists_containers_not_isJanson_of_le (hV : V(H).Finite) (hH : H.IsUniform s)
    (hs : s ≤ V(H).ncard) (ht : 64 ≤ t) (hq₀ : 0 < q) (hq : q ≤ 1 / 16) (hp₀ : 0 < p)
    (hp : p ≤ q / (16 * t * s ^ 2)) (hR : V(H).ncard * p / t ≤ R) :
    ∃ 𝒳 : Set (Set α), 𝒳.ncard ≤ (2 / q) ^ (8 * q * V(H).ncard) ∧
      (∀ X ∈ 𝒳, X ⊆ V(H) ∧ ¬ (H.induce X).IsJanson p R) ∧
      ∀ L ⊆ V(H), ¬ (H.induce L).IsJanson p (containerFactor s t q * R) → ∃ X ∈ 𝒳, L ⊆ X := by
  have hn : 0 < V(H).ncard := (one_le_of_le_div_mul_sq hp₀ hp).trans hs
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨𝒴, g, f, hgf, h𝒴⟩ :=
    exists_containers_fingerprints_rescaled hV hH hs ht hq hp₀ hp hR hR₀
  refine ⟨f '' (g '' {I | (H.jansonSets (t / 64 * p / q)
    ((1 - 1 / 2) ^ (2 * s) / 4 * ((t / 64) ^ 2 * R))).IsIndep I}), ?_, ?_, ?_⟩
  · refine ncard_image_le_rpow hV hq₀ hq ?_ f
    rintro _ ⟨I, ⟨hIV, hI⟩, rfl⟩
    obtain ⟨hmem, hsub, -⟩ := hgf I ⟨hIV, hI⟩
    obtain ⟨hS, hT, -⟩ := h𝒴 _ _ hmem
    obtain ⟨hSI, hTI⟩ := Set.union_subset_iff.1 (hsub.trans hIV)
    exact ⟨⟨hSI, hS⟩, hTI, hT⟩
  · rintro _ ⟨_, ⟨I, hI, rfl⟩, rfl⟩
    obtain ⟨hmem, -⟩ := hgf I hI
    obtain ⟨-, -, hX⟩ := h𝒴 _ _ hmem
    exact hX
  · intro L hLV hL
    have hI := isIndep_jansonSets_of_not_isJanson hV hH ht hq₀ (by linarith) hp₀ hR₀ hLV hL
    obtain ⟨-, -, hLf⟩ := hgf L hI
    exact ⟨_, ⟨_, ⟨L, hI, rfl⟩, rfl⟩, hLf⟩

end Hypergraph

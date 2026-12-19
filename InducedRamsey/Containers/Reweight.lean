/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.IndepProb
public import InducedRamsey.Hypergraph.Janson
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging reweighted measures over a random independent set

Claims 4.8–4.10 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. Let `V_q` be the `q`-random subset of the
vertices of `H`, conditioned on being independent in an auxiliary hypergraph `𝒥`. Given a measure
`ν`, the reweighted measure at the outcome `J` gives an edge `e ⊆ J` the mass
`ν(e) / ℙ(e ⊆ V_q | V_q ∈ ℐ(𝒥))`. Its mean is `ν`. If no `H[J]` is Janson, every reweighted measure
satisfies `e(ν_J) ^ 2 ≤ R * Λ(ν_J)`, and averaging this over the outcomes bounds `e(ν) ^ 2`.

The sums `Λ` over `H[J]` and over `H` are written over the same finite family of vertex sets, as
`Hypergraph.edgeLambda`.

## Main statements

* `Hypergraph.sq_mass_le_of_indepProb`: the bound for `e(ν) ^ 2` when every edge lies in the random
  set with large conditional probability.
-/

public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {s : ℕ} {p q a R : ℝ}

/-! ### `Λ` over finite families of sets -/

section EdgeLambda

variable {U I : Set α} {ℒ 𝒟 : Finset (Set α)}

/-- The subsets of a finite set `U` with at least two elements. -/
private noncomputable def nontrivialSubsets (hU : U.Finite) : Finset (Set α) :=
  {L ∈ hU.finite_subsets.toFinset | 2 ≤ L.ncard}

open scoped Classical in
/-- The sum `Λ_x(f)` of `(∑ e ∈ 𝒟 with L ⊆ e, f e) ^ 2 / x ^ L.ncard` over the sets `L` of a finite
family `ℒ`, for a finite set `𝒟` of edges. -/
private noncomputable def edgeLambda (ℒ 𝒟 : Finset (Set α)) (x : ℝ) (f : Set α → ℝ) : ℝ :=
  ∑ L ∈ ℒ, (∑ e ∈ 𝒟 with L ⊆ e, f e) ^ 2 / x ^ L.ncard

open scoped Classical in
/-- The sum `Λ_x(f)` as a sum over pairs of edges. -/
private lemma edgeLambda_eq_sum_sum (x : ℝ) (f : Set α → ℝ) :
    edgeLambda ℒ 𝒟 x f = ∑ e₁ ∈ 𝒟, ∑ e₂ ∈ 𝒟,
      f e₁ * f e₂ * ∑ L ∈ ℒ with L ⊆ e₁ ∩ e₂, (x ^ L.ncard)⁻¹ := by
  simp_rw [edgeLambda, sum_filter, sq, sum_mul_sum, div_eq_mul_inv, sum_mul, mul_sum]
  rw [sum_comm]
  congr 1 with e₁
  rw [sum_comm]
  congr 1 with e₂
  congr 1 with L
  by_cases h₁ : L ⊆ e₁ <;> by_cases h₂ : L ⊆ e₂ <;> simp [h₁, h₂]

open scoped Classical in
/-- The identity `∑ L ⊆ I, x ^ L.ncard = (1 + x) ^ I.ncard`. -/
private lemma sum_pow_ncard_subset (hU : U.Finite) (hIU : I ⊆ U) (x : ℝ) :
    ∑ L ∈ hU.finite_subsets.toFinset with L ⊆ I, x ^ L.ncard = (1 + x) ^ I.ncard := by
  obtain ⟨I, rfl⟩ := (hU.subset hIU).exists_finset_coe
  have h : ({L ∈ hU.finite_subsets.toFinset | L ⊆ ↑I} : Finset (Set α)) =
      I.powerset.map ⟨(↑), coe_injective⟩ := by
    ext L
    simp only [mem_filter, Set.Finite.mem_toFinset, mem_map, mem_powerset]
    constructor
    · rintro ⟨-, hL⟩
      obtain ⟨L, rfl⟩ := (I.finite_toSet.subset hL).exists_finset_coe
      exact ⟨L, by exact_mod_cast hL, rfl⟩
    · rintro ⟨L, hL, rfl⟩
      exact ⟨(coe_subset.2 hL).trans hIU, coe_subset.2 hL⟩
  rw [h, sum_map, Set.ncard_coe_finset, add_comm, ← sum_pow_mul_eq_add_pow x 1 I]
  simp

open scoped Classical in
/-- The weights of the sets `L ⊆ I` with at least two elements in `Λ_{p / (q - p)}` sum to at most
`q ^ I.ncard` times the weights in `Λ_p`: the inner sum in the proof of Claim 4.10. -/
private lemma sum_inv_div_pow_le (hU : U.Finite) (hIU : I ⊆ U) (hp : 0 < p) (hpq : p < q) :
    ∑ L ∈ nontrivialSubsets hU with L ⊆ I, ((p / (q - p)) ^ L.ncard)⁻¹ ≤
      q ^ I.ncard * ∑ L ∈ nontrivialSubsets hU with L ⊆ I, (p ^ L.ncard)⁻¹ := by
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 ≤ (q - p) / p := div_nonneg (sub_nonneg.2 hpq.le) hp.le
  simp only [← inv_pow, inv_div]
  rcases lt_or_ge I.ncard 2 with hI | hI
  · have hempty : {L ∈ nontrivialSubsets hU | L ⊆ I} = ∅ := by
      refine filter_eq_empty_iff.2 ?_
      intro L hL hLI
      grind [(mem_filter.1 hL).2, Set.ncard_le_ncard hLI (hU.subset hIU)]
    simp [hempty]
  have hmem : I ∈ {L ∈ nontrivialSubsets hU | L ⊆ I} := by
    simpa [nontrivialSubsets] using ⟨hIU, hI⟩
  calc ∑ L ∈ nontrivialSubsets hU with L ⊆ I, ((q - p) / p) ^ L.ncard
      ≤ ∑ L ∈ hU.finite_subsets.toFinset with L ⊆ I, ((q - p) / p) ^ L.ncard :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
          fun _ _ _ ↦ pow_nonneg hqp _
    _ = q ^ I.ncard * p⁻¹ ^ I.ncard := by
        rw [sum_pow_ncard_subset hU hIU, ← mul_pow]
        congr 1
        field_simp
        ring
    _ ≤ q ^ I.ncard * ∑ L ∈ nontrivialSubsets hU with L ⊆ I, p⁻¹ ^ L.ncard := by
        gcongr
        exact single_le_sum (f := fun L ↦ p⁻¹ ^ L.ncard) (fun _ _ ↦ by positivity) hmem

/-- **Claim 4.9.** Let `𝒟` be a set of edges of `H` and `J` a set such that `H[J]` is not
`(p, R)`-Janson. A measure `f` supported on the edges of `𝒟` inside `J` satisfies
`(∑ e ∈ 𝒟, f e) ^ 2 ≤ R * Λ_p(f)`. -/
private lemma sq_sum_le_edgeLambda_of_not_isJanson (hV : V(H).Finite) {J : Set α} (hJV : J ⊆ V(H))
    (hR : 0 < R) (hJ : ¬ (H.induce J).IsJanson p R) {f : Set α → ℝ} (hf : 0 ≤ f)
    (h𝒟 : ∀ e ∈ 𝒟, e ∈ E(H)) (hsupp : ∀ e, f e ≠ 0 → e ∈ 𝒟 ∧ e ⊆ J) :
    (∑ e ∈ 𝒟, f e) ^ 2 ≤ R * edgeLambda (nontrivialSubsets hV) 𝒟 p f := by
  have hsupp' (e : Set α) (he : f e ≠ 0) : e ∈ E(H.induce J) ↔ e ∈ 𝒟 := by
    obtain ⟨he𝒟, heJ⟩ := hsupp e he
    exact iff_of_true ⟨h𝒟 e he𝒟, heJ⟩ he𝒟
  have := (not_isJanson_iff hR).1 hJ f hf
  rwa [mass_eq_sum_of_support 𝒟 hsupp', lambda_eq_sum_of_support 𝒟 hV hJV hsupp'] at this

end EdgeLambda

/-! ### Reweighting a measure by a random outcome -/

section Reweight

variable {𝒥 𝒟 : Finset (Set α)} {w ν : Set α → ℝ} {c x : ℝ} {e e₁ e₂ : Set α}

open scoped Classical in
/-- The weight of the outcomes `J ∈ 𝒥` that contain `e`. -/
private noncomputable def outcomeWeight (𝒥 : Finset (Set α)) (w : Set α → ℝ) (e : Set α) : ℝ :=
  ∑ J ∈ 𝒥 with e ⊆ J, w J

open scoped Classical in
/-- The measure `ν''_q` of the proof of Theorem 4.4 at the outcome `J`, for outcomes of weight
`w`: it gives an edge `e ∈ 𝒟` with `e ⊆ J` the mass `ν(e) * Z / P(e)`, where `Z` is the total weight
and `P(e)` the weight of the outcomes that contain `e`. -/
private noncomputable def reweight (𝒥 𝒟 : Finset (Set α)) (w ν : Set α → ℝ) (J e : Set α) : ℝ :=
  if e ∈ 𝒟 ∧ e ⊆ J then ν e * outcomeWeight 𝒥 w ∅ / outcomeWeight 𝒥 w e else 0

private lemma outcomeWeight_empty : outcomeWeight 𝒥 w ∅ = ∑ J ∈ 𝒥, w J := by
  simp [outcomeWeight]

private lemma outcomeWeight_nonneg (hw : 0 ≤ w) (e : Set α) : 0 ≤ outcomeWeight 𝒥 w e :=
  sum_nonneg fun J _ ↦ hw J

private lemma outcomeWeight_le (hw : 0 ≤ w) (e : Set α) :
    outcomeWeight 𝒥 w e ≤ outcomeWeight 𝒥 w ∅ := by
  classical
  rw [outcomeWeight_empty, outcomeWeight]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ ↦ hw J

/-- If `c * Z < P(e)` for some `e` and `c ≤ 1`, then the total weight `Z` is positive. -/
private lemma outcomeWeight_empty_pos (hw : 0 ≤ w) (hc : c ≤ 1)
    (hP : c * outcomeWeight 𝒥 w ∅ < outcomeWeight 𝒥 w e) : 0 < outcomeWeight 𝒥 w ∅ := by
  nlinarith [outcomeWeight_le (𝒥 := 𝒥) hw e, outcomeWeight_nonneg (𝒥 := 𝒥) hw ∅]

private lemma reweight_nonneg (hw : 0 ≤ w) (hν : 0 ≤ ν) (J : Set α) :
    0 ≤ reweight 𝒥 𝒟 w ν J := by
  intro e
  unfold reweight
  split_ifs
  · exact div_nonneg (mul_nonneg (hν e) (outcomeWeight_nonneg hw _)) (outcomeWeight_nonneg hw _)
  · exact le_rfl

private lemma mem_and_subset_of_reweight_ne_zero {J : Set α} (h : reweight 𝒥 𝒟 w ν J e ≠ 0) :
    e ∈ 𝒟 ∧ e ⊆ J := by
  by_contra he
  simp [reweight, he] at h

/-- The reweighted mass of `e` has weighted mean `ν(e)`. -/
private lemma sum_mul_reweight (he : e ∈ 𝒟) (hP : 0 < outcomeWeight 𝒥 w e) :
    ∑ J ∈ 𝒥, w J * reweight 𝒥 𝒟 w ν J e = outcomeWeight 𝒥 w ∅ * ν e := by
  classical
  simp only [reweight, he, true_and, mul_ite, mul_zero]
  rw [← sum_filter, ← sum_mul, ← outcomeWeight]
  field_simp

/-- **Claim 4.8.** The reweighted measures have weighted mean `ν`, so by the Cauchy–Schwarz
inequality the weighted mean of the squares of their masses is at least `e(ν) ^ 2`. -/
private lemma mul_sq_sum_le_sum_mul_sq_reweight (hw : 0 ≤ w) (hZ : 0 < outcomeWeight 𝒥 w ∅)
    (hP : ∀ e ∈ 𝒟, 0 < outcomeWeight 𝒥 w e) :
    outcomeWeight 𝒥 w ∅ * (∑ e ∈ 𝒟, ν e) ^ 2 ≤
      ∑ J ∈ 𝒥, w J * (∑ e ∈ 𝒟, reweight 𝒥 𝒟 w ν J e) ^ 2 := by
  have hmean : ∑ J ∈ 𝒥, w J * ∑ e ∈ 𝒟, reweight 𝒥 𝒟 w ν J e =
      outcomeWeight 𝒥 w ∅ * ∑ e ∈ 𝒟, ν e := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro e he
    exact sum_mul_reweight he (hP e he)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul 𝒥
    (r := fun J ↦ w J * ∑ e ∈ 𝒟, reweight 𝒥 𝒟 w ν J e) (f := w)
    (g := fun J ↦ w J * (∑ e ∈ 𝒟, reweight 𝒥 𝒟 w ν J e) ^ 2) (fun J _ ↦ hw J)
    (fun J _ ↦ mul_nonneg (hw J) (sq_nonneg _)) fun J _ ↦ le_of_eq (by ring)
  rw [hmean, ← outcomeWeight_empty (𝒥 := 𝒥) (w := w)] at hcs
  exact le_of_mul_le_mul_left (by linarith) hZ

/-- The bound `ν(e) * Z / P(e) ≤ ν(e) / c` when `c * Z < P(e)`. -/
private lemma mul_div_outcomeWeight_le (hw : 0 ≤ w) (hν : 0 ≤ ν e) (hc : 0 < c)
    (hP : c * outcomeWeight 𝒥 w ∅ < outcomeWeight 𝒥 w e) :
    ν e * outcomeWeight 𝒥 w ∅ / outcomeWeight 𝒥 w e ≤ ν e / c := by
  rw [div_le_div_iff₀ ((mul_nonneg hc.le (outcomeWeight_nonneg hw ∅)).trans_lt hP) hc]
  nlinarith [mul_le_mul_of_nonneg_left hP.le hν]

/-- The weighted mean of `ν_J(e₁) * ν_J(e₂)` in terms of the outcomes that contain both edges. -/
private lemma sum_mul_reweight_mul_eq (he₁ : e₁ ∈ 𝒟) (he₂ : e₂ ∈ 𝒟) :
    ∑ J ∈ 𝒥, w J * (reweight 𝒥 𝒟 w ν J e₁ * reweight 𝒥 𝒟 w ν J e₂) =
      outcomeWeight 𝒥 w (e₁ ∪ e₂) * (ν e₁ * outcomeWeight 𝒥 w ∅ / outcomeWeight 𝒥 w e₁ *
        (ν e₂ * outcomeWeight 𝒥 w ∅ / outcomeWeight 𝒥 w e₂)) := by
  classical
  rw [outcomeWeight.eq_def 𝒥 w (e₁ ∪ e₂), sum_filter, sum_mul]
  congr 1 with J
  simp only [reweight, he₁, he₂, true_and, Set.union_subset_iff]
  grind

/-- **Claim 4.10**, for one pair of edges: if the outcomes containing `e₁ ∪ e₂` have weight at
most `x * Z`, then the weighted mean of `ν_J(e₁) * ν_J(e₂)` is at most
`x * (ν(e₁) / c) * (ν(e₂) / c)`. -/
private lemma sum_mul_reweight_mul_le (hw : 0 ≤ w) (hν : 0 ≤ ν) (hc : 0 < c)
    (hP : ∀ e ∈ 𝒟, c * outcomeWeight 𝒥 w ∅ < outcomeWeight 𝒥 w e) (hx : 0 ≤ x)
    (hHarris : outcomeWeight 𝒥 w (e₁ ∪ e₂) ≤ x * outcomeWeight 𝒥 w ∅) (he₁ : e₁ ∈ 𝒟)
    (he₂ : e₂ ∈ 𝒟) :
    ∑ J ∈ 𝒥, w J * (reweight 𝒥 𝒟 w ν J e₁ * reweight 𝒥 𝒟 w ν J e₂) ≤
      x * outcomeWeight 𝒥 w ∅ * (ν e₁ / c * (ν e₂ / c)) := by
  have hr (e : Set α) : 0 ≤ ν e * outcomeWeight 𝒥 w ∅ / outcomeWeight 𝒥 w e :=
    div_nonneg (mul_nonneg (hν e) (outcomeWeight_nonneg hw _)) (outcomeWeight_nonneg hw _)
  rw [sum_mul_reweight_mul_eq he₁ he₂]
  exact mul_le_mul hHarris (mul_le_mul (mul_div_outcomeWeight_le hw (hν e₁) hc (hP e₁ he₁))
    (mul_div_outcomeWeight_le hw (hν e₂) hc (hP e₂ he₂)) (hr e₂) (div_nonneg (hν e₁) hc.le))
    (mul_nonneg (hr e₁) (hr e₂)) (mul_nonneg hx (outcomeWeight_nonneg hw _))

/-- Averaging a sum over pairs of edges with weights `w`. -/
private lemma sum_mul_sum_sum (w : Set α → ℝ) (Y G : Set α → Set α → ℝ) :
    ∑ J ∈ 𝒥, w J * ∑ e₁ ∈ 𝒟, ∑ e₂ ∈ 𝒟, Y J e₁ * Y J e₂ * G e₁ e₂ =
      ∑ e₁ ∈ 𝒟, ∑ e₂ ∈ 𝒟, (∑ J ∈ 𝒥, w J * (Y J e₁ * Y J e₂)) * G e₁ e₂ := by
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  congr 1 with e₁
  rw [sum_comm]
  congr 1 with e₂
  congr 1 with J
  ring

/-- The arithmetic of Claim 4.10: with `c = ((1 - a) * q) ^ s` and `i + j = 2 * s`,
`q ^ i * Z * (x / c) * (y / c) * q ^ j = Z / (1 - a) ^ (2 * s) * (x * y)`. -/
private lemma pow_mul_div_mul_div_mul_pow_eq {Z x y : ℝ} (hq : 0 < q) (ha : a < 1) {i j : ℕ}
    (hij : i + j = 2 * s) :
    q ^ i * Z * (x / ((1 - a) * q) ^ s * (y / ((1 - a) * q) ^ s)) * q ^ j =
      Z / (1 - a) ^ (2 * s) * (x * y) := by
  have ha₁ : 1 - a ≠ 0 := (sub_pos.2 ha).ne'
  have h2s : q ^ i * q ^ j = (q ^ s) ^ 2 := by rw [← pow_add, hij, pow_mul']
  rw [mul_pow, pow_mul']
  field_simp
  linear_combination Z * x * y * h2s

/-- **Claim 4.10.** If every edge lies in the random set with conditional probability more than
`((1 - a) * q) ^ s`, and the sets `L` with conditional probability at most `q ^ L.ncard`, then the
weighted mean of `Λ_{p / (q - p)}(ν_J)` is at most `Λ_p(ν) / (1 - a) ^ (2 * s)`. -/
private lemma sum_mul_edgeLambda_reweight_le {U : Set α} (hU : U.Finite) (hp : 0 < p) (hpq : p < q)
    (ha : a < 1) (hw : 0 ≤ w) (hν : 0 ≤ ν) (h𝒟U : ∀ e ∈ 𝒟, e ⊆ U) (h𝒟s : ∀ e ∈ 𝒟, e.ncard = s)
    (hP : ∀ e ∈ 𝒟, ((1 - a) * q) ^ s * outcomeWeight 𝒥 w ∅ < outcomeWeight 𝒥 w e)
    (hHarris : ∀ L ⊆ U, outcomeWeight 𝒥 w L ≤ q ^ L.ncard * outcomeWeight 𝒥 w ∅) :
    ∑ J ∈ 𝒥, w J * edgeLambda (nontrivialSubsets hU) 𝒟 (p / (q - p)) (reweight 𝒥 𝒟 w ν J) ≤
      outcomeWeight 𝒥 w ∅ / (1 - a) ^ (2 * s) * edgeLambda (nontrivialSubsets hU) 𝒟 p ν := by
  classical
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < p / (q - p) := div_pos hp (sub_pos.2 hpq)
  have hc : 0 < (1 - a) * q := mul_pos (sub_pos.2 ha) hq
  have hZ := outcomeWeight_nonneg (𝒥 := 𝒥) hw ∅
  simp only [edgeLambda_eq_sum_sum]
  rw [sum_mul_sum_sum, mul_sum]
  apply sum_le_sum
  intro e₁ he₁
  rw [mul_sum]
  apply sum_le_sum
  intro e₂ he₂
  have hcard : (e₁ ∪ e₂).ncard + (e₁ ∩ e₂).ncard = 2 * s := by
    rw [Set.ncard_union_add_ncard_inter _ _ (hU.subset (h𝒟U e₁ he₁)) (hU.subset (h𝒟U e₂ he₂)),
      h𝒟s e₁ he₁, h𝒟s e₂ he₂, two_mul]
  have h₁ : 0 ≤ ν e₁ := hν e₁
  have h₂ : 0 ≤ ν e₂ := hν e₂
  grw [sum_mul_reweight_mul_le hw hν (pow_pos hc s) hP (by positivity)
    (hHarris _ (Set.union_subset (h𝒟U e₁ he₁) (h𝒟U e₂ he₂))) he₁ he₂,
    sum_inv_div_pow_le hU (Set.inter_subset_left.trans (h𝒟U e₁ he₁)) hp hpq]
  rw [← mul_assoc, pow_mul_div_mul_div_mul_pow_eq hq ha hcard, mul_assoc]

end Reweight

/-! ### The random independent set -/

/-- The weight `q ^ J.ncard * (1 - q) ^ (U \ J).ncard` of the outcome `J` of the `q`-random subset
of `U`. -/
private noncomputable def randomSubsetWeight (U : Set α) (q : ℝ) (J : Set α) : ℝ :=
  q ^ J.ncard * (1 - q) ^ (U \ J).ncard

private lemma randomSubsetWeight_nonneg {U : Set α} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    0 ≤ randomSubsetWeight U q :=
  fun _ ↦ mul_nonneg (pow_nonneg hq₀ _) (pow_nonneg (sub_nonneg.2 hq₁) _)

open scoped Classical in
/-- The subsets of a finite set `U` that are independent in `𝒥`. -/
private noncomputable def indepSubsets {U : Set α} (hU : U.Finite) (𝒥 : Hypergraph α) :
    Finset (Set α) :=
  {J ∈ hU.finite_subsets.toFinset | 𝒥.IsIndep J}

private lemma indepProb_eq_outcomeWeight {U : Set α} (hU : U.Finite) {𝒥 : Hypergraph α}
    (h𝒥 : V(𝒥) = U) (L : Set α) :
    𝒥.indepProb q L = outcomeWeight (indepSubsets hU 𝒥) (randomSubsetWeight U q) L := by
  classical
  rw [indepProb_eq_sum hU h𝒥, ← sum_filter]
  rfl

/-- **Claims 4.8–4.10.** Let `𝒥` be a hypergraph on `V(H)` such that no `𝒥`-independent set `J` has
`H[J]` `(p / (q - p), R)`-Janson, and let `K` be a subhypergraph of `H` such that
`ℙ(e ⊆ V_q | V_q ∈ ℐ(𝒥)) > ((1 - a) * q) ^ s` for every edge `e` of `K`. Then
`e(ν) ^ 2 ≤ R / (1 - a) ^ (2 * s) * Λ_p(ν)` for every measure `ν` on `K`. -/
lemma sq_mass_le_of_indepProb {𝒥 K : Hypergraph α} (hV : V(H).Finite) (hH : H.IsUniform s)
    (hKV : V(K) ⊆ V(H)) (hKE : E(K) ⊆ E(H)) (h𝒥V : V(𝒥) = V(H)) (hp : 0 < p) (hpq : p < q)
    (hqa : q ≤ a) (ha : a < 1) (hR : 0 < R)
    (hJ : ∀ J, 𝒥.IsIndep J → ¬ (H.induce J).IsJanson (p / (q - p)) R) {ν : Set α → ℝ} (hν : 0 ≤ ν)
    (hP : ∀ e ∈ E(K), ((1 - a) * q) ^ s * 𝒥.indepProb q ∅ < 𝒥.indepProb q e) :
    K.mass ν ^ 2 ≤ R / (1 - a) ^ (2 * s) * K.lambda p ν := by
  classical
  rcases E(K).eq_empty_or_nonempty with hE | ⟨e₀, he₀⟩
  · simp [mass, lambda, weightedDegree, hE]
  have hq : 0 < q := hp.trans hpq
  have hq₁ : q ≤ 1 := hqa.trans ha.le
  have hHarris (L : Set α) (hL : L ⊆ V(H)) :=
    indepProb_le_pow_mul (H := 𝒥) (h𝒥V ▸ hV) (h𝒥V ▸ hL) hq.le hq₁
  simp only [indepProb_eq_outcomeWeight hV h𝒥V] at hP hHarris
  set 𝒟 := (finite_edgeSet (hV.subset hKV)).toFinset
  have h𝒟 (e : Set α) : e ∈ E(K) ↔ e ∈ 𝒟 := by simp [𝒟]
  simp only [h𝒟] at hP he₀
  have h𝒟H (e : Set α) (he : e ∈ 𝒟) : e ∈ E(H) := hKE ((h𝒟 e).2 he)
  have hw := randomSubsetWeight_nonneg (U := V(H)) hq.le hq₁
  have hZ := outcomeWeight_empty_pos hw (pow_le_one₀ (mul_nonneg (sub_nonneg.2 ha.le) hq.le)
    (by nlinarith)) (hP e₀ he₀)
  have h410 := sum_mul_edgeLambda_reweight_le hV hp hpq ha hw hν
    (fun e he ↦ (h𝒟H e he).subset_vertexSet) (fun e he ↦ hH e (h𝒟H e he)) hP hHarris
  rw [mass_eq_sum (hV.subset hKV), lambda_eq_sum_of_support 𝒟 hV hKV fun e _ ↦ h𝒟 e]
  refine le_of_mul_le_mul_left ?_ hZ
  calc outcomeWeight (indepSubsets hV 𝒥) (randomSubsetWeight V(H) q) ∅ * (∑ e ∈ 𝒟, ν e) ^ 2
      ≤ ∑ J ∈ indepSubsets hV 𝒥, randomSubsetWeight V(H) q J * (∑ e ∈ 𝒟,
          reweight (indepSubsets hV 𝒥) 𝒟 (randomSubsetWeight V(H) q) ν J e) ^ 2 :=
        mul_sq_sum_le_sum_mul_sq_reweight hw hZ fun e he ↦
          (mul_nonneg (pow_nonneg (by nlinarith) _) hZ.le).trans_lt (hP e he)
    _ ≤ ∑ J ∈ indepSubsets hV 𝒥, randomSubsetWeight V(H) q J *
          (R * edgeLambda (nontrivialSubsets hV) 𝒟 (p / (q - p))
            (reweight (indepSubsets hV 𝒥) 𝒟 (randomSubsetWeight V(H) q) ν J)) := by
        gcongr with J hJℐ
        · exact hw J
        obtain ⟨hJV, hJℐ⟩ := mem_filter.1 hJℐ
        exact sq_sum_le_edgeLambda_of_not_isJanson hV (hV.finite_subsets.mem_toFinset.1 hJV) hR
          (hJ J hJℐ) (reweight_nonneg hw hν J) h𝒟H fun e ↦ mem_and_subset_of_reweight_ne_zero
    _ ≤ R * (outcomeWeight (indepSubsets hV 𝒥) (randomSubsetWeight V(H) q) ∅ /
          (1 - a) ^ (2 * s) * edgeLambda (nontrivialSubsets hV) 𝒟 p ν) := by
        grw [← h410]
        simp only [mul_left_comm _ R, mul_sum, le_refl]
    _ = _ := by
        rw [edgeLambda, nontrivialSubsets]
        ring

end Hypergraph

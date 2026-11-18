/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Containers.Cover
public import InducedRamsey.Containers.Hardcover
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A container theorem for sets that are not Janson

Theorems 4.1 and 4.4 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. Every set `L` of vertices of a uniform
hypergraph `H` such that `H[L]` is not Janson lies in one of few containers `X`, and no `H[X]` is
Janson.

Theorem 4.4 is stated with the auxiliary hypergraph `H.jansonSets p R`, whose edges are the sets
`L ⊆ V(H)` such that `H[L]` is `(p, R)`-Janson. Its proof combines Theorem 4.2 applied to this
hypergraph with Theorem 3.7 applied to the `s`-uniform part of the up-set of each cover. The
measure on a container splits into its part on that up-set (Claim 4.7) and the rest, which is
controlled by averaging the reweighted measures `Hypergraph.reweight` over the `q`-random subset
conditioned on being independent (Claims 4.8–4.10).
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {s : ℕ} {p q a t R η : ℝ}

/-- The hypergraph on `V(H)` whose edges are the sets `L ⊆ V(H)` such that `H[L]` is
`(p, R)`-Janson. -/
def jansonSets (H : Hypergraph α) (p R : ℝ) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := {L | L ⊆ V(H) ∧ (H.induce L).IsJanson p R}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

/-- The `s`-uniform part `⟨C⟩_{= s}` of the up-set of `C` inside `U`. -/
def upsetUniform (C : Hypergraph α) (U : Set α) (s : ℕ) : Hypergraph α where
  vertexSet := U
  edgeSet := {e | e ⊆ U ∧ e.ncard = s ∧ ∃ c ∈ E(C), c ⊆ e}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

/-- A set of vertices independent in `C` is independent in `⟨C⟩_{= s}`. -/
lemma IsIndep.upsetUniform {C : Hypergraph α} {I U : Set α} (hI : C.IsIndep I) (hIU : I ⊆ U) :
    (C.upsetUniform U s).IsIndep I := by
  refine ⟨hIU, ?_⟩
  rintro e ⟨-, -, c, hc, hce⟩ hsub
  exact hI.2 c hc (hce.trans hsub)

/-- `1 ≤ s` when `0 < p ≤ x / (y s²)`, since the right-hand side vanishes for `s = 0`. -/
lemma one_le_of_le_div_mul_sq {x y : ℝ} (hp₀ : 0 < p) (hp : p ≤ x / (y * s ^ 2)) : 1 ≤ s := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · simp at hp
    linarith
  · exact h

/-! ### Measures with the same support -/

section Support

variable {K₁ K₂ : Hypergraph α} {f : Set α → ℝ}

lemma mass_eq_mass_of_support (h : ∀ e, f e ≠ 0 → (e ∈ E(K₁) ↔ e ∈ E(K₂))) :
    K₁.mass f = K₂.mass f :=
  finsum_mem_inter_support_eq' _ _ _ h

lemma weightedDegree_eq_weightedDegree_of_support (h : ∀ e, f e ≠ 0 → (e ∈ E(K₁) ↔ e ∈ E(K₂)))
    (L : Set α) : K₁.weightedDegree f L = K₂.weightedDegree f L :=
  finsum_mem_inter_support_eq' _ _ _ fun e he ↦ by simp [h e he]

lemma lambda_eq_lambda_of_support (hV : V(K₁) = V(K₂))
    (h : ∀ e, f e ≠ 0 → (e ∈ E(K₁) ↔ e ∈ E(K₂))) (p : ℝ) : K₁.lambda p f = K₂.lambda p f := by
  simp only [lambda, hV, weightedDegree_eq_weightedDegree_of_support h]

open scoped Classical in
/-- Splitting a measure on `K` into its parts on the edges that satisfy `P` and on the rest. -/
lemma mass_eq_mass_add_mass (hV : V(K₁).Finite) (P : Set α → Prop) (ν : Set α → ℝ) :
    K₁.mass ν = K₁.mass (fun e ↦ if e ∈ E(K₁) ∧ P e then ν e else 0) +
      K₁.mass (fun e ↦ if e ∈ E(K₁) ∧ ¬ P e then ν e else 0) := by
  simp only [mass_eq_sum hV, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro e he
  simp only [(finite_edgeSet hV).mem_toFinset.1 he, true_and]
  split_ifs <;> simp

end Support

/-! ### Sums over the subsets of a set -/

open scoped Classical in
/-- The sum of `f |L|` over the sets `L ⊆ I` is a sum over the powerset of a `Finset`. -/
lemma sum_subset_eq_sum_powerset {U I : Set α} (hU : U.Finite) (hIU : I ⊆ U) (f : ℕ → ℝ) :
    ∑ L ∈ hU.finite_subsets.toFinset with L ⊆ I, f L.ncard =
      ∑ t ∈ (hU.subset hIU).toFinset.powerset, f #t := by
  refine sum_nbij' (fun L ↦ (hU.subset hIU).toFinset.filter (· ∈ L)) (fun t ↦ (t : Set α))
    ?_ ?_ ?_ ?_ ?_
  · intro L _
    exact mem_powerset.2 (filter_subset _ _)
  · intro t ht
    have ht : (t : Set α) ⊆ I := by simpa [← coe_subset] using mem_powerset.1 ht
    simpa using ⟨ht.trans hIU, ht⟩
  · intro L hL
    have hLI := (mem_filter.1 hL).2
    ext x
    simpa using fun hx ↦ hLI hx
  · intro t ht
    have ht := mem_powerset.1 ht
    ext x
    simpa using fun hx ↦ (Set.Finite.mem_toFinset _).1 (ht hx)
  · intro L hL
    have hLI := (mem_filter.1 hL).2
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simpa using fun hx ↦ hLI hx

open scoped Classical in
/-- `∑_{L ⊆ I} x ^ |L| = (1 + x) ^ |I|`. -/
lemma sum_pow_ncard_subset {U I : Set α} (hU : U.Finite) (hIU : I ⊆ U) (x : ℝ) :
    ∑ L ∈ hU.finite_subsets.toFinset with L ⊆ I, x ^ L.ncard = (1 + x) ^ I.ncard := by
  rw [sum_subset_eq_sum_powerset hU hIU, Set.ncard_eq_toFinset_card I (hU.subset hIU), add_comm,
    ← sum_pow_mul_eq_add_pow x 1]
  simp

/-- The weights of the sets `L ⊆ I` with `|L| ≥ 2` in `Λ_{p / (q - p)}`, damped by `q ^ |I|`, are
at most the weights in `Λ_p`: the inner sum in the proof of Claim 4.10. -/
lemma sum_div_pow_le_sum_div_pow {U I : Set α} (hU : U.Finite) (hIU : I ⊆ U) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) [DecidablePred fun L : Set α ↦ 2 ≤ L.ncard ∧ L ⊆ I] :
    ∑ L ∈ hU.finite_subsets.toFinset with 2 ≤ L.ncard ∧ L ⊆ I,
        1 / q ^ I.ncard / (p / (q - p)) ^ L.ncard ≤
      ∑ L ∈ hU.finite_subsets.toFinset with 2 ≤ L.ncard ∧ L ⊆ I, 1 / p ^ L.ncard := by
  classical
  have hq : 0 < q := hp.trans hpq
  rcases lt_or_ge I.ncard 2 with hI | hI
  · refine (sum_eq_zero ?_).trans_le (sum_nonneg fun _ _ ↦ by positivity)
    intro L hL
    obtain ⟨hL2, hLI⟩ := (mem_filter.1 hL).2
    exact absurd (hL2.trans (Set.ncard_le_ncard hLI (hU.subset hIU))) (by grind)
  have hIU' : I ∈ (hU.finite_subsets.toFinset.filter fun L ↦ 2 ≤ L.ncard ∧ L ⊆ I) := by
    simpa using ⟨hIU, hI⟩
  refine le_trans ?_ (single_le_sum (fun L _ ↦ by positivity) hIU')
  calc ∑ L ∈ hU.finite_subsets.toFinset with 2 ≤ L.ncard ∧ L ⊆ I,
        1 / q ^ I.ncard / (p / (q - p)) ^ L.ncard
      ≤ ∑ L ∈ hU.finite_subsets.toFinset with L ⊆ I, 1 / q ^ I.ncard * ((q - p) / p) ^ L.ncard := by
        rw [sum_filter, sum_filter]
        apply sum_le_sum
        intro L _
        rw [div_eq_mul_inv _ ((p / (q - p)) ^ _), ← inv_pow, inv_div]
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact absurd h₁.2 h₂
        · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg (by linarith) hp.le) _)
        · exact le_rfl
    _ = 1 / p ^ I.ncard := by
      rw [← mul_sum, sum_pow_ncard_subset hU hIU, add_div' _ _ _ hp.ne', one_mul,
        add_sub_cancel, div_pow]
      field_simp

open scoped Classical in
/-- Exchanging the sum over `L` with the sums over pairs of edges containing `L`. -/
lemma sum_sum_sum_comm {β : Type*} [AddCommMonoid β] (A 𝒟 : Finset (Set α))
    (F : Set α → Set α → Set α → β) :
    ∑ L ∈ A, ∑ e₁ ∈ 𝒟 with L ⊆ e₁, ∑ e₂ ∈ 𝒟 with L ⊆ e₂, F L e₁ e₂ =
      ∑ e₁ ∈ 𝒟, ∑ e₂ ∈ 𝒟, ∑ L ∈ A with L ⊆ e₁ ∧ L ⊆ e₂, F L e₁ e₂ := by
  have h : ∀ L e₁, (if L ⊆ e₁ then ∑ e₂ ∈ 𝒟, (if L ⊆ e₂ then F L e₁ e₂ else 0) else 0) =
      ∑ e₂ ∈ 𝒟, if L ⊆ e₁ ∧ L ⊆ e₂ then F L e₁ e₂ else 0 := by
    intro L e₁
    split_ifs with h <;> simp [h]
  simp_rw [sum_filter, h]
  rw [sum_comm]
  exact sum_congr rfl fun e₁ _ ↦ sum_comm

/-! ### `Λ` over finite families of sets -/

section EdgeLambda

variable {𝒰 𝒟 : Finset (Set α)}

open scoped Classical in
/-- `∑_{L ∈ 𝒰, |L| ≥ 2} (∑_{e ∈ 𝒟, L ⊆ e} f e) ^ 2 / x ^ |L|`, the sum `Λ_x(f)` over finite
families `𝒰` of vertex sets and `𝒟` of edges. -/
noncomputable def edgeLambda (𝒰 𝒟 : Finset (Set α)) (x : ℝ) (f : Set α → ℝ) : ℝ :=
  ∑ L ∈ 𝒰 with 2 ≤ L.ncard, (∑ e ∈ 𝒟 with L ⊆ e, f e) ^ 2 / x ^ L.ncard

open scoped Classical in
/-- `Λ_x(f)` as a sum over pairs of edges. -/
lemma edgeLambda_eq_sum_sum (x : ℝ) (f : Set α → ℝ) :
    edgeLambda 𝒰 𝒟 x f = ∑ e₁ ∈ 𝒟, ∑ e₂ ∈ 𝒟,
      f e₁ * f e₂ * ∑ L ∈ 𝒰 with 2 ≤ L.ncard ∧ L ⊆ e₁ ∩ e₂, 1 / x ^ L.ncard := by
  unfold edgeLambda
  simp only [sq, sum_mul_sum, sum_div]
  rw [sum_sum_sum_comm]
  simp only [filter_filter, ← Set.subset_inter_iff, mul_sum]
  exact sum_congr rfl fun e₁ _ ↦ sum_congr rfl fun e₂ _ ↦ sum_congr rfl fun L _ ↦ by ring

/-- Averaging a sum over pairs of edges with weights `w`. -/
lemma sum_mul_sum_sum {𝒥 : Finset (Set α)} (w : Set α → ℝ) (Y : Set α → Set α → ℝ)
    (G : Set α → Set α → ℝ) :
    ∑ J ∈ 𝒥, w J * ∑ e₁ ∈ 𝒟, ∑ e₂ ∈ 𝒟, Y J e₁ * Y J e₂ * G e₁ e₂ =
      ∑ e₁ ∈ 𝒟, ∑ e₂ ∈ 𝒟, (∑ J ∈ 𝒥, w J * (Y J e₁ * Y J e₂)) * G e₁ e₂ := by
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e₁ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun e₂ _ ↦ sum_congr rfl fun J _ ↦ by ring

open scoped Classical in
/-- **Claim 4.9.** A measure supported on edges `𝒟 ⊆ E(H)` inside a set `J` such that `H[J]` is
not `(p, R)`-Janson satisfies `(∑ f) ^ 2 ≤ R Λ_p(f)`. -/
lemma sq_sum_le_edgeLambda_of_not_isJanson (hV : V(H).Finite) {J : Set α} (hJV : J ⊆ V(H))
    (hR : 0 < R) (hJ : ¬ (H.induce J).IsJanson p R) {f : Set α → ℝ} (hf : 0 ≤ f)
    (h𝒟 : ∀ e ∈ 𝒟, e ∈ E(H)) (hsupp : ∀ e, f e ≠ 0 → e ∈ 𝒟 ∧ e ⊆ J) :
    (∑ e ∈ 𝒟, f e) ^ 2 ≤ R * edgeLambda hV.finite_subsets.toFinset 𝒟 p f := by
  have hsupp' : ∀ e, f e ≠ 0 → (e ∈ E(H.induce J) ↔ e ∈ 𝒟) := fun e he ↦
    iff_of_true ⟨h𝒟 e (hsupp e he).1, (hsupp e he).2⟩ (hsupp e he).1
  have := (not_isJanson_iff hR).1 hJ f hf
  rwa [mass_eq_sum_of_support 𝒟 hsupp', lambda_eq_sum_of_support 𝒟 hV hJV hsupp'] at this

/-- **Claim 4.10.** If the weighted mean of `ν_J(e₁) ν_J(e₂)` is at most
`K μ(e₁) μ(e₂) / q ^ |e₁ ∩ e₂|` for all pairs of edges, then the weighted mean of
`Λ_{p / (q - p)}(ν_J)` is at most `K Λ_p(μ)`. -/
lemma sum_mul_edgeLambda_le {𝒥 : Finset (Set α)} {U : Set α} (hU : U.Finite)
    (h𝒟U : ∀ e ∈ 𝒟, e ⊆ U) (hp : 0 < p) (hpq : p < q) {K : ℝ} (hK : 0 ≤ K) {w μ : Set α → ℝ}
    (hμ : 0 ≤ μ) (Y : Set α → Set α → ℝ)
    (hpair : ∀ e₁ ∈ 𝒟, ∀ e₂ ∈ 𝒟,
      ∑ J ∈ 𝒥, w J * (Y J e₁ * Y J e₂) ≤ K * (μ e₁ * μ e₂ / q ^ (e₁ ∩ e₂).ncard)) :
    ∑ J ∈ 𝒥, w J * edgeLambda hU.finite_subsets.toFinset 𝒟 (p / (q - p)) (Y J) ≤
      K * edgeLambda hU.finite_subsets.toFinset 𝒟 p μ := by
  classical
  simp only [edgeLambda_eq_sum_sum]
  rw [sum_mul_sum_sum, mul_sum]
  apply sum_le_sum
  intro e₁ he₁
  rw [mul_sum]
  apply sum_le_sum
  intro e₂ he₂
  have hI : e₁ ∩ e₂ ⊆ U := Set.inter_subset_left.trans (h𝒟U e₁ he₁)
  calc (∑ J ∈ 𝒥, w J * (Y J e₁ * Y J e₂)) *
        ∑ L ∈ hU.finite_subsets.toFinset with 2 ≤ L.ncard ∧ L ⊆ e₁ ∩ e₂,
          1 / (p / (q - p)) ^ L.ncard
      ≤ K * (μ e₁ * μ e₂ / q ^ (e₁ ∩ e₂).ncard) *
        ∑ L ∈ hU.finite_subsets.toFinset with 2 ≤ L.ncard ∧ L ⊆ e₁ ∩ e₂,
          1 / (p / (q - p)) ^ L.ncard :=
        mul_le_mul_of_nonneg_right (hpair e₁ he₁ e₂ he₂) (sum_nonneg fun _ _ ↦ by
          have : 0 < p / (q - p) := div_pos hp (by linarith)
          positivity)
    _ = K * (μ e₁ * μ e₂ * ∑ L ∈ hU.finite_subsets.toFinset with 2 ≤ L.ncard ∧ L ⊆ e₁ ∩ e₂,
          1 / q ^ (e₁ ∩ e₂).ncard / (p / (q - p)) ^ L.ncard) := by
        simp only [mul_sum]
        exact sum_congr rfl fun L _ ↦ by ring
    _ ≤ K * (μ e₁ * μ e₂ * ∑ L ∈ hU.finite_subsets.toFinset with 2 ≤ L.ncard ∧ L ⊆ e₁ ∩ e₂,
          1 / p ^ L.ncard) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_div_pow_le_sum_div_pow hU hI hp hpq) (mul_nonneg (hμ e₁) (hμ e₂))) hK

end EdgeLambda

/-! ### Reweighting a measure by a random outcome -/

section Reweight

variable {𝒥 𝒟 : Finset (Set α)} {w μ : Set α → ℝ} {c x : ℝ} {e e₁ e₂ : Set α}

open scoped Classical in
/-- The weight `∑_{J ∈ 𝒥, e ⊆ J} w J` of the outcomes `J ∈ 𝒥` that contain `e`. -/
noncomputable def outcomeWeight (𝒥 : Finset (Set α)) (w : Set α → ℝ) (e : Set α) : ℝ :=
  ∑ J ∈ 𝒥 with e ⊆ J, w J

open scoped Classical in
/-- The measure `ν''_q` of the proof of Theorem 4.4 at the outcome `J`, for outcomes of weight
`w`: it gives an edge `e ⊆ J` the mass `μ(e) Z / P(e)`, where `Z` is the total weight and `P(e)`
the weight of the outcomes that contain `e`. -/
noncomputable def reweight (𝒥 : Finset (Set α)) (w μ : Set α → ℝ) (J e : Set α) : ℝ :=
  if e ⊆ J then μ e * outcomeWeight 𝒥 w ∅ / outcomeWeight 𝒥 w e else 0

lemma outcomeWeight_empty : outcomeWeight 𝒥 w ∅ = ∑ J ∈ 𝒥, w J := by
  simp [outcomeWeight]

lemma outcomeWeight_nonneg (hw : 0 ≤ w) (e : Set α) : 0 ≤ outcomeWeight 𝒥 w e :=
  sum_nonneg fun J _ ↦ hw J

lemma outcomeWeight_le (hw : 0 ≤ w) (e : Set α) :
    outcomeWeight 𝒥 w e ≤ outcomeWeight 𝒥 w ∅ := by
  classical
  rw [outcomeWeight_empty, outcomeWeight]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ ↦ hw J

lemma reweight_nonneg (hw : 0 ≤ w) (hμ : 0 ≤ μ) (J e : Set α) : 0 ≤ reweight 𝒥 w μ J e := by
  unfold reweight
  split_ifs
  · exact div_nonneg (mul_nonneg (hμ e) (outcomeWeight_nonneg hw _)) (outcomeWeight_nonneg hw _)
  · exact le_rfl

/-- The reweighted mass of `e` has weighted mean `μ(e)`. -/
lemma sum_mul_reweight (hP : μ e ≠ 0 → 0 < outcomeWeight 𝒥 w e) :
    ∑ J ∈ 𝒥, w J * reweight 𝒥 w μ J e = outcomeWeight 𝒥 w ∅ * μ e := by
  classical
  by_cases h : μ e = 0
  · simp [reweight, h]
  have hPe := (hP h).ne'
  unfold reweight
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, ← sum_mul]
  change outcomeWeight 𝒥 w e * _ = _
  field_simp

/-- **Claim 4.8.** The reweighted measures have weighted mean `μ`, so by the Cauchy–Schwarz
inequality the weighted mean of the squares of their masses is at least `e(μ) ^ 2`. -/
lemma sq_sum_le_sum_mul_sq_reweight (hw : 0 ≤ w) (hZ : 0 < outcomeWeight 𝒥 w ∅)
    (hP : ∀ e, μ e ≠ 0 → 0 < outcomeWeight 𝒥 w e) :
    (∑ e ∈ 𝒟, μ e) ^ 2 ≤
      (∑ J ∈ 𝒥, w J * (∑ e ∈ 𝒟, reweight 𝒥 w μ J e) ^ 2) / outcomeWeight 𝒥 w ∅ := by
  have hmean : ∑ J ∈ 𝒥, w J * ∑ e ∈ 𝒟, reweight 𝒥 w μ J e =
      outcomeWeight 𝒥 w ∅ * ∑ e ∈ 𝒟, μ e := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ ↦ sum_mul_reweight (hP e)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul 𝒥
    (r := fun J ↦ w J * ∑ e ∈ 𝒟, reweight 𝒥 w μ J e) (f := w)
    (g := fun J ↦ w J * (∑ e ∈ 𝒟, reweight 𝒥 w μ J e) ^ 2) (fun J _ ↦ hw J)
    (fun J _ ↦ mul_nonneg (hw J) (sq_nonneg _)) fun J _ ↦ le_of_eq (by ring)
  rw [hmean, ← outcomeWeight_empty (𝒥 := 𝒥) (w := w)] at hcs
  rw [le_div_iff₀ hZ]
  nlinarith

/-- `μ(e) Z / P(e) ≤ μ(e) / c` when `c Z < P(e)`. -/
lemma mul_div_outcomeWeight_le (hw : 0 ≤ w) (hμ : 0 ≤ μ e) (hc : 0 < c)
    (hP : μ e ≠ 0 → c * outcomeWeight 𝒥 w ∅ < outcomeWeight 𝒥 w e) :
    μ e * outcomeWeight 𝒥 w ∅ / outcomeWeight 𝒥 w e ≤ μ e / c := by
  rcases hμ.eq_or_lt with h | h
  · simp [← h]
  have hP' := hP h.ne'
  rw [div_le_div_iff₀ ((mul_nonneg hc.le (outcomeWeight_nonneg hw ∅)).trans_lt hP') hc]
  nlinarith [mul_lt_mul_of_pos_left hP' h]

open scoped Classical in
/-- The weighted sum of products of two indicators is the weight of the outcomes that contain
both sets. -/
lemma sum_mul_ite_mul_ite (r₁ r₂ : ℝ) :
    ∑ J ∈ 𝒥, w J * ((if e₁ ⊆ J then r₁ else 0) * (if e₂ ⊆ J then r₂ else 0)) =
      outcomeWeight 𝒥 w (e₁ ∪ e₂) * (r₁ * r₂) := by
  rw [outcomeWeight, sum_filter, sum_mul]
  congr 1 with J
  simp only [Set.union_subset_iff]
  split_ifs <;> simp_all

/-- **Claim 4.10**, for one pair of edges: if the outcomes containing `e₁ ∪ e₂` have weight at
most `x Z`, then the weighted mean of `ν_J(e₁) ν_J(e₂)` is at most `x (μ(e₁) / c) (μ(e₂) / c)`. -/
lemma sum_mul_reweight_mul_le (hw : 0 ≤ w) (hμ : 0 ≤ μ) (hc : 0 < c)
    (hP : ∀ e, μ e ≠ 0 → c * outcomeWeight 𝒥 w ∅ < outcomeWeight 𝒥 w e) (hx : 0 ≤ x)
    (hHarris : outcomeWeight 𝒥 w (e₁ ∪ e₂) ≤ x * outcomeWeight 𝒥 w ∅) :
    ∑ J ∈ 𝒥, w J * (reweight 𝒥 w μ J e₁ * reweight 𝒥 w μ J e₂) ≤
      x * outcomeWeight 𝒥 w ∅ * (μ e₁ / c * (μ e₂ / c)) := by
  have hr : ∀ e, 0 ≤ μ e * outcomeWeight 𝒥 w ∅ / outcomeWeight 𝒥 w e := fun e ↦
    div_nonneg (mul_nonneg (hμ e) (outcomeWeight_nonneg hw _)) (outcomeWeight_nonneg hw _)
  unfold reweight
  rw [sum_mul_ite_mul_ite]
  exact mul_le_mul hHarris (mul_le_mul (mul_div_outcomeWeight_le hw (hμ e₁) hc (hP e₁))
    (mul_div_outcomeWeight_le hw (hμ e₂) hc (hP e₂)) (hr e₂) (div_nonneg (hμ e₁) hc.le))
    (mul_nonneg (hr e₁) (hr e₂)) (mul_nonneg hx (outcomeWeight_nonneg hw _))

end Reweight

/-! ### The proof of Theorem 4.4 -/

/-- The arithmetic of Claim 4.10: with `c = ((1 - a) q) ^ s` and `i + j = 2s`,
`q ^ i Z (x / c) (y / c) = Z (1 - a) ^ (-2s) x y / q ^ j`. -/
lemma pow_mul_div_mul_div_eq {Z x y : ℝ} (hq : 0 < q) (ha : a < 1) {i j : ℕ}
    (hij : i + j = 2 * s) :
    q ^ i * Z * (x / ((1 - a) * q) ^ s * (y / ((1 - a) * q) ^ s)) =
      Z / (1 - a) ^ (2 * s) * (x * y / q ^ j) := by
  have ha₁ : 1 - a ≠ 0 := (sub_pos.2 ha).ne'
  have hqj := pow_pos hq j
  have h2s : q ^ i * q ^ j = q ^ (2 * s) := by rw [← pow_add, hij]
  field_simp
  rw [← pow_mul, mul_pow, mul_comm s 2, ← h2s]
  ring

/-- If `c Z < P(e)` for some edge and `c ≤ 1`, then the total weight `Z` is positive. -/
lemma outcomeWeight_empty_pos {𝒥 : Finset (Set α)} {w : Set α → ℝ} {c : ℝ} {e : Set α}
    (hw : 0 ≤ w) (hc₁ : c ≤ 1) (hP : c * outcomeWeight 𝒥 w ∅ < outcomeWeight 𝒥 w e) :
    0 < outcomeWeight 𝒥 w ∅ := by
  by_contra hZ
  nlinarith [outcomeWeight_le (𝒥 := 𝒥) hw e]

open scoped Classical in
/-- **Claims 4.8–4.10.** Let `𝒥 = ∂_T J` and let `μ` be a measure on the edges of `H[X]` none of
which lies in the cover `C_T`, so that `ℙ(e ⊆ V_q | V_q ∈ ℐ(𝒥)) > ((1 - a) q) ^ s` on its support.
If no `𝒥`-independent set `J` has `H[J]` `(p / (q - p), η R)`-Janson, then
`e(μ) ^ 2 ≤ η R (1 - a) ^ (-2s) Λ_p(μ)`. The proof averages the measures `Hypergraph.reweight`
over the `q`-random subset `V_q` conditioned on `V_q ∈ ℐ(𝒥)`. -/
lemma sq_mass_le_of_indepProb {𝒥 : Hypergraph α} (hV : V(H).Finite) (hH : H.IsUniform s)
    {X : Set α} (hXV : X ⊆ V(H)) (h𝒥V : V(𝒥) = V(H)) (hp : 0 < p) (hpq : 2 * p ≤ q)
    (hqa : q ≤ a) (ha : a < 1) (hηR : 0 < η * R)
    (hJ : ∀ J, 𝒥.IsIndep J → ¬ (H.induce J).IsJanson (p / (q - p)) (η * R))
    {μ : Set α → ℝ} (hμ : 0 ≤ μ) (hμK : ∀ e, μ e ≠ 0 → e ∈ E(H.induce X))
    (hP : ∀ e, μ e ≠ 0 → ((1 - a) * q) ^ s * 𝒥.indepProb q ∅ < 𝒥.indepProb q e) :
    (H.induce X).mass μ ^ 2 ≤ η * R / (1 - a) ^ (2 * s) * (H.induce X).lambda p μ := by
  have hq : 0 < q := by linarith
  have hE : E(H.induce X).Finite := finite_edgeSet (hV.subset hXV)
  set 𝒟 := hE.toFinset
  set 𝒥f := hV.finite_subsets.toFinset.filter 𝒥.IsIndep
  set w : Set α → ℝ := fun J ↦ q ^ J.ncard * (1 - q) ^ (V(H) \ J).ncard
  set c := ((1 - a) * q) ^ s
  have hw : 0 ≤ w := fun J ↦ mul_nonneg (pow_nonneg hq.le _) (pow_nonneg (by linarith) _)
  have hprob : ∀ L, 𝒥.indepProb q L = outcomeWeight 𝒥f w L := fun L ↦ by
    rw [indepProb_eq_sum hV h𝒥V, ← sum_filter]
    rfl
  have h𝒟 : ∀ e, μ e ≠ 0 → (e ∈ E(H.induce X) ↔ e ∈ 𝒟) := fun e _ ↦ hE.mem_toFinset.symm
  rw [mass_eq_sum_of_support 𝒟 h𝒟, lambda_eq_sum_of_support 𝒟 hV hXV h𝒟]
  change (∑ e ∈ 𝒟, μ e) ^ 2 ≤ η * R / (1 - a) ^ (2 * s) * edgeLambda _ 𝒟 p μ
  by_cases hall : ∀ e ∈ 𝒟, μ e = 0
  · rw [sum_eq_zero hall, sq, zero_mul]
    have := pow_pos (sub_pos.2 ha) (2 * s)
    exact mul_nonneg (by positivity)
      (sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg hp.le _))
  push Not at hall
  obtain ⟨e₀, -, he₀⟩ := hall
  simp only [hprob] at hP
  have hc : 0 < c := pow_pos (mul_pos (sub_pos.2 ha) hq) s
  have hZ : 0 < outcomeWeight 𝒥f w ∅ := outcomeWeight_empty_pos hw
    (pow_le_one₀ (mul_nonneg (sub_pos.2 ha).le hq.le) (by nlinarith)) (hP e₀ he₀)
  have hPpos : ∀ e, μ e ≠ 0 → 0 < outcomeWeight 𝒥f w e := fun e he ↦
    (mul_pos hc hZ).trans (hP e he)
  have h49 : ∀ J ∈ 𝒥f, (∑ e ∈ 𝒟, reweight 𝒥f w μ J e) ^ 2 ≤
      η * R * edgeLambda hV.finite_subsets.toFinset 𝒟 (p / (q - p)) (reweight 𝒥f w μ J) := by
    intro J hJmem
    obtain ⟨hJU, hJi⟩ := mem_filter.1 hJmem
    refine sq_sum_le_edgeLambda_of_not_isJanson hV (hV.finite_subsets.mem_toFinset.1 hJU) hηR
      (hJ J hJi) (reweight_nonneg hw hμ J) (fun e he ↦ (hE.mem_toFinset.1 he).1) ?_
    intro e he
    unfold reweight at he
    split_ifs at he with heJ
    · exact ⟨hE.mem_toFinset.2 (hμK e fun h ↦ by simp [h] at he), heJ⟩
    · exact absurd rfl he
  have h410 := sum_mul_edgeLambda_le (𝒥 := 𝒥f) (w := w) (q := q) hV (fun e he ↦
      (hE.mem_toFinset.1 he).2.trans hXV) hp (by linarith)
      (div_nonneg (outcomeWeight_nonneg hw ∅) (pow_nonneg (sub_pos.2 ha).le _)) hμ
      (reweight 𝒥f w μ) fun e₁ he₁ e₂ he₂ ↦ by
    have he₁' := hE.mem_toFinset.1 he₁
    have he₂' := hE.mem_toFinset.1 he₂
    rw [← pow_mul_div_mul_div_eq hq ha (i := (e₁ ∪ e₂).ncard) (by
      rw [Set.ncard_union_add_ncard_inter _ _ (hV.subset (he₁'.2.trans hXV))
        (hV.subset (he₂'.2.trans hXV)), hH e₁ he₁'.1, hH e₂ he₂'.1]
      ring)]
    refine sum_mul_reweight_mul_le hw hμ hc hP (pow_nonneg hq.le _) ?_
    rw [← hprob, ← hprob]
    exact indepProb_le_pow_mul (h𝒥V ▸ hV)
      (h𝒥V ▸ Set.union_subset (he₁'.2.trans hXV) (he₂'.2.trans hXV)) hq.le
      (hqa.trans ha.le)
  calc (∑ e ∈ 𝒟, μ e) ^ 2
      ≤ (∑ J ∈ 𝒥f, w J * (∑ e ∈ 𝒟, reweight 𝒥f w μ J e) ^ 2) / outcomeWeight 𝒥f w ∅ :=
        sq_sum_le_sum_mul_sq_reweight hw hZ hPpos
    _ ≤ (∑ J ∈ 𝒥f, w J * (η * R * edgeLambda hV.finite_subsets.toFinset 𝒟 (p / (q - p))
          (reweight 𝒥f w μ J))) / outcomeWeight 𝒥f w ∅ := by
        gcongr with J hJ
        · exact hw J
        · exact h49 J hJ
    _ = η * R * (∑ J ∈ 𝒥f, w J * edgeLambda hV.finite_subsets.toFinset 𝒟 (p / (q - p))
          (reweight 𝒥f w μ J)) / outcomeWeight 𝒥f w ∅ := by
        rw [mul_sum]
        exact congrArg (· / _) (sum_congr rfl fun J _ ↦ by ring)
    _ ≤ η * R * (outcomeWeight 𝒥f w ∅ / (1 - a) ^ (2 * s) *
          edgeLambda hV.finite_subsets.toFinset 𝒟 p μ) / outcomeWeight 𝒥f w ∅ := by
        gcongr
    _ = η * R / (1 - a) ^ (2 * s) * edgeLambda hV.finite_subsets.toFinset 𝒟 p μ := by
        field_simp

open scoped Classical in
/-- **Claim 4.7.** If the part of `ν` on the edges of `C'` carries at least half of the mass of
`ν`, where `C'[X]` is not `(p, 2⁻⁸ p |X|)`-Janson and `R ≥ 2⁻⁶ p |V(H)|`, then
`e(ν) ^ 2 ≤ R Λ_p(ν)` on `H[X]`. -/
lemma sq_mass_le_of_mass_le_two_mul (hV : V(H).Finite) (hp₀ : 0 < p)
    (hR : p * V(H).ncard / 2 ^ 6 ≤ R) {C' : Hypergraph α} {X : Set α} (hXV : X ⊆ V(H))
    (hne : X.Nonempty) (hX : ¬ (C'.induce X).IsJanson p (1 / 2 ^ 8 * p * X.ncard))
    {ν : Set α → ℝ} (hν : 0 ≤ ν)
    (hmass : (H.induce X).mass ν ≤
      2 * (H.induce X).mass (fun e ↦ if e ∈ E(H.induce X) ∧ e ∈ E(C') then ν e else 0)) :
    (H.induce X).mass ν ^ 2 ≤ R * (H.induce X).lambda p ν := by
  set K := H.induce X
  set ρ : Set α → ℝ := fun e ↦ if e ∈ E(K) ∧ e ∈ E(C') then ν e else 0
  have hρ : 0 ≤ ρ := fun e ↦ by simp only [ρ]; split_ifs; exacts [hν e, le_rfl]
  have hsupp : ∀ e, ρ e ≠ 0 → (e ∈ E(C'.induce X) ↔ e ∈ E(K)) := fun e he ↦ by
    have h : e ∈ E(K) ∧ e ∈ E(C') := by
      by_contra h
      simp [ρ, h] at he
    exact iff_of_true ⟨h.2, h.1.2⟩ h.1
  have hR₁ : 0 < 1 / 2 ^ 8 * p * X.ncard := by
    have := (Set.ncard_pos (hV.subset hXV)).2 hne
    positivity
  have hρbound := (not_isJanson_iff hR₁).1 hX ρ hρ
  rw [mass_eq_mass_of_support hsupp,
    lambda_eq_lambda_of_support (K₁ := C'.induce X) (K₂ := K) rfl hsupp] at hρbound
  have hlam := lambda_mono (H := K) (hV.subset hXV) hp₀ hρ fun e ↦ by
    simp only [ρ]; split_ifs; exacts [le_rfl, hν e]
  have hn : (X.ncard : ℝ) ≤ V(H).ncard := by exact_mod_cast Set.ncard_le_ncard hXV hV
  have hΛ := lambda_nonneg (H := K) (ν := ν) hp₀
  calc K.mass ν ^ 2 ≤ 4 * K.mass ρ ^ 2 := by nlinarith [mass_nonneg (H := K) hν]
    _ ≤ 4 * (1 / 2 ^ 8 * p * X.ncard * K.lambda p ν) := by
      nlinarith [mul_le_mul_of_nonneg_left hlam hR₁.le]
    _ ≤ R * K.lambda p ν := by
      nlinarith [mul_le_mul_of_nonneg_right (show p * X.ncard / 2 ^ 6 ≤ R by nlinarith) hΛ]

open scoped Classical in
/-- **Claims 4.8–4.10 applied.** If the part `μ` of `ν` off the edges of `⟨C⟩_{= s}` carries at
least half of the mass of `ν`, where every set outside the cover `C` has large conditional
probability, then `e(ν) ^ 2 ≤ R Λ_p(ν)` on `H[X]`. -/
lemma sq_mass_le_of_mass_le_two_mul_off (hV : V(H).Finite) (hH : H.IsUniform s) (hs : 1 ≤ s)
    (hp₀ : 0 < p) (hpq : 2 * p ≤ q) (hqa : q ≤ a) (ha : a < 1) (hR₀ : 0 < R) (hη₀ : 0 < η)
    (hη : η ≤ (1 - a) ^ (2 * s) / 4) {T : Set α} {C : Hypergraph α}
    (hC : ∀ L ⊆ V(H), L.Nonempty → L ∉ E(C) →
      ((1 - a) * q) ^ L.ncard * ((H.jansonSets (p / (q - p)) (η * R)).weakLink T).indepProb q ∅ <
        ((H.jansonSets (p / (q - p)) (η * R)).weakLink T).indepProb q L)
    {X : Set α} (hXV : X ⊆ V(H)) {ν : Set α → ℝ} (hν : 0 ≤ ν)
    (hmass : (H.induce X).mass ν ≤ 2 * (H.induce X).mass
      (fun e ↦ if e ∈ E(H.induce X) ∧ e ∉ E(upsetUniform C V(H) s) then ν e else 0)) :
    (H.induce X).mass ν ^ 2 ≤ R * (H.induce X).lambda p ν := by
  set K := H.induce X
  set J := H.jansonSets (p / (q - p)) (η * R)
  set μ : Set α → ℝ := fun e ↦ if e ∈ E(K) ∧ e ∉ E(upsetUniform C V(H) s) then ν e else 0
  have hμ : 0 ≤ μ := fun e ↦ by simp only [μ]; split_ifs; exacts [hν e, le_rfl]
  have hμK : ∀ e, μ e ≠ 0 → e ∈ E(K) ∧ e ∉ E(upsetUniform C V(H) s) := fun e he ↦ by
    by_contra h
    simp [μ, h] at he
  have hP : ∀ e, μ e ≠ 0 →
      ((1 - a) * q) ^ s * (J.weakLink T).indepProb q ∅ < (J.weakLink T).indepProb q e := by
    intro e he
    obtain ⟨heK, heC'⟩ := hμK e he
    rw [← hH e heK.1]
    refine hC e (heK.2.trans hXV) (Set.nonempty_of_ncard_ne_zero (by rw [hH e heK.1]; grind))
      fun heC ↦ heC' ⟨heK.2.trans hXV, hH e heK.1, e, heC, subset_rfl⟩
  have hkey := sq_mass_le_of_indepProb (𝒥 := J.weakLink T) hV hH hXV rfl hp₀ hpq hqa ha
    (mul_pos hη₀ hR₀) (fun I hI hJan ↦ hI.of_link.2 I ⟨hI.1, hJan⟩ subset_rfl) hμ
    (fun e he ↦ (hμK e he).1) hP
  have hlam := lambda_mono (H := K) (hV.subset hXV) hp₀ hμ fun e ↦ by
    simp only [μ]; split_ifs; exacts [le_rfl, hν e]
  have hηR : η * R / (1 - a) ^ (2 * s) ≤ R / 4 := by
    rw [div_le_iff₀ (pow_pos (by linarith) _)]
    nlinarith
  calc K.mass ν ^ 2 ≤ 4 * K.mass μ ^ 2 := by nlinarith [mass_nonneg (H := K) hν]
    _ ≤ 4 * (η * R / (1 - a) ^ (2 * s) * K.lambda p μ) := by linarith
    _ ≤ R * K.lambda p ν := by
      nlinarith [mul_le_mul hηR hlam (lambda_nonneg hp₀) (by positivity : (0 : ℝ) ≤ R / 4)]

/-- The measure on `H[∅]` has mass zero when every edge of `H` is nonempty. -/
lemma mass_induce_empty (hH : ∀ e ∈ E(H), e.Nonempty) (ν : Set α → ℝ) :
    (H.induce ∅).mass ν = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero fun e he ↦
    absurd (Set.subset_empty_iff.1 he.2) (hH e he.1).ne_empty

open scoped Classical in
/-- **The containers of Theorem 4.4 are not Janson.** Let `C` be the cover given by Theorem 4.2
for the fingerprint `T` of the hypergraph `J = H.jansonSets (p / (q - p)) (η R)`, and let `X` be a
container of Theorem 3.7 for `⟨C⟩_{= s}`, so that `⟨C⟩_{= s}[X]` is not `(p, 2⁻⁸ p |X|)`-Janson
when `X` is nonempty. Then `H[X]` is not `(p, R)`-Janson. -/
lemma not_isJanson_induce_of_cover (hV : V(H).Finite) (hH : H.IsUniform s) (hs : 1 ≤ s)
    (hp₀ : 0 < p) (hpq : 2 * p ≤ q) (hqa : q ≤ a) (ha : a < 1)
    (hR : p * V(H).ncard / 2 ^ 6 ≤ R) (hR₀ : 0 < R) (hη₀ : 0 < η)
    (hη : η ≤ (1 - a) ^ (2 * s) / 4) {T : Set α} {C : Hypergraph α}
    (hC : ∀ L ⊆ V(H), L.Nonempty → L ∉ E(C) →
      ((1 - a) * q) ^ L.ncard * ((H.jansonSets (p / (q - p)) (η * R)).weakLink T).indepProb q ∅ <
        ((H.jansonSets (p / (q - p)) (η * R)).weakLink T).indepProb q L)
    {X : Set α} (hXV : X ⊆ V(H))
    (hX : X.Nonempty →
      ¬ ((upsetUniform C V(H) s).induce X).IsJanson p (1 / 2 ^ 8 * p * X.ncard)) :
    ¬ (H.induce X).IsJanson p R := by
  rw [not_isJanson_iff hR₀]
  intro ν hν
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [mass_induce_empty (fun e he ↦ Set.nonempty_of_ncard_ne_zero (by rw [hH e he]; grind))]
    simpa using mul_nonneg hR₀.le (lambda_nonneg hp₀)
  have hsplit := mass_eq_mass_add_mass (K₁ := H.induce X) (hV.subset hXV)
    (· ∈ E(upsetUniform C V(H) s)) ν
  rcases le_or_gt ((H.induce X).mass ν)
      (2 * (H.induce X).mass fun e ↦
        if e ∈ E(H.induce X) ∧ e ∈ E(upsetUniform C V(H) s) then ν e else 0) with hA | hB
  · exact sq_mass_le_of_mass_le_two_mul hV hp₀ hR hXV hne (hX hne) hν hA
  · exact sq_mass_le_of_mass_le_two_mul_off hV hH hs hp₀ hpq hqa ha hR₀ hη₀ hη hC hXV hν
      (by linarith)

/-- **Theorem 4.4.** Let `H` be an `s`-uniform hypergraph on `n` vertices, and let
`0 < p ≤ 1 / (2¹¹ s²)`, `2p ≤ q ≤ a < 1`, `R ≥ 2⁻⁶ p n` and `0 < η ≤ (1 - a) ^ (2s) / 4`. For
every independent set `I` of `H.jansonSets (p / (q - p)) (η R)` there is a pair `(S, T) = g I`
with `S ∪ T ⊆ I ⊆ f (S, T)`, where `|S| ≤ 2¹¹ p s² n`, `|T| ≤ q n / a` and `H[f (S, T)]` is not
`(p, R)`-Janson. -/
theorem exists_containers_fingerprints_not_isJanson (hV : V(H).Finite) (hH : H.IsUniform s)
    (hs : s ≤ V(H).ncard) (hp₀ : 0 < p) (hp : p ≤ 1 / (2 ^ 11 * s ^ 2)) (hpq : 2 * p ≤ q)
    (hqa : q ≤ a) (ha : a < 1) (hR : p * V(H).ncard / 2 ^ 6 ≤ R) (hη₀ : 0 < η)
    (hη : η ≤ (1 - a) ^ (2 * s) / 4) :
    ∃ (𝒴 : Set (Set α × Set α)) (g : Set α → Set α × Set α) (f : Set α × Set α → Set α),
      (∀ I, (H.jansonSets (p / (q - p)) (η * R)).IsIndep I →
        g I ∈ 𝒴 ∧ (g I).1 ∪ (g I).2 ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S T, (S, T) ∈ 𝒴 → S.ncard ≤ 2 ^ 11 * p * s ^ 2 * V(H).ncard ∧
        T.ncard ≤ q * V(H).ncard / a ∧ f (S, T) ⊆ V(H) ∧
        ¬ (H.induce (f (S, T))).IsJanson p R := by
  classical
  have hs₁ := one_le_of_le_div_mul_sq hp₀ hp
  have hn : (1 : ℝ) ≤ V(H).ncard := by exact_mod_cast hs₁.trans hs
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  set J := H.jansonSets (p / (q - p)) (η * R)
  obtain ⟨𝒯, φ, hφ, h𝒯⟩ := exists_fingerprints_covers (H := J) hV (by linarith) hqa ha
  choose! C hCprob hCind using fun T hT ↦
    let ⟨_, C, _, _, hprob, hind⟩ := h𝒯 T hT
    (⟨C, hprob, hind⟩ : ∃ C : Hypergraph α, (∀ L ⊆ V(H), L.Nonempty → L ∉ E(C) →
      ((1 - a) * q) ^ L.ncard * (J.weakLink T).indepProb q ∅ < (J.weakLink T).indepProb q L) ∧
      ∀ I, J.IsIndep I → φ I = T → C.IsIndep I)
  choose 𝒮 g' f' hg' h𝒮 using fun T ↦ exists_containers_not_isJanson
    (H := upsetUniform (C T) V(H) s) (ζ := 1 / 2 ^ 8) hV (fun e he ↦ he.2.1) (by norm_num)
    (by norm_num) hp₀ (hp.trans_eq (by ring))
  refine ⟨{Y | Y.2 ∈ 𝒯 ∧ Y.1 ∈ 𝒮 Y.2}, fun I ↦ (g' (φ I) I, φ I), fun Y ↦ f' Y.2 Y.1, ?_, ?_⟩
  · intro I hI
    obtain ⟨hT, hTI⟩ := hφ I hI
    obtain ⟨h₁, h₂, h₃⟩ := hg' (φ I) I ((hCind (φ I) hT I hI rfl).upsetUniform hI.1)
    exact ⟨⟨hT, h₁⟩, Set.union_subset h₂ hTI, h₃⟩
  · rintro S T ⟨hT, hS⟩
    obtain ⟨hcard, hfV, hnot⟩ := h𝒮 T S hS
    refine ⟨hcard.trans_eq ?_, (h𝒯 T hT).1, hfV, ?_⟩
    · change 8 * s ^ 2 * p * V(H).ncard / (1 / 2 ^ 8) = _
      ring
    exact not_isJanson_induce_of_cover (X := f' T S) hV hH hs₁ hp₀ hpq hqa ha hR hR₀ hη₀ hη
      (hCprob T hT) hfV hnot

/-! ### The proof of Theorem 4.1 -/

/-- `c² Λ_{c p}(ν) ≤ Λ_p(ν)` for `c ≥ 1`, since only sets of size at least two contribute. -/
lemma sq_mul_lambda_mul_le {K : Hypergraph α} (hV : V(K).Finite) (hp : 0 < p) {c : ℝ}
    (hc : 1 ≤ c) (ν : Set α → ℝ) : c ^ 2 * K.lambda (c * p) ν ≤ K.lambda p ν := by
  have hS : {L | L ⊆ V(K) ∧ 2 ≤ L.ncard}.Finite := hV.finite_subsets.subset fun _ h ↦ h.1
  rw [lambda, lambda, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, mul_sum]
  apply sum_le_sum
  intro L hL
  have hpn := pow_pos hp L.ncard
  have hcn : c ^ 2 ≤ c ^ L.ncard := pow_le_pow_right₀ hc (hS.mem_toFinset.1 hL).2
  rw [mul_pow, mul_div_assoc', div_le_div_iff₀ (mul_pos (by positivity) hpn) hpn]
  nlinarith [sq_nonneg (K.weightedDegree ν L), mul_nonneg (sq_nonneg (K.weightedDegree ν L)) hpn.le]

/-- `c ^ s Λ_p(ν) ≤ Λ_{p / c}(ν)` for `0 < c ≤ 1` on an `s`-uniform hypergraph, since only sets of
size at most `s` have positive degree. -/
lemma pow_mul_lambda_le_lambda_div {K : Hypergraph α} (hV : V(K).Finite) (hK : K.IsUniform s)
    (hp : 0 < p) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) (ν : Set α → ℝ) :
    c ^ s * K.lambda p ν ≤ K.lambda (p / c) ν := by
  have hS : {L | L ⊆ V(K) ∧ 2 ≤ L.ncard}.Finite := hV.finite_subsets.subset fun _ h ↦ h.1
  rw [lambda, lambda, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, mul_sum]
  apply sum_le_sum
  intro L _
  by_cases hd : K.weightedDegree ν L = 0
  · simp [hd]
  obtain ⟨e, he, hLe⟩ : ∃ e ∈ E(K), L ⊆ e := by
    by_contra h
    push Not at h
    exact hd (finsum_mem_eq_zero_of_forall_eq_zero fun e he ↦ absurd he.2 (h e he.1))
  have hcs : c ^ s ≤ c ^ L.ncard := pow_le_pow_of_le_one hc₀.le hc₁
    (hK e he ▸ Set.ncard_le_ncard hLe (hV.subset he.subset_vertexSet))
  rw [div_pow, div_div_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg (K.weightedDegree ν L))]

/-- If `K` is not `(c p, c² R)`-Janson for some `c ≥ 1`, then it is not `(p, R)`-Janson. -/
lemma not_isJanson_of_not_isJanson_mul {K : Hypergraph α} (hV : V(K).Finite) (hp : 0 < p)
    (hR : 0 < R) {c : ℝ} (hc : 1 ≤ c) (h : ¬ K.IsJanson (c * p) (c ^ 2 * R)) :
    ¬ K.IsJanson p R := by
  rw [not_isJanson_iff (by positivity)] at h
  rw [not_isJanson_iff hR]
  intro ν hν
  refine (h ν hν).trans ?_
  nlinarith [sq_mul_lambda_mul_le hV hp hc ν]

open scoped Classical in
/-- At most `(1 + x) ^ |U| / x ^ m` subsets of `U` have at most `m` elements, for `0 < x ≤ 1`. -/
lemma ncard_setOf_subset_le {U : Set α} (hU : U.Finite) {x m : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    ({S | S ⊆ U ∧ (S.ncard : ℝ) ≤ m}.ncard : ℝ) ≤ (1 + x) ^ U.ncard / x ^ m := by
  have hA : {S | S ⊆ U ∧ (S.ncard : ℝ) ≤ m} =
      ↑(hU.finite_subsets.toFinset.filter fun S ↦ (S.ncard : ℝ) ≤ m) := by
    ext S
    simp
  have hxm := Real.rpow_pos_of_pos hx₀ m
  rw [hA, Set.ncard_coe_finset, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  calc ∑ S ∈ hU.finite_subsets.toFinset with (S.ncard : ℝ) ≤ m, (1 : ℝ)
      ≤ ∑ S ∈ hU.finite_subsets.toFinset with (S.ncard : ℝ) ≤ m, x ^ S.ncard / x ^ m := by
        apply sum_le_sum
        intro S hS
        rw [one_le_div hxm, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hx₀ hx₁ (mem_filter.1 hS).2
    _ ≤ ∑ S ∈ hU.finite_subsets.toFinset with S ⊆ U, x ^ S.ncard / x ^ m := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro S hS
        exact mem_filter.2 ⟨(mem_filter.1 hS).1,
          hU.finite_subsets.mem_toFinset.1 (mem_filter.1 hS).1⟩
    _ = (1 + x) ^ U.ncard / x ^ m := by rw [← sum_div, sum_pow_ncard_subset hU subset_rfl]

/-- `(1 + 4 q) ^ n ≤ 8 ^ (4 q n)`, since `1 + 4 q ≤ exp (4 q)` and `e < 8`. -/
lemma one_add_four_mul_pow_le {q : ℝ} (hq₀ : 0 < q) (n : ℕ) :
    (1 + 4 * q) ^ n ≤ (8 : ℝ) ^ (4 * q * n) :=
  calc (1 + 4 * q) ^ n ≤ Real.exp (4 * q) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * q)]) _
    _ = Real.exp 1 ^ (4 * q * n) := by
        rw [← Real.exp_nat_mul, Real.exp_one_rpow]
        ring_nf
    _ ≤ 8 ^ (4 * q * n) :=
        Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) (by positivity)

/-- At most `(2 / q) ^ (4 q n)` subsets of a set of `n` elements have at most `4 q n` elements,
for `0 < q ≤ 1 / 16`. -/
lemma ncard_setOf_subset_le_rpow {U : Set α} (hU : U.Finite) {q : ℝ} (hq₀ : 0 < q)
    (hq : q ≤ 1 / 16) :
    ({S | S ⊆ U ∧ (S.ncard : ℝ) ≤ 4 * q * U.ncard}.ncard : ℝ) ≤
      (2 / q) ^ (4 * q * U.ncard) := by
  refine (ncard_setOf_subset_le hU (x := 4 * q) (by positivity) (by linarith)).trans ?_
  calc (1 + 4 * q) ^ U.ncard / (4 * q) ^ (4 * q * U.ncard)
      ≤ 8 ^ (4 * q * U.ncard) / (4 * q) ^ (4 * q * U.ncard) :=
        div_le_div_of_nonneg_right (one_add_four_mul_pow_le hq₀ _) (by positivity)
    _ = (2 / q) ^ (4 * q * U.ncard) := by
        rw [← Real.div_rpow (by norm_num) (by positivity)]
        congr 1
        field_simp
        ring

/-- **The container count of Theorem 4.1.** The image of a family of pairs of subsets of `U`,
each with at most `4 q |U|` elements, has at most `(2 / q) ^ (8 q |U|)` elements. -/
lemma ncard_image_le_rpow {β : Type*} {U : Set α} (hU : U.Finite) {q : ℝ} (hq₀ : 0 < q)
    (hq : q ≤ 1 / 16) {𝒵 : Set (Set α × Set α)}
    (h𝒵 : 𝒵 ⊆ {S | S ⊆ U ∧ (S.ncard : ℝ) ≤ 4 * q * U.ncard} ×ˢ
      {S | S ⊆ U ∧ (S.ncard : ℝ) ≤ 4 * q * U.ncard})
    (f : Set α × Set α → β) : ((f '' 𝒵).ncard : ℝ) ≤ (2 / q) ^ (8 * q * U.ncard) := by
  set A := {S : Set α | S ⊆ U ∧ (S.ncard : ℝ) ≤ 4 * q * U.ncard}
  have hA : A.Finite := hU.finite_subsets.subset fun _ h ↦ h.1
  have hAc := ncard_setOf_subset_le_rpow hU hq₀ hq
  calc ((f '' 𝒵).ncard : ℝ) ≤ A.ncard * A.ncard := by
        exact_mod_cast ((Set.ncard_image_le ((hA.prod hA).subset h𝒵)).trans
          (Set.ncard_le_ncard h𝒵 (hA.prod hA))).trans_eq Set.ncard_prod
    _ ≤ (2 / q) ^ (4 * q * U.ncard) * (2 / q) ^ (4 * q * U.ncard) :=
        mul_le_mul hAc hAc (Nat.cast_nonneg _) (by positivity)
    _ = (2 / q) ^ (8 * q * U.ncard) := by
        rw [← Real.rpow_add (by positivity)]
        ring_nf

/-- The factor `η = 2 ^ (-2s - 2) (t / 64) ^ (2 - s) q ^ s` of Theorem 4.1. -/
noncomputable def containerFactor (s : ℕ) (t q : ℝ) : ℝ :=
  (t / 64) ^ 2 * q ^ s / (2 ^ (2 * s + 2) * (t / 64) ^ s)

/-- `η = (1 - 1/2) ^ (2s) / 4 · γ² · (q / γ) ^ s` with `γ = t / 64`: the rescaling of the proof of
Theorem 4.1. -/
lemma containerFactor_eq (ht : 0 < t) :
    containerFactor s t q = (1 - 1 / 2) ^ (2 * s) / 4 * (t / 64) ^ 2 * (q / (t / 64)) ^ s := by
  have hγ₀ : t / 64 ≠ 0 := by positivity
  have h : (1 - 1 / 2 : ℝ) ^ (2 * s) / 4 = 1 / 2 ^ (2 * s + 2) := by
    rw [sub_half, one_div_pow, pow_add]
    ring
  rw [h, div_pow, containerFactor]
  field_simp
  rw [← mul_pow]
  congr 1
  field_simp

/-- `γ p (2¹⁰ s²) ≤ q` for `γ = t / 64` and `p ≤ q / (16 t s²)`. -/
lemma div_sixtyFour_mul_mul_le (ht : 0 < t) (hp : p ≤ q / (16 * t * s ^ 2)) (hs : 1 ≤ s) :
    t / 64 * p * (1024 * s ^ 2) ≤ q := by
  have hs₂ : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
  calc t / 64 * p * (1024 * s ^ 2) ≤ t / 64 * (q / (16 * t * s ^ 2)) * (1024 * s ^ 2) := by
        gcongr
    _ = q := by field_simp; ring

open scoped Classical in
/-- A set `L` such that `H[L]` is not `(p, η R)`-Janson, where `η = containerFactor s t q`, is
independent in the hypergraph `H.jansonSets (γ p / q) (2⁻²ˢ⁻² γ² R)` of the rescaled Theorem 4.4,
where `γ = t / 64`. -/
lemma isIndep_jansonSets_of_not_isJanson (hV : V(H).Finite) (hH : H.IsUniform s) (ht : 64 ≤ t)
    (hq₀ : 0 < q) (hqt : q ≤ t / 64) (hp₀ : 0 < p) (hR₀ : 0 < R) {L : Set α}
    (hLV : L ⊆ V(H)) (hL : ¬ (H.induce L).IsJanson p (containerFactor s t q * R)) :
    (H.jansonSets (t / 64 * p / q) ((1 - 1 / 2) ^ (2 * s) / 4 * ((t / 64) ^ 2 * R))).IsIndep L := by
  have ht₀ : 0 < t := by linarith
  refine ⟨hLV, ?_⟩
  intro e he heL
  refine (he.2.mono (H := H.induce L) heL fun e' he' ↦ ⟨he'.1, he'.2.trans heL⟩).elim
    (fun h ↦ (lt_irrefl 0 (lt_of_lt_of_le (by positivity) h)).elim) ?_
  rintro ⟨ν, hν, hlt⟩
  have h₁ := (not_isJanson_iff (by unfold containerFactor; positivity)).1 hL ν hν
  have h₂ := pow_mul_lambda_le_lambda_div (K := H.induce L) (hV.subset hLV)
    (fun e he ↦ hH e he.1) hp₀ (c := q / (t / 64)) (by positivity)
    ((div_le_one (by positivity)).2 hqt) ν
  rw [(by field_simp : p / (q / (t / 64)) = t / 64 * p / q)] at h₂
  rw [containerFactor_eq ht₀] at h₁
  nlinarith [mul_le_mul_of_nonneg_left h₂
    (by positivity : (0 : ℝ) ≤ (1 - 1 / 2) ^ (2 * s) / 4 * (t / 64) ^ 2 * R),
    lambda_nonneg (H := H.induce L) (ν := ν) hp₀]

/-- **Theorem 4.1.** Let `H` be an `s`-uniform hypergraph on `n ≥ s` vertices, and let `t ≥ 64`,
`0 < q ≤ 1 / 16`, `0 < p ≤ q / (16 t s²)` and `R ≥ n p / t`. There is a family `𝒳` of at most
`(2 / q) ^ (8 q n)` sets of vertices such that no `H[X]` with `X ∈ 𝒳` is `(p, R)`-Janson, and every
`L ⊆ V(H)` such that `H[L]` is not `(p, η R)`-Janson lies in some `X ∈ 𝒳`, where
`η = containerFactor s t q`. -/
theorem exists_containers_not_isJanson_of_le (hV : V(H).Finite) (hH : H.IsUniform s)
    (hs : s ≤ V(H).ncard) (ht : 64 ≤ t) (hq₀ : 0 < q) (hq : q ≤ 1 / 16) (hp₀ : 0 < p)
    (hp : p ≤ q / (16 * t * s ^ 2)) (hR : V(H).ncard * p / t ≤ R) :
    ∃ 𝒳 : Set (Set α), 𝒳.ncard ≤ (2 / q) ^ (8 * q * V(H).ncard) ∧
      (∀ X ∈ 𝒳, X ⊆ V(H) ∧ ¬ (H.induce X).IsJanson p R) ∧
      ∀ L ⊆ V(H), ¬ (H.induce L).IsJanson p (containerFactor s t q * R) → ∃ X ∈ 𝒳, L ⊆ X := by
  classical
  have hs₁ := one_le_of_le_div_mul_sq hp₀ hp
  have ht₀ : 0 < t := by linarith
  have hn : (1 : ℝ) ≤ V(H).ncard := by exact_mod_cast hs₁.trans hs
  have hγp := div_sixtyFour_mul_mul_le ht₀ hp hs₁
  have hs₂ : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hs₁)
  have hγpq : t / 64 * p ≤ q := by nlinarith
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨𝒴, g, f, hgf, h𝒴⟩ := exists_containers_fingerprints_not_isJanson hV hH hs
    (p := t / 64 * p) (q := q + t / 64 * p) (a := 1 / 2) (R := (t / 64) ^ 2 * R)
    (η := (1 - 1 / 2) ^ (2 * s) / 4) (by positivity)
    (by rw [le_div_iff₀ (by positivity)]; nlinarith) (by linarith) (by nlinarith) (by norm_num)
    (by rw [show t / 64 * p * V(H).ncard / 2 ^ 6 = (t / 64) ^ 2 * (V(H).ncard * p / t) by
      field_simp; ring]; gcongr) (by positivity) le_rfl
  rw [add_sub_cancel_right] at hgf
  set 𝓘 := {I | (H.jansonSets (t / 64 * p / q)
    ((1 - 1 / 2) ^ (2 * s) / 4 * ((t / 64) ^ 2 * R))).IsIndep I}
  refine ⟨f '' (g '' 𝓘), ?_, ?_, ?_⟩
  · refine ncard_image_le_rpow hV hq₀ hq ?_ f
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨hmem, hsub, -⟩ := hgf I hI
    obtain ⟨hScard, hTcard, -, -⟩ := h𝒴 (g I).1 (g I).2 hmem
    refine ⟨⟨(Set.subset_union_left.trans hsub).trans hI.1, hScard.trans (by nlinarith)⟩,
      ⟨(Set.subset_union_right.trans hsub).trans hI.1, hTcard.trans ?_⟩⟩
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  · rintro _ ⟨_, ⟨I, hI, rfl⟩, rfl⟩
    obtain ⟨-, -, hfV, hnot⟩ := h𝒴 (g I).1 (g I).2 (hgf I hI).1
    exact ⟨hfV, not_isJanson_of_not_isJanson_mul (hV.subset hfV) hp₀ hR₀
      (by rw [le_div_iff₀ (by norm_num)]; linarith) hnot⟩
  · intro L hLV hL
    have hI : L ∈ 𝓘 :=
      isIndep_jansonSets_of_not_isJanson hV hH ht hq₀ (by linarith) hp₀ hR₀ hLV hL
    exact ⟨f (g L), ⟨g L, ⟨L, hI, rfl⟩, rfl⟩, (hgf L hI).2.2⟩

end Hypergraph

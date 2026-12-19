/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.Janson
import InducedRamsey.Containers.Cover
import InducedRamsey.Containers.Hardcover
import InducedRamsey.Containers.Reweight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Containers for the sets that are not Janson

Theorem 4.4 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. The proof combines Theorem 4.2 applied to
`H.jansonSets p R` with Theorem 3.7 applied to the `s`-uniform part of the up-set of each cover. A
measure on a container splits into its part on that up-set, handled by Claim 4.7, and the rest,
handled by Claims 4.8–4.10.

## Main definitions

* `Hypergraph.jansonSets`: the hypergraph on `V(H)` whose edges are the sets `L` such that `H[L]` is
  `(p, R)`-Janson.

## Main statements

* `Hypergraph.exists_containers_fingerprints_not_isJanson`: Theorem 4.4, containers for the
  independent sets of `H.jansonSets p R`, none of which induces a Janson hypergraph.
-/

public section

open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {s : ℕ} {p q a R η : ℝ}

/-- The hypergraph on `V(H)` whose edges are the sets `L ⊆ V(H)` such that `H[L]` is
`(p, R)`-Janson. -/
@[expose] def jansonSets (H : Hypergraph α) (p R : ℝ) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := {L | L ⊆ V(H) ∧ (H.induce L).IsJanson p R}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro L ⟨hL, -⟩
    exact hL

/-- The `s`-uniform part `⟨C⟩_{= s}` of the up-set of `C` inside `U`. -/
private def upsetUniform (C : Hypergraph α) (U : Set α) (s : ℕ) : Hypergraph α where
  vertexSet := U
  edgeSet := {e | e ⊆ U ∧ e.ncard = s ∧ ∃ c ∈ E(C), c ⊆ e}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨he, -⟩
    exact he

private lemma isUniform_upsetUniform {C : Hypergraph α} {U : Set α} :
    (C.upsetUniform U s).IsUniform s := by
  rintro e ⟨-, he, -⟩
  exact he

/-- A set of vertices independent in `C` is independent in `⟨C⟩_{= s}`. -/
private lemma IsIndep.upsetUniform {C : Hypergraph α} {I U : Set α} (hI : C.IsIndep I)
    (hIU : I ⊆ U) : (C.upsetUniform U s).IsIndep I := by
  refine ⟨hIU, ?_⟩
  rintro e ⟨-, -, c, hc, hce⟩ hsub
  exact hI.not_subset hc (hce.trans hsub)

/-- The mass of a hypergraph splits into the mass of the edges in `F` and of the other edges. -/
private lemma mass_eq_mass_restrict_add {K : Hypergraph α} (hV : V(K).Finite) (F : Set (Set α))
    (ν : Set α → ℝ) : K.mass ν = (K.restrict F).mass ν + (K.restrict Fᶜ).mass ν :=
  (finsum_mem_inter_add_sdiff F (finite_edgeSet hV)).symm

/-- **Claim 4.7.** If the part of `ν` on the edges of `C'` carries at least half of the mass of
`ν`, where `C'[X]` is not `(p, 2 ^ (-8) * p * X.ncard)`-Janson and `R ≥ p * V(H).ncard / 2 ^ 6`,
then `e(ν) ^ 2 ≤ R * Λ_p(ν)` on `H[X]`. -/
private lemma sq_mass_le_of_mass_le_two_mul (hV : V(H).Finite) (hp₀ : 0 < p)
    (hR : p * V(H).ncard / 2 ^ 6 ≤ R) {C' : Hypergraph α} {X : Set α} (hXV : X ⊆ V(H))
    (hne : X.Nonempty) (hX : ¬ (C'.induce X).IsJanson p (1 / 2 ^ 8 * p * X.ncard))
    {ν : Set α → ℝ} (hν : 0 ≤ ν)
    (hmass : (H.induce X).mass ν ≤ 2 * ((H.induce X).restrict E(C')).mass ν) :
    (H.induce X).mass ν ^ 2 ≤ R * (H.induce X).lambda p ν := by
  have hXn := (Set.ncard_pos (hV.subset hXV)).2 hne
  have hn : X.ncard ≤ V(H).ncard := Set.ncard_le_ncard hXV hV
  have h : ¬ ((H.induce X).restrict E(C')).IsJanson p (1 / 2 ^ 8 * p * X.ncard) := by
    contrapose hX
    refine hX.mono subset_rfl ?_
    rintro e ⟨⟨-, heX⟩, heC⟩
    exact ⟨heC, heX⟩
  have h := (not_isJanson_iff (by positivity)).1 h ν hν
  have hΛ := lambda_nonneg (H := H.induce X) (ν := ν) hp₀
  have := mass_nonneg (H := H.induce X) hν
  grw [hmass, mul_pow, h, lambda_le_lambda_of_edgeSet_subset (H := H.induce X)
    (H' := (H.induce X).restrict E(C')) (hV.subset hXV) hp₀ hν subset_rfl Set.inter_subset_left,
    ← hR, hn]
  exact le_of_eq (by ring)

/-- **Claims 4.8–4.10 applied.** If the part of `ν` off the edges of `⟨C⟩_{= s}` carries at least
half of the mass of `ν`, where every set outside the cover `C` has large conditional probability,
then `e(ν) ^ 2 ≤ R * Λ_p(ν)` on `H[X]`. -/
private lemma sq_mass_le_of_mass_le_two_mul_compl (hV : V(H).Finite) (hH : H.IsUniform s)
    (hs : 1 ≤ s) (hp₀ : 0 < p) (hpq : p < q) (hqa : q ≤ a) (ha : a < 1) (hR₀ : 0 < R) (hη₀ : 0 < η)
    (hη : η ≤ (1 - a) ^ (2 * s) / 4) {T : Set α} {C : Hypergraph α}
    (hC : ∀ L ⊆ V(H), L.Nonempty → L ∉ E(C) →
      ((1 - a) * q) ^ L.ncard * ((H.jansonSets (p / (q - p)) (η * R)).weakLink T).indepProb q ∅ <
        ((H.jansonSets (p / (q - p)) (η * R)).weakLink T).indepProb q L)
    {X : Set α} (hXV : X ⊆ V(H)) {ν : Set α → ℝ} (hν : 0 ≤ ν)
    (hmass : (H.induce X).mass ν ≤
      2 * ((H.induce X).restrict E(upsetUniform C V(H) s)ᶜ).mass ν) :
    (H.induce X).mass ν ^ 2 ≤ R * (H.induce X).lambda p ν := by
  have h : ((H.induce X).restrict E(upsetUniform C V(H) s)ᶜ).mass ν ^ 2 ≤
      η * R / (1 - a) ^ (2 * s) *
        ((H.induce X).restrict E(upsetUniform C V(H) s)ᶜ).lambda p ν := by
    refine sq_mass_le_of_indepProb (𝒥 := (H.jansonSets (p / (q - p)) (η * R)).weakLink T) hV hH hXV
      (Set.inter_subset_left.trans (Set.sep_subset _ _)) rfl hp₀ hpq hqa ha (mul_pos hη₀ hR₀) ?_
      hν ?_
    · intro I hI hJ
      exact hI.of_weakLink.not_subset ⟨hI.subset_vertexSet, hJ⟩ subset_rfl
    · rintro e ⟨⟨he, heX⟩, heC⟩
      have hes := hH e he
      rw [← hes]
      refine hC e (heX.trans hXV) (Set.nonempty_of_ncard_ne_zero (by grind)) ?_
      intro h
      exact heC ⟨heX.trans hXV, hes, e, h, subset_rfl⟩
  have hηR : η * R / (1 - a) ^ (2 * s) ≤ R / 4 := by
    rw [div_le_iff₀ (pow_pos (by linarith) _)]
    nlinarith
  have hΛ := lambda_nonneg (H := H.induce X) (ν := ν) hp₀
  have hΛ' := lambda_nonneg (H := (H.induce X).restrict E(upsetUniform C V(H) s)ᶜ) (ν := ν) hp₀
  have := mass_nonneg (H := H.induce X) hν
  grw [hmass, mul_pow, h, hηR, lambda_le_lambda_of_edgeSet_subset (H := H.induce X)
    (H' := (H.induce X).restrict E(upsetUniform C V(H) s)ᶜ) (hV.subset hXV) hp₀ hν subset_rfl
    Set.inter_subset_left]
  exact le_of_eq (by ring)

/-- The hypergraph `H[∅]` has mass zero when every edge of `H` is nonempty. -/
private lemma mass_induce_empty (hH : ∀ e ∈ E(H), e.Nonempty) (ν : Set α → ℝ) :
    (H.induce ∅).mass ν = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero ?_
  rintro e ⟨he, he₀⟩
  exact absurd (Set.subset_empty_iff.1 he₀) (hH e he).ne_empty

/-- **The containers of Theorem 4.4 are not Janson.** Let `C` be the cover given by Theorem 4.2
for the fingerprint `T` of the hypergraph `J = H.jansonSets (p / (q - p)) (η * R)`, and let `X` be a
container of Theorem 3.7 for `⟨C⟩_{= s}`, so that `⟨C⟩_{= s}[X]` is not
`(p, 2 ^ (-8) * p * X.ncard)`-Janson when `X` is nonempty. Then `H[X]` is not `(p, R)`-Janson. -/
private lemma not_isJanson_induce_of_cover (hV : V(H).Finite) (hH : H.IsUniform s) (hs : 1 ≤ s)
    (hp₀ : 0 < p) (hpq : p < q) (hqa : q ≤ a) (ha : a < 1)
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
  · have hne (e : Set α) (he : e ∈ E(H)) : e.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by grind [hH e he])
    simpa [mass_induce_empty hne] using mul_nonneg hR₀.le (lambda_nonneg hp₀)
  have hsplit := mass_eq_mass_restrict_add (K := H.induce X) (hV.subset hXV)
    E(upsetUniform C V(H) s) ν
  rcases le_or_gt ((H.induce X).mass ν)
    (2 * ((H.induce X).restrict E(upsetUniform C V(H) s)).mass ν) with hA | hB
  · exact sq_mass_le_of_mass_le_two_mul hV hp₀ hR hXV hne (hX hne) hν hA
  · exact sq_mass_le_of_mass_le_two_mul_compl hV hH hs hp₀ hpq hqa ha hR₀ hη₀ hη hC hXV hν
      (by linarith)

/-- The uniformity is positive when `0 < p ≤ x / (y * s ^ 2)`, since the right-hand side vanishes
for `s = 0`. -/
lemma one_le_of_le_div_mul_sq {x y : ℝ} (hp₀ : 0 < p) (hp : p ≤ x / (y * s ^ 2)) : 1 ≤ s := by
  by_contra! h
  obtain rfl : s = 0 := by grind
  simp at hp
  linarith

/-- **Theorem 4.4.** Let `H` be an `s`-uniform hypergraph with `n = V(H).ncard` vertices, and let
`0 < p ≤ 1 / (2 ^ 11 * s ^ 2)`, `2 * p ≤ q ≤ a < 1`, `p * n / 2 ^ 6 ≤ R` and
`0 < η ≤ (1 - a) ^ (2 * s) / 4`. For every independent set `I` of
`H.jansonSets (p / (q - p)) (η * R)` there is a pair `(S, T) = g I` with `S ∪ T ⊆ I ⊆ f (S, T)`,
where `S` has at most `2 ^ 11 * p * s ^ 2 * n` elements, `T` has at most `q * n / a` elements and
`H[f (S, T)]` is not `(p, R)`-Janson. -/
lemma exists_containers_fingerprints_not_isJanson (hV : V(H).Finite) (hH : H.IsUniform s)
    (hs : s ≤ V(H).ncard) (hp₀ : 0 < p) (hp : p ≤ 1 / (2 ^ 11 * s ^ 2)) (hpq : 2 * p ≤ q)
    (hqa : q ≤ a) (ha : a < 1) (hR : p * V(H).ncard / 2 ^ 6 ≤ R) (hη₀ : 0 < η)
    (hη : η ≤ (1 - a) ^ (2 * s) / 4) :
    ∃ (𝒴 : Set (Set α × Set α)) (g : Set α → Set α × Set α) (f : Set α × Set α → Set α),
      (∀ I, (H.jansonSets (p / (q - p)) (η * R)).IsIndep I →
        g I ∈ 𝒴 ∧ (g I).1 ∪ (g I).2 ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S T, (S, T) ∈ 𝒴 → S.ncard ≤ 2 ^ 11 * p * s ^ 2 * V(H).ncard ∧
        T.ncard ≤ q * V(H).ncard / a ∧ f (S, T) ⊆ V(H) ∧
        ¬ (H.induce (f (S, T))).IsJanson p R := by
  have hs₁ := one_le_of_le_div_mul_sq hp₀ hp
  have hn : 0 < V(H).ncard := hs₁.trans hs
  have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
  obtain ⟨𝒯, φ, hφ, h𝒯⟩ := exists_fingerprints_covers (H := H.jansonSets (p / (q - p)) (η * R))
    hV (by linarith) hqa ha
  choose! hTcard C hCV hCcov hCprob hCind using h𝒯
  choose 𝒮 g' f' hg' h𝒮 using fun T ↦ exists_containers_not_isJanson
    (H := upsetUniform (C T) V(H) s) (ζ := 1 / 2 ^ 8) hV isUniform_upsetUniform (by norm_num)
    (by norm_num) hp₀ (hp.trans_eq (by ring))
  refine ⟨{(S, T) : Set α × Set α | T ∈ 𝒯 ∧ S ∈ 𝒮 T}, fun I ↦ (g' (φ I) I, φ I),
    fun (S, T) ↦ f' T S, ?_, ?_⟩
  · intro I hI
    obtain ⟨hT, hTI⟩ := hφ I hI
    obtain ⟨hS, hSI, hIf⟩ :=
      hg' (φ I) I ((hCind (φ I) hT I hI rfl).upsetUniform hI.subset_vertexSet)
    exact ⟨⟨hT, hS⟩, Set.union_subset hSI hTI, hIf⟩
  · rintro S T ⟨hT, hS⟩
    obtain ⟨hcard, hfV, hnot⟩ := h𝒮 T S hS
    refine ⟨hcard.trans_eq ?_, hTcard T hT, hfV, not_isJanson_induce_of_cover hV hH hs₁ hp₀
      (by linarith) hqa ha hR hR₀ hη₀ hη (hCprob T hT) hfV hnot⟩
    change 8 * s ^ 2 * p * V(H).ncard / (1 / 2 ^ 8) = _
    ring

end Hypergraph

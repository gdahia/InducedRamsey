/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Hypergraph.IndepProb
import HypergraphContainers.Analysis.Convex.SpecificFunctions.Basic

/-!
# Fingerprints with covers of large conditional probability

Theorem 4.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, a modified form of Theorem E of Campos
and Samotij, *Towards an optimal hypergraph container lemma*, proved in Appendix A of the paper.

For every independent set `I` of `H` there is a fingerprint `T ⊆ I` with `#T ≤ q * #V(H) / a` and a
cover `C` of `H` such that `I` is independent in `C` and every nonempty set `L ⊆ V(H)` that is not
an edge of `C` satisfies `ℙ(L ⊆ V_q | V_q ∈ ℐ(∂_T H)) > ((1 - a) * q) ^ #L`. The cover depends on
`I` only through `T`.

The fingerprint of `I` is a largest `T ⊆ I` with `ℙ(T ⊆ V_q | V_q ∈ ℐ(H)) ≤ ((1 - a) * q) ^ #T`.

## Main statements

* `Hypergraph.exists_fingerprints_covers`: Theorem 4.2.
-/

public section

open scoped Hypergraph

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {q a : ℝ} {I L T : Set α}

/-! ### Fingerprints -/

/-- The set `T` is a largest subset of `I` with `ℙ(T ⊆ V_q | V_q ∈ ℐ(H)) ≤ ((1 - a) * q) ^ #T`. -/
private def IsFingerprint (H : Hypergraph α) (q a : ℝ) (I T : Set α) : Prop :=
  MaximalFor
    (· ∈ {T | T ⊆ I ∧ H.indepProb q T ≤ ((1 - a) * q) ^ T.ncard * H.indepProb q ∅}) Set.ncard T

private lemma exists_isFingerprint (hV : V(H).Finite) (hI : H.IsIndep I) :
    ∃ T, H.IsFingerprint q a I T :=
  Set.Finite.exists_maximalFor _ _ ((hV.subset hI.subset_vertexSet).finite_subsets.subset
    fun _ ⟨hTI, _⟩ ↦ hTI) ⟨∅, Set.empty_subset _, by simp⟩

/-- If `ℙ(T ⊆ V_q | V_q ∈ ℐ(H)) ≤ ((1 - a) * q) ^ #T`, then
`ℙ(V_q ∈ ℐ(∂_T H)) ≤ (1 - a) ^ #T * ℙ(V_q ∈ ℐ(H))`. -/
private lemma indepProb_weakLink_empty_le (hV : V(H).Finite) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hT : T ⊆ V(H)) (h : H.indepProb q T ≤ ((1 - a) * q) ^ T.ncard * H.indepProb q ∅) :
    (H.weakLink T).indepProb q ∅ ≤ (1 - a) ^ T.ncard * H.indepProb q ∅ := by
  rw [indepProb_eq_pow_mul hV hT hq₀.le hq₁, mul_pow] at h
  exact le_of_mul_le_mul_left (by linarith) (pow_pos hq₀ T.ncard)

/-- A set `T` with `ℙ(T ⊆ V_q | V_q ∈ ℐ(H)) ≤ ((1 - a) * q) ^ #T` has at most `q * #V(H) / a`
elements. -/
private lemma ncard_le_of_indepProb_le (hV : V(H).Finite) (hq : 0 < q) (hqa : q ≤ a) (ha : a < 1)
    (hT : H.IsIndep T) (h : H.indepProb q T ≤ ((1 - a) * q) ^ T.ncard * H.indepProb q ∅) :
    T.ncard ≤ q * V(H).ncard / a := by
  have hq₁ : q < 1 := hqa.trans_lt ha
  have hpow : (1 - q) ^ V(H).ncard ≤ (1 - a) ^ T.ncard := by
    have hlow := pow_mul_pow_le_indepProb (H := H.weakLink T) (L := ∅) hV hq.le hq₁.le
      ((isIndep_weakLink_iff hT.subset_vertexSet).2 (by simpa)) subset_rfl
    grw [indepProb_weakLink_empty_le hV hq hq₁.le hT.subset_vertexSet h,
      indepProb_empty_le_one hV hq.le hq₁.le] at hlow
    simpa using hlow
  have hlog := Real.log_le_log (pow_pos (by linarith) _) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [le_div_iff₀ (hq.trans_le hqa), mul_comm]
  exact mul_le_mul_of_mul_log_one_sub_le_mul_log_one_sub hq hqa ha (Nat.cast_nonneg _) hlog

/-! ### Covers -/

/-- The hypergraph `C_T` on `V(H)` of the nonempty sets `L` with
`ℙ(L ⊆ V_q | V_q ∈ ℐ(∂_T H)) ≤ ((1 - a) * q) ^ #L`. -/
private def linkCover (H : Hypergraph α) (q a : ℝ) (T : Set α) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := {L | L ⊆ V(H) ∧ L.Nonempty ∧
    (H.weakLink T).indepProb q L ≤ ((1 - a) * q) ^ L.ncard * (H.weakLink T).indepProb q ∅}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro L ⟨hL, -⟩
    exact hL

private lemma covers_linkCover (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (ha : a ≤ 1) (hT : H.IsIndep T) :
    (H.linkCover q a T).Covers H := by
  intro e he
  refine ⟨e, ⟨he.subset_vertexSet, Set.ne_empty_iff_nonempty.1 ?_, ?_⟩, subset_rfl⟩
  · rintro rfl
    exact hT.not_subset he (Set.empty_subset _)
  · rw [indepProb_eq_zero (⟨e, he, rfl⟩ : e \ T ∈ E(H.weakLink T)) Set.sdiff_subset]
    exact mul_nonneg (pow_nonneg (mul_nonneg (by linarith) hq₀) _) (indepProb_nonneg hq₀ hq₁ _ _)

/-- No edge of `C_T` is a subset of `T`. -/
private lemma not_subset_of_mem_edgeSet_linkCover (hV : V(H).Finite) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hT : H.IsIndep T) (hL : L ∈ E(H.linkCover q a T)) : ¬ L ⊆ T := by
  intro hLT
  obtain ⟨hLV, hne, h⟩ := hL
  rw [indepProb_weakLink_of_subset hV hLT hT.subset_vertexSet hq₀.le hq₁.le, mul_pow,
    mul_assoc] at h
  have hlt : (1 - a) ^ L.ncard < 1 := pow_lt_one₀ (by linarith) (by linarith)
    ((Set.ncard_pos (hV.subset hLV)).2 hne).ne'
  linarith [mul_lt_of_lt_one_left
    (mul_pos (pow_pos hq₀ L.ncard) (indepProb_weakLink_empty_pos hV hq₀.le hq₁ hT)) hlt]

/-- If `ℙ(T ⊆ V_q | V_q ∈ ℐ(H)) ≤ ((1 - a) * q) ^ #T` and `L` is an edge of `C_T`, then
`ℙ(T ∪ L ⊆ V_q | V_q ∈ ℐ(H)) ≤ ((1 - a) * q) ^ #(T ∪ L)`. -/
private lemma indepProb_union_le (hV : V(H).Finite) (hq₀ : 0 < q) (hq₁ : q ≤ 1) (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (hT : T ⊆ V(H))
    (h : H.indepProb q T ≤ ((1 - a) * q) ^ T.ncard * H.indepProb q ∅)
    (hL : L ∈ E(H.linkCover q a T)) :
    H.indepProb q (T ∪ L) ≤ ((1 - a) * q) ^ (T ∪ L).ncard * H.indepProb q ∅ := by
  obtain ⟨hLV, -, hLC⟩ := hL
  have ha : 0 ≤ 1 - a := by linarith
  have hZ := indepProb_nonneg hq₀.le hq₁ H ∅
  rw [indepProb_weakLink_eq_pow_mul hV hLV T hq₀.le hq₁, mul_pow, mul_comm ((1 - a) ^ _),
    mul_assoc] at hLC
  rw [indepProb_eq_pow_mul hV (Set.union_subset hT hLV) hq₀.le hq₁, mul_pow,
    mul_comm ((1 - a) ^ _), mul_assoc]
  grw [le_of_mul_le_mul_left hLC (pow_pos hq₀ _), indepProb_weakLink_empty_le hV hq₀ hq₁ hT h,
    ← pow_le_pow_of_le_one ha (by linarith) (Set.ncard_union_le T L)]
  exact le_of_eq (by ring)

/-- If `T` is the fingerprint of `I`, then `I` is independent in `C_T`. -/
private lemma IsFingerprint.isIndep_linkCover (hT : H.IsFingerprint q a I T) (hV : V(H).Finite)
    (hq₀ : 0 < q) (hq₁ : q < 1) (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hI : H.IsIndep I) :
    (H.linkCover q a T).IsIndep I := by
  refine ⟨hI.subset_vertexSet, ?_⟩
  intro L hL hLI
  obtain ⟨⟨hTI, h⟩, hmax⟩ := hT
  have hLT := not_subset_of_mem_edgeSet_linkCover hV hq₀ hq₁ ha₀ ha₁ (hI.mono hTI) hL
  have hlt : T.ncard < (T ∪ L).ncard := Set.ncard_lt_ncard (Set.subset_union_left.ssubset_of_ne
    fun h ↦ hLT (Set.union_eq_left.1 h.symm))
    (hV.subset (Set.union_subset hTI hLI |>.trans hI.subset_vertexSet))
  exact hlt.not_ge (hmax ⟨Set.union_subset hTI hLI, indepProb_union_le hV hq₀ hq₁.le ha₀.le ha₁
    (hTI.trans hI.subset_vertexSet) h hL⟩ hlt.le)

/-! ### Theorem 4.2 -/

/-- **Theorem 4.2.** Let `H` be a hypergraph on a finite vertex set and `0 < q ≤ a < 1`. There are
fingerprints `𝒯` and a map `φ` with `φ I ∈ 𝒯` and `φ I ⊆ I` for every independent set `I`, such
that every `T ∈ 𝒯` satisfies `#T ≤ q * #V(H) / a` and there is a cover `C` of `H` on `V(H)`
in which every `I` with `φ I = T` is independent and every nonempty `L ⊆ V(H)` that is not an edge
of `C` satisfies `ℙ(L ⊆ V_q | V_q ∈ ℐ(∂_T H)) > ((1 - a) * q) ^ #L`. -/
lemma exists_fingerprints_covers (hV : V(H).Finite) (hq : 0 < q) (hqa : q ≤ a) (ha : a < 1) :
    ∃ (𝒯 : Set (Set α)) (φ : Set α → Set α), (∀ I, H.IsIndep I → φ I ∈ 𝒯 ∧ φ I ⊆ I) ∧
      ∀ T ∈ 𝒯, T.ncard ≤ q * V(H).ncard / a ∧
        ∃ C : Hypergraph α, V(C) = V(H) ∧ C.Covers H ∧
          (∀ L ⊆ V(H), L.Nonempty → L ∉ E(C) →
            ((1 - a) * q) ^ L.ncard * (H.weakLink T).indepProb q ∅ < (H.weakLink T).indepProb q L) ∧
          ∀ I, H.IsIndep I → φ I = T → C.IsIndep I := by
  have hq₁ : q < 1 := hqa.trans_lt ha
  choose! φ hφ using fun I (hI : H.IsIndep I) ↦ exists_isFingerprint (q := q) (a := a) hV hI
  refine ⟨φ '' {I | H.IsIndep I}, φ, ?_, ?_⟩
  · intro I hI
    obtain ⟨⟨hφI, -⟩, -⟩ := hφ I hI
    exact ⟨⟨I, hI, rfl⟩, hφI⟩
  rintro _ ⟨I, hI, rfl⟩
  obtain ⟨⟨hφI, hprob⟩, -⟩ := hφ I hI
  have hT : H.IsIndep (φ I) := hI.mono hφI
  refine ⟨ncard_le_of_indepProb_le hV hq hqa ha hT hprob, H.linkCover q a (φ I), rfl,
    covers_linkCover hq.le hq₁.le ha.le hT, ?_, ?_⟩
  · intro L hL hne hLC
    by_contra h
    exact hLC ⟨hL, hne, not_lt.1 h⟩
  · intro J hJ hJI
    exact (hJI ▸ hφ J hJ).isIndep_linkCover hV hq hq₁ (hq.trans_le hqa) ha.le hJ

end Hypergraph

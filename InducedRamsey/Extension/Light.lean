/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.Load
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Light edges are Janson

Claim 5.4 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*, which the paper states for the hypergraph
`H` of the copies of `F⁻`. If `Λ_P(μ) ≤ R / 64` and the edges of `H` in `W` form a `(P, R)`-Janson
hypergraph, then the edges in `W` of load at most `1 / 4` form a `(P, R / 4)`-Janson hypergraph. By
the Cauchy–Schwarz inequality, a witness `ν` of mass `R` has average load at most `R / 8`, so the
other edges carry at most half of its mass.

## Main definitions

* `InducedRamsey.light`: the edges of a hypergraph inside `U` of load at most `1 / 4`.

## Main statements

* `InducedRamsey.isJanson_light_induce`: Claim 5.4.
-/

public section

open Finset
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V} {U : Finset V} {P R : ℝ}
  {μ ν : Finset V → ℝ}

/-- The hypergraph on `U` of the edges `L ⊆ U` of `H` whose load with respect to `μ` is at most
`1 / 4`. -/
noncomputable def light (H : Hypergraph V) (U : Finset V) (P : ℝ) (μ : Finset V → ℝ) :
    Hypergraph V where
  vertexSet := U
  edgeSet := {L | L ∈ E(H) ∧ L ⊆ U ∧ load P μ (Set.toFinite L).toFinset ≤ 1 / 4}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro L ⟨-, hL, -⟩
    exact hL

lemma vertexSet_light : V(light H U P μ) = U := by
  rfl

lemma coe_mem_edgeSet_light {L : Finset V} :
    (L : Set V) ∈ E(light H U P μ) ↔ (L : Set V) ∈ E(H) ∧ L ⊆ U ∧ load P μ L ≤ 1 / 4 := by
  change _ ∧ _ ∧ _ ↔ _
  simp

lemma isUniform_light {s : ℕ} (hH : H.IsUniform s) : (light H U P μ).IsUniform s := by
  rintro L ⟨hL, -⟩
  exact hH L hL

/-- The part of `ν` on the sets of load at most `1 / 4` with respect to `μ`. -/
private noncomputable def lightPart (P : ℝ) (μ ν : Finset V → ℝ) (L : Finset V) : ℝ :=
  if load P μ L ≤ 1 / 4 then ν L else 0

private lemma lightPart_nonneg (hν : 0 ≤ ν) : 0 ≤ lightPart P μ ν := by
  intro L
  have : 0 ≤ ν L := hν L
  simp only [lightPart, Pi.zero_apply]
  grind

private lemma lightPart_le (hν : 0 ≤ ν) : lightPart P μ ν ≤ ν := by
  intro L
  have : 0 ≤ ν L := hν L
  simp only [lightPart]
  grind

/-- **Cauchy–Schwarz.** If `Λ_P(μ) ≤ R / 64` and `Λ_P(ν) < R`, the average load of `ν` with respect
to `μ` is at most `R / 8`. -/
private lemma sum_mul_load_le (hP : 0 < P) (hμΛ : finLambda P μ ≤ R / 64)
    (hνΛ : finLambda P ν < R) : ∑ L, ν L * load P μ L ≤ R / 8 := by
  have hν := finLambda_nonneg (ν := ν) hP
  have h := sq_sum_finDegree_mul_le (μ := μ) (ν := ν) hP
  rw [sum_mul_load]
  grw [hμΛ] at h
  nlinarith

/-- The sets of load more than `1 / 4` carry at most four times the average load of `ν`. -/
private lemma finMass_sub_finMass_lightPart_le (hP : 0 < P) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    finMass ν - finMass (lightPart P μ ν) ≤ 4 * ∑ L, ν L * load P μ L := by
  rw [finMass, finMass, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro L _
  have := load_nonneg hP hμ L
  have : 0 ≤ ν L := hν L
  unfold lightPart
  split_ifs <;> nlinarith

/-- **Claim 5.4.** If `Λ_P(μ) ≤ R / 64` and `H[W]` is `(P, R)`-Janson for a set `W ⊆ U`, then the
light edges of `H` in `W` form a `(P, R / 4)`-Janson hypergraph. -/
lemma isJanson_light_induce (hP : 0 < P) (hμ : 0 ≤ μ) (hR : 0 < R) (hμΛ : finLambda P μ ≤ R / 64)
    {W : Set V} (hWU : W ⊆ U) (hW : (H.induce W).IsJanson P R) :
    ((light H U P μ).induce W).IsJanson P (R / 4) := by
  obtain ⟨ν, hν, hsupp, hmass, hlt⟩ := hW.exists_fin hR hR
  refine isJanson_of_fin (lightPart_nonneg (P := P) (μ := μ) hν) ?_ ?_
  · intro L hL
    obtain ⟨hload, hνL⟩ : load P μ L ≤ 1 / 4 ∧ ν L ≠ 0 := by simpa [lightPart] using hL
    obtain ⟨hLH, hLW⟩ := hsupp L hνL
    exact ⟨coe_mem_edgeSet_light.2 ⟨hLH, mod_cast hLW.trans hWU, hload⟩, hLW⟩
  · have hΛ : finLambda P ν < R := lt_of_mul_lt_mul_left (by rwa [sq] at hlt) hR.le
    nlinarith [finLambda_mono hP (lightPart_nonneg hν) (lightPart_le (P := P) (μ := μ) hν),
      finMass_sub_finMass_lightPart_le hP hμ hν, sum_mul_load_le hP hμΛ hΛ]

end InducedRamsey

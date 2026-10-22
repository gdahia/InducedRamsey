/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.Extension.Copies

/-!
# Light copies are Janson

Claim 5.4 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*. If `Λ_P(μ) ≤ R / 64` and the copies of
`F⁻` in `W` are `(P, R)`-Janson, then so are the copies of load at most `1 / 4`, with parameter
`R / 4`. By the Cauchy–Schwarz inequality a witness `ν` of mass `R` has average load at most
`R / 8` (`sum_mul_load_le`), so the heavy copies carry at most half of its mass
(`finMass_sub_finMass_lightPart_le`).
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace InducedRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] {μ ν : Finset V → ℝ} {P R : ℝ}

/-- The part of `ν` on the sets of load at most `1 / 4` with respect to `μ`. -/
noncomputable def lightPart (P : ℝ) (μ ν : Finset V → ℝ) (L : Finset V) : ℝ :=
  if load P μ L ≤ 1 / 4 then ν L else 0

lemma lightPart_nonneg (hν : 0 ≤ ν) : 0 ≤ lightPart P μ ν := fun L ↦ by
  unfold lightPart
  split_ifs
  exacts [hν L, le_rfl]

lemma lightPart_le (hν : 0 ≤ ν) : lightPart P μ ν ≤ ν := fun L ↦ by
  unfold lightPart
  split_ifs
  exacts [le_rfl, hν L]

lemma load_le_of_lightPart_ne_zero {L : Finset V} (h : lightPart P μ ν L ≠ 0) :
    load P μ L ≤ 1 / 4 := by
  by_contra hL
  exact h (by rw [lightPart, ite_eq_right hL])

lemma ne_zero_of_lightPart_ne_zero {L : Finset V} (h : lightPart P μ ν L ≠ 0) : ν L ≠ 0 := by
  intro hL
  exact h (by simp [lightPart, hL])

/-- **Cauchy–Schwarz.** If `Λ_P(μ) ≤ R / 64` and `Λ_P(ν) < R`, the average load of `ν` with respect
to `μ` is at most `R / 8`. -/
lemma sum_mul_load_le (hP : 0 < P) (hμΛ : finLambda P μ ≤ R / 64) (hνΛ : finLambda P ν < R) :
    ∑ L, ν L * load P μ L ≤ R / 8 := by
  rw [sum_mul_load]
  have := finLambda_nonneg (ν := ν) hP
  nlinarith [sq_sum_finDegree_mul_le (μ := μ) (ν := ν) hP,
    mul_le_mul_of_nonneg_right hμΛ this]

/-- The sets of load more than `1 / 4` carry at most four times the average load of `ν`. -/
lemma finMass_sub_finMass_lightPart_le (hP : 0 < P) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    finMass ν - finMass (lightPart P μ ν) ≤ 4 * ∑ L, ν L * load P μ L := by
  rw [finMass, finMass, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro L _
  have := load_nonneg hP hμ L
  have : 0 ≤ ν L := hν L
  unfold lightPart
  split_ifs <;> nlinarith

namespace ExtensionSetup

variable {D : ExtensionSetup V}

/-- **Claim 5.4.** If `Λ_P(μ) ≤ R / 64` and `H[W]` is `(P, R)`-Janson for the copies `H` of `F⁻`,
then the light copies in `W` are `(P, R / 4)`-Janson. -/
lemma isJanson_light_induce (hP : 0 < D.P) (hμ : 0 ≤ D.μ) (hR : 0 < R)
    (hμΛ : finLambda D.P D.μ ≤ R / 64) {W : Set V} (hWU : W ⊆ D.U)
    (hA : (D.copies.induce W).IsJanson D.P R) : (D.light.induce W).IsJanson D.P (R / 4) := by
  obtain ⟨ν, hν, hsupp, hmass, hlt⟩ := hA.exists_fin hR hR
  have hΛν : finLambda D.P ν < R := lt_of_mul_lt_mul_left (by rwa [sq] at hlt) hR.le
  refine isJanson_of_fin (lightPart_nonneg (P := D.P) (μ := D.μ) hν) ?_ ?_
  · intro L hL
    obtain ⟨hcop, hLW⟩ := hsupp L (ne_zero_of_lightPart_ne_zero hL)
    exact ⟨⟨hcop, hLW.trans hWU, by
      rw [finite_toSet_toFinset]
      exact load_le_of_lightPart_ne_zero hL⟩, hLW⟩
  · nlinarith [finLambda_mono hP (lightPart_nonneg hν) (lightPart_le (P := D.P) (μ := D.μ) hν),
      finMass_sub_finMass_lightPart_le hP hμ hν, sum_mul_load_le hP hμΛ hΛν]

end ExtensionSetup

end InducedRamsey

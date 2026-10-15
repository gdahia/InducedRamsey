/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import InducedRamsey.InducedArrows
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An exponential upper bound for induced Ramsey numbers

Theorems 1.1 and 1.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*,
[arXiv:2509.22629](https://arxiv.org/abs/2509.22629). There is a constant `C > 0` such that
for every `r ≥ 2` and every graph `H` on `k` vertices some graph on at most `r ^ (C * r * k)`
vertices arrows `H` in induced copies with `r` colours.

The proof of Theorem 1.2 is not formalized yet.
-/

@[expose] public section

namespace SimpleGraph

/-- **Theorem 1.2.** There is a constant `C > 0` such that, for every `r ≥ 2` and every graph
`H` on `k` vertices, some graph on at most `r ^ (C * r * k)` vertices has a monochromatic induced
copy of `H` in every colouring of its edges with `r` colours. -/
theorem exists_inducedArrows_card_le_rpow :
    ∃ C > (0 : ℝ), ∀ {r : ℕ}, 2 ≤ r → ∀ {k : ℕ} (H : SimpleGraph (Fin k)),
      ∃ n : ℕ, n ≤ (r : ℝ) ^ (C * r * k) ∧ ∃ G : SimpleGraph (Fin n), G.InducedArrows H (Fin r) :=
  sorry

/-- **Theorem 1.1.** There is a constant `C > 0` such that, for every graph `H` on `k`
vertices, some graph on at most `2 ^ (C * k)` vertices has a monochromatic induced copy of `H` in
every colouring of its edges with two colours. -/
theorem exists_inducedArrows_two_card_le_rpow :
    ∃ C > (0 : ℝ), ∀ {k : ℕ} (H : SimpleGraph (Fin k)),
      ∃ n : ℕ, n ≤ (2 : ℝ) ^ (C * k) ∧ ∃ G : SimpleGraph (Fin n), G.InducedArrows H (Fin 2) := by
  obtain ⟨C, hC, h⟩ := exists_inducedArrows_card_le_rpow
  refine ⟨2 * C, by positivity, ?_⟩
  intro k H
  obtain ⟨n, hn, hG⟩ := h le_rfl H
  refine ⟨n, ?_, hG⟩
  convert hn using 2
  push_cast
  ring

end SimpleGraph

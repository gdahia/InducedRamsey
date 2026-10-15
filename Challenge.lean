/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# An exponential upper bound for induced Ramsey numbers

Theorems 1.1 and 1.2 of Aragão, Campos, Dahia, Filipe and Marciano,
*An exponential upper bound for induced Ramsey numbers*,
[arXiv:2509.22629](https://arxiv.org/abs/2509.22629). This module imports Mathlib alone and the
proofs are in the companion `Solution` module.

Edge colourings are Mathlib's `SimpleGraph.EdgeLabeling` and induced copies are Mathlib's graph
embeddings `H ↪g G`. The relation `SimpleGraph.InducedArrows` is the one defined in
`InducedRamsey.InducedArrows`, with the same `variable` line.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-- Every colouring of the edges of `G` with colours in `κ` has a monochromatic induced copy
of `H`. -/
def InducedArrows (G : SimpleGraph W) (H : SimpleGraph V) (κ : Type*) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ (f : H ↪g G) (c : κ), ∀ ⦃x y⦄, H.Adj x y →
    (C.labelGraph c).Adj (f x) (f y)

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
      ∃ n : ℕ, n ≤ (2 : ℝ) ^ (C * k) ∧ ∃ G : SimpleGraph (Fin n), G.InducedArrows H (Fin 2) :=
  sorry

end SimpleGraph

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Challenge: Upper Bound `C_18 ≤ 19915751 / 4000000 < 4.979` on Marton's Conjecture (PFR) Constant

Stronger uniform finite-set covering theorem implying the asymptotic upper bound
`C_18 ≤ 19915751 / 4000000 = 4.97893775 < 4.979` for Terence Tao's `optimizationproblems`
constant `18a` (`constants/18a.md`): for every dimension `n`, every nonempty finite subset
`A ⊆ (Fin n → ZMod 2)` (standard nonempty-set convention), and every real doubling parameter
`K : ℝ` with `|A + A| ≤ K * |A|`, there exist an `𝔽₂`-subspace
`H : Submodule (ZMod 2) (Fin n → ZMod 2)` of cardinality at most `|A|` and a finite set of
translates `T : Finset (Fin n → ZMod 2)` covering `A` (`A ⊆ T + H`) with
`|T| ≤ 2 * K ^ C`, where `C = 19915751 / 4000000 = 4.97893775 < 4.979`.
-/

open scoped Pointwise Classical

@[expose] public section

namespace MartonPFR18a

/-- Explicit sub-`4.979` covering theorem for Marton's conjecture (PFR) over `𝔽₂ⁿ`:
`C_18 ≤ 19915751 / 4000000 = 4.97893775`. -/
theorem marton_covering_18a (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (K : ℝ) (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      A ⊆ T + (H : Set (Fin n → ZMod 2)).toFinset ∧
      (T.card : ℝ) ≤ 2 * K ^ ((19915751 : ℝ) / 4000000) := by
  sorry

/-- Clean rounded corollary: `C_18 ≤ 4979 / 1000 = 4.979 < 5`. -/
theorem marton_covering_lt_4979 (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (K : ℝ) (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      A ⊆ T + (H : Set (Fin n → ZMod 2)).toFinset ∧
      (T.card : ℝ) ≤ 2 * K ^ ((4979 : ℝ) / 1000) := by
  sorry

end MartonPFR18a

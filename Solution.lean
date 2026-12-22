/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Portions adapted from MIT-licensed work by Ali Uyar (2026) and Abdul Rahim Iqbal (2026).
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MartonPFR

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
  have hkl : MartonPFR.UniversalKL ((15915751 : ℝ) / 4000000) :=
    MartonPFR.universal_kl_bound
  have h := MartonPFR.covering_subspace_of_universal_kl (by norm_num) hkl n A hA K hK
  convert h using 4
  norm_num

/-- Clean rounded corollary: `C_18 ≤ 4979 / 1000 = 4.979 < 5`. -/
theorem marton_covering_lt_4979 (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (K : ℝ) (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      A ⊆ T + (H : Set (Fin n → ZMod 2)).toFinset ∧
      (T.card : ℝ) ≤ 2 * K ^ ((4979 : ℝ) / 1000) := by
  have hkl : MartonPFR.UniversalKL ((3979 : ℝ) / 1000) :=
    MartonPFR.universal_kl_bound.mono (by norm_num)
  have h := MartonPFR.covering_subspace_of_universal_kl (by norm_num) hkl n A hA K hK
  convert h using 4
  norm_num

end MartonPFR18a

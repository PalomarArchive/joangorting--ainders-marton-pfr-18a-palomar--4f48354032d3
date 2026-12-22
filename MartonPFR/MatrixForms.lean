module

public import MartonPFR.Observations
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic


@[expose] public section

open Convexity
open scoped BigOperators Classical

namespace MartonPFR

noncomputable section

variable {ι κ ρ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ] [Fintype ν]
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

/-- A row of a binary matrix specifies one sum of `G`-valued coordinates. -/
def linearObservation (W : Matrix κ ι (ZMod 2)) (x : ι → G) : κ → G :=
  fun i => ∑ j, W i j • x j

omit [Fintype ρ] in
theorem linearObservation_mul (A : Matrix ρ κ (ZMod 2)) (W : Matrix κ ι (ZMod 2)) :
    linearObservation (G := G) (A * W) = linearObservation A ∘ linearObservation W := by
  funext x i
  simp only [linearObservation, Function.comp_apply, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

omit [Fintype κ] in
theorem linearObservation_add (W Z : Matrix κ ι (ZMod 2)) (x : ι → G) :
    linearObservation (W+Z) x = linearObservation W x + linearObservation Z x := by
  funext i
  simp [linearObservation, add_smul, Finset.sum_add_distrib]

variable [Fintype G]

def formEntropy (P : StdSimplex ℝ (ι → G)) (W : Matrix κ ι (ZMod 2)) : ℝ :=
  entropy (P.map (linearObservation W))

theorem formEntropy_factor (P : StdSimplex ℝ (ι → G)) (W : Matrix κ ι (ZMod 2))
    (A : Matrix ρ κ (ZMod 2)) : formEntropy P (A * W) ≤ formEntropy P W := by
  unfold formEntropy
  rw [linearObservation_mul, StdSimplex.map_comp]
  exact entropy_map_le _ _

theorem formEntropy_basis_change (P : StdSimplex ℝ (ι → G)) {W : Matrix κ ι (ZMod 2)}
    {Z : Matrix ρ ι (ZMod 2)} (A : Matrix ρ κ (ZMod 2)) (B : Matrix κ ρ (ZMod 2))
    (hA : A * W = Z) (hB : B * Z = W) : formEntropy P W = formEntropy P Z := by
  exact le_antisymm (hB ▸ formEntropy_factor P Z B) (hA ▸ formEntropy_factor P W A)

/-- A common set of forms `I` and an upper set `U` specified by matrix witnesses.
This is the Shannon submodularity inequality used for binary row spaces. -/
theorem formEntropy_submodular (P : StdSimplex ℝ (ι → G))
    (W : Matrix κ ι (ZMod 2)) (Z : Matrix ρ ι (ZMod 2))
    (I : Matrix μ ι (ZMod 2)) (U : Matrix ν ι (ZMod 2))
    (A : Matrix μ κ (ZMod 2)) (B : Matrix μ ρ (ZMod 2))
    (C : Matrix ν κ (ZMod 2)) (D : Matrix ν ρ (ZMod 2))
    (hw : A * W = I) (hz : B * Z = I) (hu : C * W + D * Z = U) :
    formEntropy P U + formEntropy P I ≤ formEntropy P W + formEntropy P Z := by
  let pair := fun x : ι → G => (linearObservation W x, linearObservation Z x)
  let combine := fun z : (κ → G) × (ρ → G) => linearObservation C z.1 + linearObservation D z.2
  have hc : combine ∘ pair = linearObservation U := by
    funext x
    rw [← hu, linearObservation_add, linearObservation_mul, linearObservation_mul]
    rfl
  have ha : linearObservation A ∘ linearObservation W = linearObservation (G := G) I := by
    rw [← linearObservation_mul, hw]
  have hb : ∀ x : ι → G, linearObservation A (linearObservation W x) = linearObservation B (linearObservation Z x) := by
    intro x
    change (linearObservation A ∘ linearObservation W) x = (linearObservation B ∘ linearObservation Z) x
    rw [ha, ← linearObservation_mul, hz]
  have S := entropy_common_function P (linearObservation W) (linearObservation Z)
    (linearObservation A) (linearObservation B) hb
  rw [ha] at S
  have hup : formEntropy P U ≤ entropy (P.map pair) := by
    unfold formEntropy
    rw [← hc, StdSimplex.map_comp]
    exact entropy_map_le _ _
  exact (add_le_add hup (le_refl (formEntropy P I))).trans S

/-- Independent finite laws on an arbitrary number of named coordinates. -/
def independentInputs (P : ι → StdSimplex ℝ G) : StdSimplex ℝ (ι → G) :=
  lawOfWeights (fun x => ∏ i, (P i).weights (x i))
    (fun x => Finset.prod_nonneg fun i _ => (P i).weights_nonneg (x i))
    (by rw [← Fintype.prod_sum]; simp)

/-- Subtracting a multiple of the row count preserves submodularity when the ranks balance. -/
theorem centered_submodular {a b c d t : ℝ} {nw nz ni nu : ℕ}
    (h : a + b ≤ c + d) (hr : nu + ni = nw + nz) :
    (a - nu * t) + (b - ni * t) ≤ (c - nw * t) + (d - nz * t) := by
  have hs : ((nu : ℝ) + ni) * t = ((nw : ℝ) + nz) * t := by exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * t) hr
  linarith

end
end MartonPFR

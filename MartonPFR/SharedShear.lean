module

public import MartonPFR.SharedSelection


@[expose] public section

open Convexity
open scoped Classical
set_option maxHeartbeats 600000

namespace MartonPFR.BinaryRows
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
variable {n : Nat} (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c = F c)

def shearRows (n mask : Nat) (a : Array Nat) := a.map (shearMask n mask)

def shearEquiv (n mask : Nat) (a : Array Nat) :
    (Fin a.size → G) ≃ (Fin (shearRows n mask a).size → G) := relabelInputs (finCongr (by simp [shearRows]))

omit [Fintype G] in
theorem shear_obs (mask : Nat) (a : Array Nat) (z : G × (Fin n → G)) :
    shearEquiv (G := G) n mask a (observation a (Fin.cons z.1 (flipCopies (fun i => mask.testBit i) z).2)) =
      observation (shearRows n mask a) (Fin.cons z.1 z.2) := by
  funext j
  have hj : j.val < a.size := by simpa [shearRows] using j.isLt
  change scalar (a[j.val]) _ = scalar ((a.map (shearMask n mask))[j.val]) _
  rw [Array.getElem_map]
  exact scalar_shear mask _ z

include sym in
theorem shared_flag_shear (mask : Nat) (a : Array Nat) (v : Nat) (τ : StdSimplex ℝ G → ℝ) :
    flagCost τ (sharedTuple n w F) a v =
      flagCost τ (sharedTuple n w F) (shearRows n mask a) (shearMask n mask v) := by
  let e := shearEquiv (G := G) n mask a
  let f := fun (z : G × (Fin n → G)) => (e (observation a (Fin.cons z.1 z.2)),scalar v (Fin.cons z.1 z.2))
  have D := sharedCopies_observation_flip w F sym (fun i : Fin n => mask.testBit i) f
  have E : f ∘ flipCopies (fun i : Fin n => mask.testBit i) = fun z =>
      (observation (shearRows n mask a) (Fin.cons z.1 z.2),scalar (shearMask n mask v) (Fin.cons z.1 z.2)) := by
    funext z
    exact Prod.ext (shear_obs mask a z) (scalar_shear mask v z)
  rw [E] at D
  have H := posteriorCost_label_equiv e (flagTable (sharedTuple n w F) a v) τ
  unfold flagTable sharedTuple at H
  simp only [← StdSimplex.map_comp] at H
  unfold flagCost flagTable sharedTuple
  simp only [← StdSimplex.map_comp]
  exact H.symm.trans (congrArg (posteriorCost τ) D.symm)

include sym in
theorem shared_entropy_shear (mask : Nat) (a : Array Nat) :
    entropyOf (sharedTuple n w F) a = entropyOf (sharedTuple n w F) (shearRows n mask a) := by
  let e := shearEquiv (G := G) n mask a
  let f := fun (z : G × (Fin n → G)) => e (observation a (Fin.cons z.1 z.2))
  have D := sharedCopies_observation_flip w F sym (fun i : Fin n => mask.testBit i) f
  have E : f ∘ flipCopies (fun i : Fin n => mask.testBit i) = fun z =>
      observation (shearRows n mask a) (Fin.cons z.1 z.2) := funext (shear_obs _ _)
  rw [E] at D
  have H := entropy_map_injective ((sharedTuple n w F).map (observation a)) e e.injective
  simp only [sharedTuple,← StdSimplex.map_comp] at H
  unfold entropyOf sharedTuple
  simp only [← StdSimplex.map_comp]
  exact H.symm.trans (congrArg entropy D.symm)

end
end MartonPFR.BinaryRows

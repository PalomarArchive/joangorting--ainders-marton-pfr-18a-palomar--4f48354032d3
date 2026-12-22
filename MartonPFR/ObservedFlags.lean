module

public import MartonPFR.ObservedBlocks
public import MartonPFR.MarkedCodes


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] {n : Nat}

theorem singleton_entropy (P : StdSimplex ℝ (Fin n → G)) (v : Nat) :
    entropyOf P #[v] = entropy (P.map (scalar v)) := by
  apply entropy_map_eq_of_factors P (fun z _ => z) (fun y => y 0)
  · funext x j
    have H : j = 0 := by apply Fin.ext; have hj : j.val < 1 := j.isLt; change j.val = 0; omega
    subst j
    rfl
  · rfl

theorem singleton_reference (P : StdSimplex ℝ G) :
    entropyOf (powerLaw 1 P) #[1] = entropy P := by
  rw [singleton_entropy]
  have hi : Function.Injective (scalar (G := G) (n := 1) 1) := by
    intro x y he
    have h : x 0 = y 0 := by simpa [scalar,Fin.sum_univ_one] using he
    funext j
    exact (Subsingleton.elim j 0) ▸ h
  rw [entropy_map_injective _ _ hi,entropy_powerLaw]
  simp

theorem empty_observation (P : StdSimplex ℝ (Fin n → G)) :
    entropyOf P #[] = 0 := by
  let Q := P.map (observation (G := G) (#[] : Array Nat))
  have : Unique (Fin (#[] : Array Nat).size → G) := inferInstanceAs (Unique (Fin 0 → G))
  change entropy Q = 0
  simp [entropy]

theorem flagEntropy_push (P : StdSimplex ℝ (Fin n → G)) (w : Array Nat) (v : Nat) :
    flagCost entropy P w v = entropyOf P (w.push v) - entropyOf P w := by
  let pack := fun (y : (Fin w.size → G) × G) (j : Fin (w.push v).size) =>
    if h : j.val < w.size then y.1 ⟨j,h⟩ else y.2
  let unpack := fun (y : Fin (w.push v).size → G) =>
    ((fun (j : Fin w.size) => y ⟨j,by simp⟩),y ⟨w.size,by simp⟩)
  have he : entropyOf P (w.push v) = entropy (flagTable P w v) := by
    apply entropy_map_eq_of_factors P pack unpack
    · funext x j
      dsimp [pack,observation]
      split_ifs with h
      · simp [Array.getElem_push,h]
      · simp [Array.getElem_push,h]
    · funext x
      apply Prod.ext
      · funext j
        simp [unpack,observation,Array.getElem_push]
      · simp [unpack,observation]
  have hb : firstMarginal (flagTable P w v) = P.map (observation w) := by
    rw [firstMarginal_eq_map,flagTable,← StdSimplex.map_comp]
    rfl
  have H := entropy_chain (flagTable P w v)
  change entropy (flagTable P w v) = entropy _ + flagCost entropy P w v at H
  rw [hb] at H
  unfold entropyOf at he ⊢
  linarith

theorem flagEntropy_basis [Module (ZMod 2) G] (P : StdSimplex ℝ (Fin n → G))
    {w top : Array Nat} {v : Nat} {forward backward : Array (List Nat)}
    (hf : reconstructs (w.push v) top forward) (hb : reconstructs top (w.push v) backward) :
    flagCost entropy P w v = entropyOf P top - entropyOf P w := by
  rw [flagEntropy_push, entropyOf_basis P hf hb]

end
end MartonPFR.BinaryRows

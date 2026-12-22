module

public import MartonPFR.CyclicObservations


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] {n : Nat}

def pushLabelEquiv (w : Array Nat) (v : Nat) :
    (Fin (w.push v).size → G) ≃ ((Fin w.size → G) × G) where
  toFun y := (fun j => y ⟨j,by simp⟩,y ⟨w.size,by simp⟩)
  invFun y j := if h : j.val < w.size then y.1 ⟨j,h⟩ else y.2
  left_inv y := by
    funext j
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      apply Fin.ext
      have hj := j.isLt
      simp only [Array.size_push] at hj
      change w.size = j.val
      omega
  right_inv y := by ext <;> simp

omit [Fintype G] in
theorem pushLabel_eq (P : StdSimplex ℝ (Fin n → G)) (k : Array Nat) (b v : Nat) :
    (flagTable P (k.push b) v).map
      (fun p => (pushLabelEquiv (G := G) k b p.1,p.2)) =
      P.map (fun x => ((observation k x,scalar b x),scalar v x)) := by
  rw [flagTable,← StdSimplex.map_comp]
  congr 1
  funext x
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · funext j
    simp [pushLabelEquiv,observation,Array.getElem_push]
  · simp [pushLabelEquiv,observation]

theorem flag_push_cost (τ : StdSimplex ℝ G → ℝ) (P : StdSimplex ℝ (Fin n → G)) (k : Array Nat) (b v : Nat) :
    posteriorCost τ (P.map (fun x => ((observation k x,scalar b x),scalar v x))) =
      flagCost τ P (k.push b) v := by
  rw [← pushLabel_eq P k b v]
  exact posteriorCost_label_equiv _ _ _

theorem flag_entropy_table (P : StdSimplex ℝ (Fin n → G)) (k : Array Nat) (v : Nat) :
    entropy (flagTable P k v) = entropyOf P k + flagCost entropy P k v := by
  have H := entropy_chain (flagTable P k v)
  have he : firstMarginal (flagTable P k v) = P.map (observation k) := by
    rw [firstMarginal_eq_map,flagTable,← StdSimplex.map_comp]
    rfl
  exact H.trans (congrArg (fun z => entropy z + flagCost entropy P k v) he)

theorem cyclic_binary_fibres [Module (ZMod 2) G] (τ : StdSimplex ℝ G → ℝ) (M a b : ℝ)
    (license : ∀ (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G),
      M ≤ 2 * meanCost τ w F + a*cyclicX w F + b*cyclicS w F)
    (P : StdSimplex ℝ (Fin n → G)) (k : Array Nat) (s v : Nat) :
    let A := flagCost entropy P k v
    let B := flagCost entropy P k (s ^^^ v)
    let C := flagCost entropy P k s
    let U := flagCost entropy P (k.push s) v
    M ≤ 2*flagCost τ P (k.push s) v + a*(A+B-C-U) + b*(A+B-2*U) := by
  have H := cyclic_observed τ M a b license P (observation k) (scalar s) (scalar v)
  dsimp only at H ⊢
  rw [flag_push_cost] at H
  simp only [← scalar_xor] at H
  let J := P.map (fun x => ((observation k x,scalar s x),scalar v x))
  have baseJ : firstMarginal J = flagTable P k s := by
    rw [firstMarginal_eq_map,← StdSimplex.map_comp]
    rfl
  have eJ : entropy J = entropy (flagTable P k s) + flagCost entropy P (k.push s) v := by
    have HJ := entropy_chain J
    change entropy J = entropy (firstMarginal J) + posteriorCost entropy J at HJ
    rw [baseJ,flag_push_cost] at HJ
    exact HJ
  change M ≤ 2*flagCost τ P (k.push s) v +
    a*(entropy (flagTable P k v) + entropy (flagTable P k (s ^^^ v)) - entropy J - entropyOf P k) +
    b*(2*entropy (flagTable P k s) + (entropy (flagTable P k v) + entropy (flagTable P k (s ^^^ v))) -
      2*entropy J - 2*entropyOf P k) at H
  rw [eJ] at H
  simp only [flag_entropy_table] at H
  linarith only [H]

end
end MartonPFR.BinaryRows

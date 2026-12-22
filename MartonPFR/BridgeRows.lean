module

public import MartonPFR.FlagEquivalence


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows

structure BridgeWitness where
  common : Array Nat
  left : Array Nat
  right : Array Nat
  v : Nat
  u : Nat
  toLeft : Array (List Nat)
  toRight : Array (List Nat)
  translateLeft : List Nat

def BridgeWitness.valid (r : BridgeWitness) : Prop :=
  reconstructs r.common r.left r.toLeft ∧ reconstructs r.common r.right r.toRight ∧
  combine r.common r.translateLeft = r.u ^^^ r.v

instance BridgeWitness.decidableValid (r : BridgeWitness) : Decidable r.valid := by unfold BridgeWitness.valid; infer_instance

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem BridgeWitness.kl (r : BridgeWitness) (h : r.valid) {n : ℕ} (P : StdSimplex ℝ (Fin n → G))
    (R : StdSimplex ℝ G) :
    flagCost (klProjection R) P r.left r.v ≤ flagCost (klProjection R) P r.right r.u +
      flagCost entropy P r.right r.u - flagCost entropy P r.common r.u := by
  let L : ConditioningWitness := ⟨r.common,r.left,r.u,r.u ^^^ r.v,r.toLeft,r.translateLeft⟩
  let K : ConditioningWitness := ⟨r.common,r.right,r.u,0,r.toRight,[]⟩
  have HL := (L.kl ⟨h.1,h.2.2⟩ P R).1
  have HK := (K.kl ⟨h.2.1,rfl⟩ P R).2
  simp only [L,K,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] at HL HK
  linarith

theorem BridgeWitness.sound (r : BridgeWitness) (hr : r.valid) {n : ℕ} (P : StdSimplex ℝ (Fin n → G))
    {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) :
    flagCost (potential τ) P r.left r.v ≤ flagCost (potential τ) P r.right r.u +
      2 * (flagCost entropy P r.left r.v - flagCost entropy P r.common r.u) := by
  let L : ConditioningWitness := ⟨r.common,r.left,r.u,r.u ^^^ r.v,r.toLeft,r.translateLeft⟩
  let K : ConditioningWitness := ⟨r.common,r.right,r.u,0,r.toRight,[]⟩
  have HL := (L.sound ⟨hr.1,hr.2.2⟩ P h).2
  have HK := (K.sound ⟨hr.2.1,rfl⟩ P h).1
  simp only [L,K,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero] at HL HK
  linarith

omit [Module (ZMod 2) G] in
theorem flagCost_entropy {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (w : Array Nat) (v : Nat) :
    flagCost entropy P w v = entropy (flagTable P w v) - entropyOf P w := by
  have H := entropy_chain (flagTable P w v)
  have he : firstMarginal (flagTable P w v) = P.map (observation w) := by
    rw [firstMarginal_eq_map,flagTable,← StdSimplex.map_comp]
    rfl
  change entropy (flagTable P w v) = entropy (firstMarginal (flagTable P w v)) + flagCost entropy P w v at H
  rw [he] at H
  unfold entropyOf
  linarith

omit [Module (ZMod 2) G] in
theorem entropy_appended {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (w : Array Nat) (v : Nat) :
    entropy (flagTable P w v) = entropyOf P (w.push v) := by
  let a := fun y : Fin (w.push v).size → G =>
    ((fun i : Fin w.size => y ⟨i.val,by simp⟩),y ⟨w.size,by simp⟩)
  let b := fun y : (Fin w.size → G) × G => fun i : Fin (w.push v).size =>
    if h : i.val < w.size then y.1 ⟨i.val,h⟩ else y.2
  apply entropy_map_eq_of_factors P a b
  · funext x
    apply Prod.ext
    · funext i
      simp [a,observation,Array.getElem_push_lt]
    · simp [a,observation]
  · funext x i
    by_cases h : i.val < w.size
    · simp [b,observation,h,Array.getElem_push_lt]
    · have he : i.val = w.size := by have hi := i.isLt; simp at hi; omega
      simp [b,observation,he]

end MartonPFR.BinaryRows

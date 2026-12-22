module

public import MartonPFR.FlagEquivalence


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows

structure FlagWitness extends CodeWitness where
  sourceOutput : Nat
  compactOutput : Nat
  output : Nat
  known : List Nat
  reverseKnown : List Nat

def FlagWitness.valid (r : FlagWitness) : Prop :=
  r.toCodeWitness.valid ∧
  (∀ i : Fin r.positions.size,r.sourceOutput.testBit r.positions[i] = r.compactOutput.testBit i) ∧
  (∀ i : Fin r.width, r.sourceOutput.testBit i = true → ∃ j : Fin r.positions.size, r.positions[j] = i.val) ∧
  combine r.compact r.known = r.compactOutput ^^^ r.output ∧
  combine r.canonical r.reverseKnown = r.output ^^^ r.compactOutput

instance (r : FlagWitness) : Decidable r.valid := by unfold FlagWitness.valid; infer_instance

theorem FlagWitness.kl {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (r : FlagWitness) (h : r.valid) (P : StdSimplex ℝ G) :
    flagCost (klProjection P) (powerLaw r.width P) r.raw r.sourceOutput =
      flagCost (klProjection P) (powerLaw r.positions.size P) r.canonical r.output := by
  let f := r.toCodeWitness.embedding h.1
  obtain ⟨hg,hy',hn',hs,ht⟩ := h
  obtain ⟨_,_,sz,hy,hn,hf,hb⟩ := hg
  have B := flagCost_kl_basis hf hb hs ht (powerLaw r.positions.size P) P
  refine Eq.trans ?_ B
  apply flagCost_selected (G := G) f (fun _ => P) (klProjection P) r.raw r.compact sz
  · intro j i
    have hj : j.val < r.compact.size := sz ▸ j.isLt
    simpa [f,CodeWitness.embedding,hj] using hy j i
  · intro j i hi
    obtain ⟨a,ha⟩ := hn j i hi
    exact ⟨a,Fin.ext ha⟩
  · exact hy'
  · intro i hi
    obtain ⟨a,ha⟩ := hn' i hi
    exact ⟨a,Fin.ext ha⟩

end MartonPFR.BinaryRows

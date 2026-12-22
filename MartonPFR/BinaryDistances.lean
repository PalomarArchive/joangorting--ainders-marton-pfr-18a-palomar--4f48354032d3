module

public import MartonPFR.PairObservationDistance
public import MartonPFR.FreshFlags


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] {n : Nat}

omit [Module (ZMod 2) G] in
theorem independent_flag_tables (w z : Array Nat) (v u m : Nat)
    (hl : insideMask m (w.push v) = true) (hr : outsideMask m (z.push u) = true)
    (P : Fin n → StdSimplex ℝ G) :
    (independentInputs P).map (fun x => ((observation w x,scalar v x),(observation z x,scalar u x))) =
      independent (flagTable (independentInputs P) w v) (flagTable (independentInputs P) z u) := by
  let unpack (a : Array Nat) (b : Nat) (y : Fin (a.push b).size → G) :=
    ((fun (j : Fin a.size) => y ⟨j,by simp⟩),y ⟨a.size,by simp⟩)
  have he (a : Array Nat) (b : Nat) (x : Fin n → G) :
      unpack a b (observation (a.push b) x) = (observation a x,scalar b x) := by
    apply Prod.ext
    · funext j
      simp [unpack,observation,Array.getElem_push]
    · simp [unpack,observation]
  have H := map_independent ((independentInputs P).map (observation (w.push v)))
    ((independentInputs P).map (observation (z.push u))) (unpack w v) (unpack z u)
  rw [← independent_observation_blocks m _ _ hl hr P] at H
  simpa only [← StdSimplex.map_comp,Function.comp_def,he,flagTable] using H

theorem PairBasis.withOutput (b : PairBasis) (h : b.valid) (P : StdSimplex ℝ (Fin n → G)) (v : Nat) :
    entropy (flagTable P b.top v) =
      entropy (P.map (fun x => ((observation b.left x,observation b.right x),scalar v x))) := by
  let f := fun (y : (Fin b.left.size → G) × (Fin b.right.size → G)) (j : Fin b.top.size) =>
    combineValue y.1 (b.fromLeft[j.val]?.getD []) + combineValue y.2 (b.fromRight[j.val]?.getD [])
  let g := fun y : Fin b.top.size → G => (reconstruct (d := b.left) b.toLeft y,reconstruct (d := b.right) b.toRight y)
  apply entropy_map_eq_of_factors P (Prod.map f id) (Prod.map g id)
  · funext x
    refine Prod.ext ?_ rfl
    funext j
    change combineValue _ _ + combineValue _ _ = _
    rw [← combination_sound,← combination_sound,← scalar_xor,h.2.2 j]
    rfl
  · funext x
    exact Prod.ext (Prod.ext (realizes h.1 x) (realizes h.2.1 x)) rfl

theorem PairBasis.flagDistance (b : PairBasis) (h : b.valid) (v u m : Nat)
    (hl : insideMask m (b.left.push v) = true) (hr : outsideMask m (b.right.push u) = true)
    (P : Fin n → StdSimplex ℝ G) :
    let X := independentInputs P
    crossDistance (flagTable X b.left v) (flagTable X b.right u) =
      flagCost entropy X b.top (v ^^^ u) - (flagCost entropy X b.left v + flagCost entropy X b.right u)/2 := by
  let X := independentInputs P
  let L := flagTable X b.left v
  let R := flagTable X b.right u
  have K : labelledSum L R = X.map (fun x => ((observation b.left x,observation b.right x),scalar (v ^^^ u) x)) := by
    unfold labelledSum
    rw [← independent_flag_tables b.left b.right v u m hl hr P,← StdSimplex.map_comp]
    congr 1
    funext x
    exact Prod.ext rfl (scalar_xor v u x).symm
  have base : entropy (firstMarginal (labelledSum L R)) = entropyOf X b.top := by
    rw [K, firstMarginal_eq_map,← StdSimplex.map_comp,b.lawEntropy h]
    rfl
  have sumE := entropy_chain (labelledSum L R)
  change entropy (labelledSum L R) = entropy (firstMarginal (labelledSum L R)) +
    posteriorCost entropy (labelledSum L R) at sumE
  rw [base] at sumE
  have total : entropy (labelledSum L R) = entropy (flagTable X b.top (v ^^^ u)) := by
    rw [K,b.withOutput h]
  rw [total,flag_entropy_table] at sumE
  change crossDistance L R = _
  rw [crossDistance_formula,← add_left_cancel sumE]
  rfl

omit [Module (ZMod 2) G] in
theorem FlagWitness.compactLaw (w : FlagWitness) (h : w.valid) (P : StdSimplex ℝ G)
    (τ : StdSimplex ℝ G → ℝ) :
    flagCost τ (powerLaw w.width P) w.raw w.sourceOutput =
      flagCost τ (powerLaw w.positions.size P) w.compact w.compactOutput := by
  let f := w.toCodeWitness.embedding h.1
  obtain ⟨hg,hy',hn',_,_⟩ := h
  obtain ⟨_,_,sz,hy,hn,_,_⟩ := hg
  apply flagCost_selected (G := G) f (fun _ => P) τ w.raw w.compact sz
  · intro j i
    have hj : j.val < w.compact.size := sz ▸ j.isLt
    simpa [f,CodeWitness.embedding,hj] using hy j i
  · intro j i hi
    obtain ⟨a,ha⟩ := hn j i hi
    exact ⟨a,Fin.ext ha⟩
  · exact hy'
  · intro i hi
    obtain ⟨a,ha⟩ := hn' i hi
    exact ⟨a,Fin.ext ha⟩

end
end MartonPFR.BinaryRows

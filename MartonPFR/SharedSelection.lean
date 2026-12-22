module

public import MartonPFR.SharedObservations


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section
open BinaryRows

variable {G : Type} [Fintype G] [AddCommGroup G]
variable {m n : Nat}

omit [AddCommGroup G] in
theorem sharedTuple_select (f : Fin (m+1) ↪ Fin (n+1)) (h : f 0 = 0)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) :
    (sharedTuple n w F).map (fun x => x ∘ f) = sharedTuple m w F := by
  have ne (j : Fin m) : f j.succ ≠ 0 := by
    intro he
    have := f.injective (he.trans h.symm)
    exact Fin.succ_ne_zero _ this
  let g : Fin m ↪ Fin n := ⟨fun j => (f j.succ).pred (ne j),by
    intro j k he
    have eqn := congrArg Fin.succ he
    simp only [Fin.succ_pred] at eqn
    exact Fin.succ_injective _ (f.injective eqn)⟩
  have hg (j : Fin m) : (g j).succ = f j.succ := Fin.succ_pred _ (ne j)
  have E (p : G × (Fin n → G)) : (Fin.cons p.1 p.2) ∘ f = Fin.cons p.1 (p.2 ∘ g) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Function.comp_def,h]
    · change (Fin.cons (α := fun _ => G) p.1 p.2) (f k.succ) = _
      rw [← hg,Fin.cons_succ]
      rfl
  unfold sharedTuple
  rw [← StdSimplex.map_comp,← sharedCopies_select g w F,← StdSimplex.map_comp]
  congr 1
  funext p
  exact E p

namespace BinaryRows

omit [Fintype G] in
theorem CodeWitness.observation_selected (w : CodeWitness) (h : w.valid) (x : Fin w.width → G) :
    observation w.compact (x ∘ w.embedding h) =
      relabelInputs (finCongr h.2.2.1) (observation w.raw x) := by
  let f := w.embedding h
  obtain ⟨_,_,sz,hy,hn,_,_⟩ := h
  funext j
  obtain ⟨j,rfl⟩ := (finCongr sz).surjective j
  apply Eq.symm
  apply scalar_selected f
  · intro i
    have hj : j.val<w.compact.size := sz ▸ j.isLt
    simpa [f,CodeWitness.embedding,hj] using hy j i
  · intro i hi
    obtain ⟨a,ha⟩ := hn j i hi
    exact ⟨a,Fin.ext ha⟩

variable [Module (ZMod 2) G]

theorem CodeWitness.selectedLaw (w : CodeWitness) (hw : w.valid)
    (X : StdSimplex ℝ (Fin w.width → G)) (Y : StdSimplex ℝ (Fin w.positions.size → G))
    (h : X.map (fun x => x ∘ w.embedding hw) = Y) : entropyOf X w.raw = entropyOf Y w.canonical := by
  have B := entropyOf_basis Y hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
  refine Eq.trans ?_ B
  let d := relabelInputs (G := G) (finCongr hw.2.2.1)
  have he : observation w.compact ∘ (fun (x : Fin w.width → G) => x ∘ w.embedding hw) = d ∘ observation w.raw :=
    funext (w.observation_selected hw)
  unfold entropyOf
  rw [← h, ← StdSimplex.map_comp,he,StdSimplex.map_comp,entropy_map_injective _ _ d.injective]

theorem FlagWitness.selectedLaw (w : FlagWitness) (hw : w.valid)
    (X : StdSimplex ℝ (Fin w.width → G)) (Y : StdSimplex ℝ (Fin w.positions.size → G))
    (h : X.map (fun x => x ∘ w.toCodeWitness.embedding hw.1) = Y) {τ : StdSimplex ℝ G → ℝ} (ha : Admissible τ) :
    flagCost (potential τ) X w.raw w.sourceOutput = flagCost (potential τ) Y w.canonical w.output := by
  let f := w.toCodeWitness.embedding hw.1
  let d := relabelInputs (G := G) (finCongr hw.1.2.2.1)
  have B := flagCost_basis hw.1.2.2.2.2.2.1 hw.1.2.2.2.2.2.2 hw.2.2.2.1 hw.2.2.2.2 Y ha
  have E (x : Fin w.width → G) : scalar w.sourceOutput x = scalar w.compactOutput (x ∘ f) :=
    scalar_selected f _ _ hw.2.1 (fun i hi => by
      obtain ⟨j,hj⟩ := hw.2.2.1 i hi
      exact ⟨j,Fin.ext hj⟩) x
  have M : (flagTable X w.raw w.sourceOutput).map (fun p => (d p.1,p.2)) = flagTable Y w.compact w.compactOutput := by
    rw [← h,flagTable,flagTable,← StdSimplex.map_comp,← StdSimplex.map_comp]
    congr 1
    funext x
    exact Prod.ext (w.toCodeWitness.observation_selected hw.1 x).symm (E x)
  refine Eq.trans ?_ B
  exact (M ▸ posteriorCost_label_equiv d (flagTable X w.raw w.sourceOutput) (potential τ)).symm

end BinaryRows
end
end MartonPFR

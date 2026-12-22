module

public import MartonPFR.SharedShear
public import MartonPFR.SharedMarginal


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]
variable (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G)

def labelledTuple : (k : Nat) → StdSimplex ℝ (Fin k → G)
  | 0 => StdSimplex.single (fun _ => 0)
  | n+1 => sharedTuple n w F

def CodeWitness.keepsLabel (d : CodeWitness) : Prop := d.positions[0]? = some 0

instance (d : CodeWitness) : Decidable d.keepsLabel := by unfold CodeWitness.keepsLabel; infer_instance

theorem labelledTuple_selected (d : CodeWitness) (hd : d.valid) (hl : d.keepsLabel) :
    (labelledTuple w F d.width).map (fun x => x ∘ d.embedding hd) = labelledTuple w F d.positions.size := by
  have pos : 0 < d.positions.size := by
    by_contra! h
    have hh := Array.getElem?_eq_none (xs := d.positions) (i := 0) h
    have bad := hh.symm.trans hl
    cases bad
  let f := d.embedding hd
  have hx : (f ⟨0,pos⟩).val = 0 := by
    change d.positions[0] = 0
    exact Option.some.inj ((Array.getElem?_eq_getElem pos).symm.trans hl)
  have size := (f ⟨0,pos⟩).isLt
  have step {m n : Nat} (emb : Fin m ↪ Fin n) (hm : 0 < m) (hn : 0 < n) (h0 : (emb ⟨0,hm⟩).val = 0) :
      (labelledTuple w F n).map (fun x => x ∘ emb) = labelledTuple w F m := by
    cases m with
    | zero => omega
    | succ m =>
      cases n with
      | zero => omega
      | succ n => exact sharedTuple_select emb (Fin.ext h0) w F
  apply step f pos (by omega) hx

variable [Module (ZMod 2) G]

theorem shared_code {n m mask : Nat} {raw : Array Nat} (d : CodeWitness)
    (hd : d.valid) (hl : d.keepsLabel) (hn : d.width=n+1) (hm : d.positions.size=m+1)
    (he : shearRows n mask raw=d.raw) (sym : ∀ c, translate (F c) c=F c) :
    entropyOf (sharedTuple n w F) raw = entropyOf (sharedTuple m w F) d.canonical := by
  rw [shared_entropy_shear w F sym mask raw,he]
  have H := d.selectedLaw hd _ _ (labelledTuple_selected w F d hd hl)
  rwa [hn,hm] at H

theorem shared_flag_code {n m mask v : Nat} {raw : Array Nat} (d : FlagWitness)
    (hd : d.valid) (hl : d.toCodeWitness.keepsLabel) (hn : d.width=n+1) (hm : d.positions.size=m+1)
    (he : shearRows n mask raw=d.raw) (hv : shearMask n mask v=d.sourceOutput)
    (sym : ∀ c, translate (F c) c=F c) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) :
    flagCost (potential τ) (sharedTuple n w F) raw v =
      flagCost (potential τ) (sharedTuple m w F) d.canonical d.output := by
  rw [shared_flag_shear w F sym mask raw v,he,hv]
  have H := d.selectedLaw hd _ _ (labelledTuple_selected w F d.toCodeWitness hd.1 hl) ha
  rwa [hn,hm] at H

end
end MartonPFR.BinaryRows

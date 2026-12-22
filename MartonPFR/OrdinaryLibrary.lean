module

public import MartonPFR.OrdinaryInverse


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

abbrev OrdinaryRule := AdmissibleRowWitness OrdinaryEntropy OrdinaryFlagEntropy OrdinaryPotential

inductive OrdinarySource where
  | rule (width colors : Nat) (w : OrdinaryRule)
  | inverse (w : OrdinaryInverse)

def OrdinarySource.check (s : OrdinarySource) (t : Array OrdinaryColumn) : Bool :=
  match s with
  | .rule n c w => w.check (ordinarySyntax t n c)
  | .inverse w => w.check t

def OrdinarySource.terms (s : OrdinarySource) (p : KLCurvePoint) (diag gen : KLCap) : SparseRow :=
  match s with
  | .rule n c w => w.terms (ordinarySyntax #[] n c) p
  | .inverse w => w.terms diag gen

theorem ordinary_terms_table (w : OrdinaryRule) (n c : Nat) (t : Array OrdinaryColumn) (p : KLCurvePoint) :
    w.terms (ordinarySyntax #[] n c) p = w.terms (ordinarySyntax t n c) p := by
  induction w with
  | add l r il ir => exact congrArg₂ List.append il ir
  | _ => rfl

theorem OrdinarySource.sound {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (k : OrdinarySource) {table : Array OrdinaryColumn} {x : Nat → ℝ} (hk : k.check table = true)
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) (val : OrdinaryValues s τ table x)
    (obj : x 0 = minimumCost τ-2*s.baseline τ) (diag gen : KLCap) (hd : 0 < diag.den) (hg : 0 < gen.den)
    {points : Array KLCurvePoint} (lic : DiagramLicenses τ diag.value gen.value points) (j : Fin points.size)
    (hp : 0 < points[j].den) : 0 ≤ sparseValue (k.terms points[j] diag gen) x := by
  cases k with
  | rule n c w =>
    rw [terms,ordinary_terms_table w n c table]
    exact w.sound (s.sample τ n c) τ ha _ x (ordinaryModels s τ ha val n c) _ hp obj (lic.cyclic j) hk
  | inverse w => exact w.sound hk s τ ha val obj diag gen hd hg lic

noncomputable def ordinaryValue {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (t : Array OrdinaryColumn) (other : Nat → ℝ) (j : Nat) : ℝ :=
  match t[j]?.getD .other with
  | .entropy n c b => (s.sample τ n c).center b
  | .potential n c b v => (s.sample τ n c).pot τ b v
  | .other => other j

theorem ordinaryValue_models {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (t : Array OrdinaryColumn) (other : Nat → ℝ) :
    OrdinaryValues s τ t (ordinaryValue s τ t other) := by
  constructor
  · intro j n c w h
    simp [ordinaryValue,h]
  · intro j n c w v h
    simp [ordinaryValue,h]

end MartonPFR.Certificate

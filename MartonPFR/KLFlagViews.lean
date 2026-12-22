module

public import MartonPFR.KLEntropyViews
public import MartonPFR.RowAlgebra
public import MartonPFR.FreshFlags


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

structure FlagEntropyView where
  base : EntropyView
  top : EntropyView
  output : Nat
  forward : Array (List Nat)
  backward : Array (List Nat)

def FlagEntropyView.check (v : FlagEntropyView) (table : Array KLCoordinate) : Bool :=
  v.base.check table && v.top.check table &&
  reconstructsFast (v.base.raw.push v.output) v.top.raw v.forward &&
  reconstructsFast v.top.raw (v.base.raw.push v.output) v.backward && decide
    (v.top.width = v.base.width ∧ v.top.raw.size = v.base.raw.size + 1)

def FlagEntropyView.terms (v : FlagEntropyView) : SparseRow := v.top.terms ++ scaledRow (-1) v.base.terms

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem FlagEntropyView.sound (v : FlagEntropyView) (table : Array KLCoordinate)
    (h : v.check table = true) (P : StdSimplex ℝ G) :
    sparseValue v.terms (EntropyView.meaning table P) =
      flagCost entropy (powerLaw v.base.width P) v.base.raw v.output - entropy P := by
  simp only [FlagEntropyView.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb,ht⟩,ff⟩,bf⟩,ww,sz⟩ := h
  have f := reconstructsFast_sound ff
  have b := reconstructsFast_sound bf
  rw [terms,sparseValue_append,sparseValue_scale,v.base.sound table hb,v.top.sound table ht,
    flagEntropy_basis _ f b,ww,sz]
  push_cast
  ring

inductive ProjectionView where
  | column (index : Nat) (w : FlagWitness)
  | fresh (width axis : Nat) (w : ConditioningWitness)
  | trim (whole kept : FlagEntropyView) (w : ConditioningWitness) (child : ProjectionView)

namespace ProjectionView

def width : ProjectionView → Nat
  | .column _ w => w.width
  | .fresh n _ _ => n
  | .trim v _ _ _ => v.base.width

def base : ProjectionView → Array Nat
  | .column _ w => w.raw
  | .fresh _ _ w => w.z
  | .trim v _ _ _ => v.base.raw

def output : ProjectionView → Nat
  | .column _ w => w.sourceOutput
  | .fresh _ _ w => w.v ^^^ w.shift
  | .trim v _ _ _ => v.output

def terms : ProjectionView → SparseRow
  | .column i _ => [(i,1)]
  | .fresh .. => []
  | .trim _ _ _ child => child.terms

def check (table : Array KLCoordinate) : ProjectionView → Bool
  | .column i w => w.checkFast && decide (table[i]? = some (.projection w.positions.size w.canonical w.output))
  | .fresh n k w => w.checkFast && decide (k < n ∧ w.v = 2^k) && outsideMask (2^k) w.w
  | .trim whole kept w child => whole.check table && kept.check table && child.check table &&
      sameRow whole.terms kept.terms && w.checkFast && decide (w.w = whole.base.raw ∧
        w.z = kept.base.raw ∧ w.v = whole.output ∧ w.v ^^^ w.shift = kept.output ∧
        kept.base.width = whole.base.width ∧ child.width = kept.base.width ∧
        child.base = kept.base.raw ∧ child.output = kept.output)

theorem sound (v : ProjectionView) (table : Array KLCoordinate)
    (h : v.check table = true) (P : StdSimplex ℝ G) :
    sparseValue v.terms (EntropyView.meaning table P) =
      flagCost (klProjection P) (powerLaw v.width P) v.base v.output := by
  induction v with
  | column i w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hvf,he⟩ := h
    have hv := w.checkFast_sound hvf
    simpa [terms,width,base,output,sparseValue,EntropyView.meaning,he,KLCoordinate.value]
      using (w.kl hv P).symm
  | fresh n k w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hwf,hk,hv⟩,hm⟩ := h
    have hw := w.checkFast_sound hwf
    simpa [terms,width,base,output,sparseValue] using
      (fresh_projection P w hw (⟨k,hk⟩ : Fin n) hv hm).symm
  | trim whole kept w child ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hw,hk⟩,hc⟩,he⟩,hvf⟩,wl,wk,vo,ko,sz,cw,cb,co⟩ := h
    have hv := w.checkFast_sound hvf
    have H := w.kl hv (powerLaw whole.base.width P) P
    rw [wl,wk,ko,vo] at H
    have E := sameRow_value he (EntropyView.meaning table P)
    rw [whole.sound table hw,kept.sound table hk,sz] at E
    have K := ih hc
    rw [cw,sz,cb,co] at K
    change sparseValue child.terms _ = flagCost _ (powerLaw whole.base.width P) whole.base.raw whole.output
    linarith

end ProjectionView
end MartonPFR.Certificate

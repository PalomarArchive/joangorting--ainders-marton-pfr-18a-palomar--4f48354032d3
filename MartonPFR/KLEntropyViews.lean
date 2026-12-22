module

public import MartonPFR.ObservedFlags
public import MartonPFR.FastCodeCheck
public import MartonPFR.TerminalLaw
public import MartonPFR.SparseRows


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

/-- A component of a centered entropy expands to one recorded coordinate, a
single input with zero centered entropy, or a sum on independent supports. -/
inductive EntropyView where
  | empty (width : Nat)
  | singleton (witness : CodeWitness)
  | column (index : Nat) (witness : CodeWitness)
  | split (basis : PairBasis) (mask : Nat) (left right : EntropyView)

namespace EntropyView

def width : EntropyView → Nat
  | .empty n => n
  | .singleton w | .column _ w => w.width
  | .split _ _ l _ => l.width

def raw : EntropyView → Array Nat
  | .empty _ => #[]
  | .singleton w | .column _ w => w.raw
  | .split b _ _ _ => b.top

def terms : EntropyView → SparseRow
  | .empty _ | .singleton _ => []
  | .column i _ => [(i,1)]
  | .split _ _ l r => l.terms ++ r.terms

def check (table : Array KLCoordinate) : EntropyView → Bool
  | .empty _ => true
  | .singleton w => w.checkFast && decide (w.positions.size = 1 ∧ w.canonical = #[1] ∧ w.raw.size = 1)
  | .column i w => w.checkFast && decide (w.raw.size = w.canonical.size ∧
      (table[i]?.bind KLCoordinateCenter) = some (w.positions.size,w.canonical))
  | .split b m l r => b.checkFast && insideMask m b.left && outsideMask m b.right &&
      decide (b.left = l.raw ∧ b.right = r.raw ∧ l.width = r.width ∧ b.top.size = b.left.size + b.right.size) &&
      l.check table && r.check table

noncomputable def meaning {G : Type} [Fintype G] [AddCommGroup G]
    (table : Array KLCoordinate) (P : StdSimplex ℝ G) (i : Nat) : ℝ :=
  (table[i]?.getD .objective).value P

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem sound (e : EntropyView) (table : Array KLCoordinate) (h : e.check table = true)
    (P : StdSimplex ℝ G) :
    sparseValue e.terms (meaning table P) =
      entropyOf (powerLaw e.width P) e.raw - e.raw.size * entropy P := by
  induction e with
  | empty n => simp [terms,sparseValue,raw,width,empty_observation]
  | singleton w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hvf,hn,hc,hs⟩ := h
    have hv := w.checkFast_sound hvf
    have H := w.sound hv (fun _ => P)
    change entropyOf (powerLaw w.width P) w.raw = entropyOf (powerLaw w.positions.size P) w.canonical at H
    rw [hn,hc,singleton_reference] at H
    simp [terms,width,raw,sparseValue,H,hs]
  | column i w =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hvf,hs,hk⟩ := h
    have hv := w.checkFast_sound hvf
    have H := w.sound hv (fun _ => P)
    change entropyOf (powerLaw w.width P) w.raw = entropyOf (powerLaw w.positions.size P) w.canonical at H
    cases he : table[i]? with
    | none => simp [he] at hk
    | some k =>
      rw [he] at hk
      have K := coordinateCenter_value (k := k) hk P
      simpa [terms,width,raw,sparseValue,meaning,he,H,hs] using K
  | split b m l r il ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hbf,hl⟩,hr⟩,bl,br,ww,sz⟩,cl⟩,cr⟩ := h
    have hb := b.checkFast_sound hbf
    have B := b.disjointEntropy hb m hl hr (fun _ : Fin l.width => P)
    change entropyOf (powerLaw l.width P) b.top =
      entropyOf (powerLaw l.width P) b.left + entropyOf (powerLaw l.width P) b.right at B
    have L := il cl
    have R := ir cr
    rw [← ww] at R
    simp only [terms,sparseValue,List.map_append,List.sum_append] at L R ⊢
    simp only [raw,width,sz,Nat.cast_add,bl,br,B] at *
    linarith

end EntropyView
end MartonPFR.Certificate

module

public import MartonPFR.KLInverseWitness
public import MartonPFR.KLCyclicWitness


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate

structure KLCurvePoint where
  a : Nat
  b : Nat
  den : Nat
  deriving Inhabited

structure KLCap where
  num : Nat
  den : Nat

noncomputable def KLCap.value (q : KLCap) : ℝ := q.num/(q.den:ℝ)

inductive KLSource where
  | elementary (w : KLRowWitness)
  | cyclic (w : KLCyclicWitness)
  | inverse (w : KLInverseWitness)

def KLSource.check (s : KLSource) (table : Array KLCoordinate) : Bool :=
  match s with
  | .elementary w => w.check table
  | .cyclic w => w.check table
  | .inverse w => w.check table

def KLCyclicWitness.atPoint (w : KLCyclicWitness) (p : KLCurvePoint) : KLCyclicWitness :=
  { w with a := p.a, b := p.b, den := p.den }

def KLInverseWitness.atCap (w : KLInverseWitness) (c : KLCap) : KLInverseWitness :=
  { w with numerator := c.num, denominator := c.den }

def KLSource.terms (s : KLSource) (p : KLCurvePoint) (c : KLCap) : SparseRow :=
  match s with
  | .elementary w => w.terms
  | .cyclic w => (w.atPoint p).terms
  | .inverse w => (w.atCap c).terms

theorem KLSource.sound {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (s : KLSource) (table : Array KLCoordinate) (hw : s.check table = true) (P : StdSimplex ℝ G)
    (p : KLCurvePoint) (c : KLCap) (hp : 0 < p.den) (hc : 0 < c.den)
    (cyc : KLCyclicLicense P (p.a/(p.den:ℝ)) (p.b/(p.den:ℝ))) (cap : UniversalKL c.value) :
    0 ≤ sparseValue (s.terms p c) (EntropyView.meaning table P) := by
  cases s with
  | elementary w => exact w.sound table hw P
  | cyclic w =>
    have H : (w.atPoint p).check table = true := by
      have H' : w.check table = true := hw
      cases w
      simp only [KLCyclicWitness.atPoint,KLCyclicWitness.check,Bool.and_eq_true,decide_eq_true_eq] at H' ⊢
      exact ⟨⟨⟨H'.1.1.1, hp, H'.1.1.2.2⟩, H'.1.2⟩, H'.2⟩
    exact (w.atPoint p).sound table H P cyc
  | inverse w =>
    have H : (w.atCap c).check table = true := by
      have H' : w.check table = true := hw
      cases w
      simp only [KLInverseWitness.atCap,KLInverseWitness.check,Bool.and_eq_true,decide_eq_true_eq] at H' ⊢
      exact ⟨H'.1,decide_eq_true ⟨hc,H'.2.2⟩⟩
    exact (w.atCap c).sound table H P cap

structure KLCall where
  source : Nat
  curve : Nat
  factor : Nat
  deriving Inhabited

def mappedRow (map : Array Nat) (r : SparseRow) : SparseRow :=
  r.map fun p => (map[p.1]?.getD 0,p.2)

theorem mappedRow_value (map : Array Nat) (r : SparseRow) (x : Nat → ℝ) :
    sparseValue (mappedRow map r) x = sparseValue r (fun i => x (map[i]?.getD 0)) := by
  simp [sparseValue,mappedRow,Function.comp_def]

def KLCall.check (v : KLCall) (lib : Array KLSource) (curve : Array KLCurvePoint) (cap : KLCap)
    (map : Array Nat) (r : SparseRow) : Bool :=
  match lib[v.source]?, curve[v.curve]? with
  | some s, some p => decide (0 < v.factor) && r.all (fun e => e.1 < map.size) &&
      sameRow (scaledRow v.factor (mappedRow map r)) (s.terms p cap)
  | _, _ => false

theorem KLCall.holds {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (c : KLCall) (lib : Array KLSource) (table : Array KLCoordinate) (map : Array Nat)
    (curve : Array KLCurvePoint) (cap : KLCap) (r : SparseRow)
    (valid : c.check lib curve cap map r = true)
    (libOK : ∀ j : Fin lib.size, lib[j].check table = true)
    (curveOK : ∀ j : Fin curve.size, 0 < curve[j].den) (capOK : 0 < cap.den)
    (P : StdSimplex ℝ G) (bound : UniversalKL cap.value)
    (license : ∀ j : Fin curve.size, KLCyclicLicense P (curve[j].a/(curve[j].den:ℝ)) (curve[j].b/(curve[j].den:ℝ))) :
    0 ≤ sparseValue r (padded (fun i : Fin map.size => EntropyView.meaning table P (map[i]))) := by
  unfold check at valid
  cases hs : lib[c.source]? with
  | none => simp [hs] at valid
  | some s =>
    cases hp : curve[c.curve]? with
    | none => simp [hs,hp] at valid
    | some p =>
      obtain ⟨is,es⟩ := Array.getElem?_eq_some_iff.mp hs
      obtain ⟨ip,ep⟩ := Array.getElem?_eq_some_iff.mp hp
      subst s p
      simp only [hs,hp,Bool.and_eq_true,decide_eq_true_eq] at valid
      obtain ⟨⟨hf,hr⟩,eqn⟩ := valid
      have H := (lib[c.source]).sound table (libOK ⟨_,is⟩) P (curve[c.curve]) cap
        (curveOK ⟨_,ip⟩) capOK (license ⟨_,ip⟩) bound
      have K := row_nonnegative_of_match hf eqn _ H
      rw [mappedRow_value] at K
      convert K using 1
      unfold sparseValue
      congr 1
      apply List.map_congr_left
      intro entry h
      have hi : entry.1 < map.size := of_decide_eq_true (List.all_eq_true.mp hr entry h)
      simp [padded,hi]

end MartonPFR.Certificate

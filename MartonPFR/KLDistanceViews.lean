module

public import MartonPFR.BinaryDistances
public import MartonPFR.KLFlagViews


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

structure FlagKey where
  width : Nat
  rows : Array Nat
  output : Nat
  deriving DecidableEq

def FlagKey.ofCopy (w : FlagWitness) : FlagKey := ⟨w.positions.size,w.compact,w.compactOutput⟩

noncomputable def FlagKey.law {G : Type} [Fintype G] [AddCommGroup G]
    (k : FlagKey) (P : StdSimplex ℝ G) := flagTable (powerLaw k.width P) k.rows k.output

structure DistanceView where
  pair : PairBasis
  mask : Nat
  first : FlagEntropyView
  second : FlagEntropyView
  combined : FlagEntropyView
  leftCopy : FlagWitness
  rightCopy : FlagWitness

namespace DistanceView
def check (w : DistanceView) (t : Array KLCoordinate) : Bool :=
  w.first.check t && w.second.check t && w.combined.check t &&
  insideMask w.mask (w.first.base.raw.push w.first.output) &&
  outsideMask w.mask (w.second.base.raw.push w.second.output) && w.pair.checkFast && w.leftCopy.checkFast && w.rightCopy.checkFast && decide
    (
     w.pair.left = w.first.base.raw ∧ w.pair.right = w.second.base.raw ∧
     w.pair.top = w.combined.base.raw ∧ w.combined.output = w.first.output ^^^ w.second.output ∧
     w.leftCopy.raw = w.first.base.raw ∧ w.leftCopy.sourceOutput = w.first.output ∧
     w.rightCopy.raw = w.second.base.raw ∧ w.rightCopy.sourceOutput = w.second.output ∧
     w.second.base.width = w.first.base.width ∧ w.combined.base.width = w.first.base.width ∧
     w.leftCopy.width = w.first.base.width ∧ w.rightCopy.width = w.first.base.width)

def terms (w : DistanceView) : SparseRow :=
  scaledRow 2 w.combined.terms ++ scaledRow (-1) w.first.terms ++ scaledRow (-1) w.second.terms

def left (w : DistanceView) : FlagKey := .ofCopy w.leftCopy
def right (w : DistanceView) : FlagKey := .ofCopy w.rightCopy

theorem sound {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] (w : DistanceView)
    (t : Array KLCoordinate) (hw : w.check t = true) (P : StdSimplex ℝ G) :
    sparseValue w.terms (EntropyView.meaning t P) = 2 * crossDistance (w.left.law P) (w.right.law P) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,im⟩,om⟩,hpf⟩,hlf⟩,hrf⟩,pa,pb,pc,cv,la,lv,rb,rv,sb,sc,sl,sr⟩ := hw
  have hp := w.pair.checkFast_sound hpf
  have hl := w.leftCopy.checkFast_sound hlf
  have hr := w.rightCopy.checkFast_sound hrf
  rw [← pa] at im
  rw [← pb] at om
  let X := powerLaw w.first.base.width P
  have H := w.pair.flagDistance hp w.first.output w.second.output w.mask im om (fun _ : Fin w.first.base.width => P)
  dsimp only at H
  rw [pa,pb,pc,← cv] at H
  let A := flagTable X w.first.base.raw w.first.output
  let B := flagTable X w.second.base.raw w.second.output
  have copyA (τ : StdSimplex ℝ G → ℝ) : posteriorCost τ A = posteriorCost τ (w.left.law P) := by
    have H := w.leftCopy.compactLaw hl P τ
    rw [sl,la,lv] at H
    exact H
  have copyB (τ : StdSimplex ℝ G → ℝ) : posteriorCost τ B = posteriorCost τ (w.right.law P) := by
    have H := w.rightCopy.compactLaw hr P τ
    rw [sr,rb,rv] at H
    exact H
  have D : crossDistance A B = crossDistance (w.left.law P) (w.right.law P) := by
    unfold crossDistance
    simp_rw [copyB,copyA]
  rw [← D]
  change crossDistance A B = _ at H
  simp only [terms,sparseValue_append,sparseValue_scale,w.combined.sound t hc,w.first.sound t ha,
    w.second.sound t hb,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  rw [sb,sc]
  rw [H]
  unfold powerLaw
  ring

end DistanceView
end MartonPFR.Certificate

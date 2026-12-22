module

public import MartonPFR.AdmissibleRowWitness
public import MartonPFR.KLDistanceViews


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

structure ColoredFlag where
  width : Nat
  colors : Nat
  rows : Array Nat
  output : Nat
  deriving DecidableEq

noncomputable def ColoredFlag.law {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]
    (k : ColoredFlag) (s : SourceFamily I G) (i : I × Bool) :=
  flagTable (independentInputs (fun j : Fin k.width => s.input k.colors i j)) k.rows k.output

structure ColoredCopy where
  targetColors : Nat
  witness : FlagWitness

def ColoredCopy.key (w : ColoredCopy) : ColoredFlag :=
  ⟨w.witness.positions.size,w.targetColors,w.witness.compact,w.witness.compactOutput⟩

def ColoredCopy.check (w : ColoredCopy) (n src : Nat) : Prop :=
  w.witness.valid ∧ w.witness.width = n ∧ SourceFamily.preservesTypes src w.targetColors false w.witness.positions

instance ColoredCopy.decCheck (w : ColoredCopy) (n src : Nat) : Decidable (w.check n src) := by
  unfold ColoredCopy.check; infer_instance

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

theorem ColoredCopy.sound (w : ColoredCopy) (s : SourceFamily I G) (i : I × Bool) {n c : Nat}
    (hc : w.check n c) (τ : StdSimplex ℝ G → ℝ) :
    flagCost τ (independentInputs (fun j : Fin n => s.input c i j)) w.witness.raw w.witness.sourceOutput =
      posteriorCost τ (w.key.law s i) := by
  obtain ⟨hv,wn,colors⟩ := hc
  subst n
  let f := w.witness.toCodeWitness.embedding hv.1
  obtain ⟨hg,hy',hn',_,_⟩ := hv
  obtain ⟨_,_,sz,hy,hn,_,_⟩ := hg
  have E (j : Fin w.witness.positions.size) : s.input c i (f j) = s.input w.targetColors i j := by
    change s.input c i w.witness.positions[j] = _
    simp only [SourceFamily.input,colors j,Bool.xor_false]
  have C := @flagCost_selected G _ _ w.witness.positions.size w.witness.width f
    (fun j => s.input c i j) τ w.witness.raw w.witness.compact sz w.witness.sourceOutput w.witness.compactOutput
  have D := C (fun j k => by
      have hj : j.val < w.witness.compact.size := sz ▸ j.isLt
      simpa [f,CodeWitness.embedding,hj] using hy j k)
    (fun j k hk => by obtain ⟨b,hb⟩ := hn j k hk; exact ⟨b,Fin.ext hb⟩) hy'
    (fun k hk => by obtain ⟨b,hb⟩ := hn' k hk; exact ⟨b,Fin.ext hb⟩)
  simp_rw [E] at D
  exact D

structure OrdinaryDistance where
  width : Nat
  colors : Nat
  pair : PairBasis
  mask : Nat
  first : OrdinaryFlagEntropy
  second : OrdinaryFlagEntropy
  combined : OrdinaryFlagEntropy
  left : ColoredCopy
  right : ColoredCopy

namespace OrdinaryDistance

def check (w : OrdinaryDistance) (t : Array OrdinaryColumn) : Bool :=
  w.first.check t w.width w.colors && w.second.check t w.width w.colors && w.combined.check t w.width w.colors &&
  insideMask w.mask (w.first.base.raw.push w.first.output) &&
  outsideMask w.mask (w.second.base.raw.push w.second.output) && w.pair.checkFast && w.left.witness.checkFast && w.right.witness.checkFast &&
  SourceFamily.preservesTypesFast w.colors w.left.targetColors false w.left.witness.positions &&
  SourceFamily.preservesTypesFast w.colors w.right.targetColors false w.right.witness.positions &&
  (w.left.witness.width == w.width) && (w.right.witness.width == w.width) &&
  arrEq w.pair.left w.first.base.raw && arrEq w.pair.right w.second.base.raw &&
  arrEq w.pair.top w.combined.base.raw && (w.combined.output == (w.first.output ^^^ w.second.output)) &&
  arrEq w.left.witness.raw w.first.base.raw && (w.left.witness.sourceOutput == w.first.output) &&
  arrEq w.right.witness.raw w.second.base.raw && (w.right.witness.sourceOutput == w.second.output)

def terms (w : OrdinaryDistance) : SparseRow :=
  scaledRow 2 w.combined.terms ++ scaledRow (-1) w.first.terms ++ scaledRow (-1) w.second.terms

theorem sound [Module (ZMod 2) G] (w : OrdinaryDistance) {t : Array OrdinaryColumn} (hw : w.check t = true)
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) {x : Nat → ℝ} (val : OrdinaryValues s τ t x) :
    sparseValue w.terms x = 2 * average s.worlds
      (fun i => crossDistance (w.left.key.law s i) (w.right.key.law s i)) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,im⟩,om⟩,hpf⟩,hlf⟩,hrf⟩,hlcf⟩,hrcf⟩,hlw⟩,hrw⟩,paf⟩,pbf⟩,pcf⟩,cv⟩,laf⟩,lv⟩,rbf⟩,rv⟩ := hw
  have pa := arrEq_sound paf; have pb := arrEq_sound pbf; have pc := arrEq_sound pcf
  have la := arrEq_sound laf; have rb := arrEq_sound rbf
  have hlc := SourceFamily.preservesTypesFast_sound hlcf
  have hrc := SourceFamily.preservesTypesFast_sound hrcf
  have hp := w.pair.checkFast_sound hpf
  have hl : w.left.check w.width w.colors := ⟨w.left.witness.checkFast_sound hlf, hlw, hlc⟩
  have hr : w.right.check w.width w.colors := ⟨w.right.witness.checkFast_sound hrf, hrw, hrc⟩
  rw [← pa] at im
  rw [← pb] at om
  let e := s.sample τ w.width w.colors
  have H (i : I × Bool) : 2*crossDistance (w.left.key.law s i) (w.right.key.law s i) =
      2*flagCost entropy (e.law i) w.combined.base.raw w.combined.output -
        flagCost entropy (e.law i) w.first.base.raw w.first.output -
        flagCost entropy (e.law i) w.second.base.raw w.second.output := by
    have B := w.pair.flagDistance hp w.first.output w.second.output w.mask im om
      (fun j : Fin w.width => s.input w.colors i j)
    dsimp only at B
    rw [pa,pb,pc,← cv] at B
    let L0 := flagTable (e.law i) w.first.base.raw w.first.output
    let R0 := flagTable (e.law i) w.second.base.raw w.second.output
    have L (f : StdSimplex ℝ G → ℝ) : posteriorCost f L0 = posteriorCost f (w.left.key.law s i) := by
      have A := w.left.sound s i hl f
      rw [la,lv] at A
      exact A
    have R (f : StdSimplex ℝ G → ℝ) : posteriorCost f R0 = posteriorCost f (w.right.key.law s i) := by
      have A := w.right.sound s i hr f
      rw [rb,rv] at A
      exact A
    have D : crossDistance L0 R0 = crossDistance (w.left.key.law s i) (w.right.key.law s i) := by
      unfold crossDistance
      simp_rw [R,L]
    change crossDistance L0 R0 = flagCost entropy (e.law i) w.combined.base.raw w.combined.output -
      (flagCost entropy (e.law i) w.first.base.raw w.first.output + flagCost entropy (e.law i) w.second.base.raw w.second.output)/2 at B
    rw [← D,B]
    ring
  have H' := congrArg (average s.worlds) (funext H)
  simp only [average_mul,average_sub] at H'
  rw [terms,sparseValue_append,sparseValue_append,sparseValue_scale,sparseValue_scale,sparseValue_scale,
    w.combined.sound hc s τ val,w.first.sound ha s τ val,w.second.sound hb s τ val]
  change _ = 2*average s.worlds _
  rw [H']
  unfold DiagramSample.ent
  dsimp only [e,SourceFamily.sample]
  push_cast
  ring

end OrdinaryDistance

structure OrdinaryFee where
  key : ColoredFlag
  ent : OrdinaryFlagEntropy
  pot : OrdinaryPotential

def OrdinaryFee.check (w : OrdinaryFee) (t : Array OrdinaryColumn) : Bool :=
  w.ent.check t w.key.width w.key.colors && w.pot.check t w.key.width w.key.colors &&
  arrEq w.ent.base.raw w.key.rows && (w.ent.output == w.key.output) &&
  arrEq w.pot.base w.key.rows && (w.pot.output == w.key.output)

def OrdinaryFee.terms (w : OrdinaryFee) : SparseRow := w.pot.terms ++ scaledRow (-1) w.ent.terms

theorem OrdinaryFee.sound [Module (ZMod 2) G] (w : OrdinaryFee) {t : Array OrdinaryColumn} (hw : w.check t = true)
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ} (val : OrdinaryValues s τ t x) :
    sparseValue w.terms x = 2*average s.worlds (fun i => posteriorCost τ (w.key.law s i)) - 2*s.baseline τ := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨⟨he,hp⟩,ebf⟩,eo⟩,pbf⟩,po⟩ := hw
  have eb := arrEq_sound ebf; have pb := arrEq_sound pbf
  rw [terms,sparseValue_append,sparseValue_scale,w.pot.sound hp s τ ha val,w.ent.sound he s τ val,pb,po,eb,eo]
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,DiagramSample.fee_eq]
  rfl

end MartonPFR.Certificate

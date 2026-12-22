module

public import MartonPFR.KLFlagViews
public import MartonPFR.BridgeRows


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

inductive KLRowWitness where
  | shannon (geo : BinaryRows.RowWitness) (l r lo hi : EntropyView)
  | positive (v : ProjectionView)
  | coarsen (geo : ConditioningWitness) (fine coarse : ProjectionView)
  | bridge (geo : BridgeWitness) (l r : ProjectionView) (right common : FlagEntropyView)
  | sum (l r : KLRowWitness)

namespace KLRowWitness

def terms : KLRowWitness → SparseRow
  | .shannon _ l r lo hi => l.terms ++ r.terms ++ scaledRow (-1) lo.terms ++ scaledRow (-1) hi.terms
  | .positive v => v.terms
  | .coarsen _ f c => f.terms ++ scaledRow (-1) c.terms
  | .bridge _ l r e u => r.terms ++ scaledRow (-1) l.terms ++ e.terms ++ scaledRow (-1) u.terms
  | .sum l r => l.terms ++ r.terms

def check (t : Array KLCoordinate) : KLRowWitness → Bool
  | .shannon b l r i u => l.check t && r.check t && i.check t && u.check t && b.checkFast && decide
      (b.w = l.raw ∧ b.z = r.raw ∧ b.i = i.raw ∧ b.u = u.raw ∧
        r.width = l.width ∧ i.width = l.width ∧ u.width = l.width)
  | .positive v => v.check t
  | .coarsen w f c => f.check t && c.check t && w.checkFast && decide (w.w = f.base ∧
      w.z = c.base ∧ w.v = f.output ∧ w.v ^^^ w.shift = c.output ∧ c.width = f.width)
  | .bridge b l r e u => l.check t && r.check t && e.check t && u.check t && b.checkFast && decide
      (b.left = l.base ∧ b.right = r.base ∧ b.v = l.output ∧ b.u = r.output ∧
        e.base.raw = r.base ∧ e.output = r.output ∧ u.base.raw = b.common ∧ u.output = r.output ∧
        r.width = l.width ∧ e.base.width = l.width ∧ u.base.width = l.width)
  | .sum l r => l.check t && r.check t

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem sound (w : KLRowWitness) (t : Array KLCoordinate) (hw : w.check t = true)
    (P : StdSimplex ℝ G) : 0 ≤ sparseValue w.terms (EntropyView.meaning t P) := by
  induction w with
  | shannon b l r i u =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨⟨hl,hr⟩,hi⟩,hu⟩,hbf⟩,wl,wr,wi,wu,sr,si,su⟩ := hw
    have hb := b.checkFast_sound hbf
    have H := b.sound hb (powerLaw l.width P) (entropy P)
    simp only [terms,sparseValue_append,sparseValue_scale,l.sound t hl,r.sound t hr,
      i.sound t hi,u.sound t hu,Int.cast_neg,Int.cast_one]
    rw [sr,si,su]
    rw [wl,wr,wi,wu] at H
    linarith
  | positive v =>
    rw [terms,v.sound t hw]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (StdSimplex.weights_nonneg _) (klProjection_nonneg _ _)
  | coarsen w f c =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hf,hc⟩,hvf⟩,ef,ec,ev,eo,ew⟩ := hw
    have hv := w.checkFast_sound hvf
    have H := (w.kl hv (powerLaw f.width P) P).1
    rw [ef,ec,eo,ev] at H
    simp only [terms,sparseValue_append,sparseValue_scale,f.sound t hf,c.sound t hc,
      Int.cast_neg,Int.cast_one]
    rw [ew]
    linarith
  | bridge w l r e u =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨⟨hl,hr⟩,he⟩,hu⟩,hbf⟩,bl,br,bv,bo,er,eo,ur,uo,sr,se,su⟩ := hw
    have hb := w.checkFast_sound hbf
    have H := w.kl hb (powerLaw l.width P) P
    rw [bl,br,bv,bo] at H
    simp only [terms,sparseValue_append,sparseValue_scale,l.sound t hl,r.sound t hr,e.sound t he,
      u.sound t hu,Int.cast_neg,Int.cast_one,er,eo,ur,uo]
    rw [sr,se,su]
    linarith
  | sum l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hw
    rw [terms,sparseValue_append]
    exact add_nonneg (il hl) (ir hr)

end KLRowWitness

structure CheckedKLRow where
  index : Nat
  factor : Nat
  proof : KLRowWitness

def CheckedKLRow.valid (v : CheckedKLRow) (t : Array KLCoordinate) (rows : Array SparseRow)
    (width : Nat) : Bool :=
  v.proof.check t && decide (0 < v.factor ∧ v.index < rows.size) &&
  let r := rows[v.index]?.getD []
  r.all (fun p => p.1 < width) && sameRow (scaledRow v.factor r) v.proof.terms

theorem CheckedKLRow.holds {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (v : CheckedKLRow) (t : Array KLCoordinate) {cols rows : Array SparseRow}
    (ht : isTranspose cols rows = true) (hv : v.valid t rows cols.size = true)
    (P : StdSimplex ℝ G) :
    0 ≤ evaluate cols (fun j => EntropyView.meaning t P j) v.index := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨check,hp,hi⟩,bounds,eqn⟩ := hv
  simp only [Array.getElem?_eq_getElem hi,Option.getD_some] at bounds eqn
  have H := row_nonnegative_of_match hp eqn _ (v.proof.sound t check P)
  rw [evaluate_sparse ht _ (⟨v.index,hi⟩ : Fin rows.size)]
  change 0 ≤ sparseValue rows[v.index] _
  convert H using 1
  unfold sparseValue
  congr 1
  apply List.map_congr_left
  intro p h
  have hlt : p.1 < cols.size := of_decide_eq_true (List.all_eq_true.mp bounds p h)
  simp [padded,hlt]

end MartonPFR.Certificate

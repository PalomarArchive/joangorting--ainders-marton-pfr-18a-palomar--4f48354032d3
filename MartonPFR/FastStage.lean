/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MartonPFR.AccTree
public import MartonPFR.KLCatalog
public import MartonPFR.SharedSource

open Convexity
open scoped Classical

@[expose] public section

namespace MartonPFR.Certificate

/-- Pure-GMP-Nat direct-stage checker for a KL contraction step. -/
def checkFastKL (dCoord dLib dCurve : Nat)
    (libTree : LookupTree KLSource) (curveTree : LookupTree KLCurvePoint)
    (cap result : KLCap) (w0 : Nat) (entries : List (Nat × Nat × Nat)) : Bool :=
  if 0 < w0 && 0 < cap.den && 0 < result.den then
    let target : SparseRow := [(0, result.den), (1, -(result.num : Int))]
    match AccTree.addRow dCoord w0 target .empty with
    | none => false
    | some t0 =>
      let rec go (t : AccTree) : List (Nat × Nat × Nat) → Bool
        | [] => t.allZero
        | (w, srcIdx, curveIdx) :: rest =>
          match libTree.get? dLib srcIdx, curveTree.get? dCurve curveIdx with
          | some s, some p =>
            match AccTree.addRow dCoord w (s.terms p cap) t with
            | some t1 => go t1 rest
            | none => false
          | _, _ => false
      go t0 entries
  else false

private theorem checkFastKL_go_sound {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (dCoord dLib dCurve : Nat) (libTree : LookupTree KLSource) (curveTree : LookupTree KLCurvePoint)
    (table : Array KLCoordinate) (cap : KLCap) (P : StdSimplex ℝ G)
    (hlib : libTree.allOk (fun s => s.check table) = true)
    (hcurveDen : curveTree.allOk (fun p => decide (0 < p.den)) = true)
    (hcapDen : 0 < cap.den)
    (hcap : UniversalKL cap.value)
    (hcurve : curveTree.allProp (fun p => KLCyclicLicense P (p.a / (p.den : ℝ)) (p.b / (p.den : ℝ))))
    (t : AccTree) (hw : AccTree.wf dCoord t) (entries : List (Nat × Nat × Nat))
    (hgo : checkFastKL.go dCoord dLib dCurve libTree curveTree cap t entries = true) :
    AccTree.eval (EntropyView.meaning table P) dCoord 0 t ≤ 0 := by
  induction entries generalizing t with
  | nil =>
    have hz : t.allZero = true := hgo
    exact le_of_eq (AccTree.eval_allZero _ dCoord 0 t hz)
  | cons e rest ih =>
    rcases e with ⟨w, srcIdx, curveIdx⟩
    simp only [checkFastKL.go] at hgo
    cases hs : libTree.get? dLib srcIdx with
    | none => simp [hs] at hgo
    | some s =>
      cases hp : curveTree.get? dCurve curveIdx with
      | none => simp [hs, hp] at hgo
      | some p =>
        simp only [hs, hp] at hgo
        cases ha : AccTree.addRow dCoord w (s.terms p cap) t with
        | none => simp [ha] at hgo
        | some t1 =>
          simp only [ha] at hgo
          obtain ⟨hw1, he1⟩ := AccTree.addRow_sound (EntropyView.meaning table P) dCoord w _ t t1 hw ha
          have h1 := ih t1 hw1 hgo
          have hsOk : s.check table = true := LookupTree.get?_ok hlib hs
          have hpDen : 0 < p.den := of_decide_eq_true (LookupTree.get?_ok hcurveDen hp)
          have hpLic := LookupTree.get?_prop hcurve hp
          have hterm : 0 ≤ sparseValue (s.terms p cap) (EntropyView.meaning table P) :=
            s.sound table hsOk P p cap hpDen hcapDen hpLic hcap
          have hmul : 0 ≤ (w : ℝ) * sparseValue (s.terms p cap) (EntropyView.meaning table P) :=
            mul_nonneg (Nat.cast_nonneg w) hterm
          linarith

theorem checkFastKL_sound {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (dCoord dLib dCurve : Nat) (libTree : LookupTree KLSource) (curveTree : LookupTree KLCurvePoint)
    (table : Array KLCoordinate) (cap result : KLCap) (w0 : Nat) (entries : List (Nat × Nat × Nat))
    (obj : table[0]? = some .objective) (dist : table[1]? = some .distance)
    (hlib : libTree.allOk (fun s => s.check table) = true)
    (hcurveDen : curveTree.allOk (fun p => decide (0 < p.den)) = true)
    (hchk : checkFastKL dCoord dLib dCurve libTree curveTree cap result w0 entries = true)
    (P : StdSimplex ℝ G)
    (hcap : UniversalKL cap.value)
    (hcurve : curveTree.allProp (fun p => KLCyclicLicense P (p.a / (p.den : ℝ)) (p.b / (p.den : ℝ)))) :
    MartonPFR.optimum P ≤ result.value * ruzsaDistance P P := by
  unfold checkFastKL at hchk
  split at hchk
  · rename_i hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
    obtain ⟨⟨hw0, hcapDen⟩, hresDen⟩ := hpos
    cases ht0 : AccTree.addRow dCoord w0 [(0, (result.den : Int)), (1, -(result.num : Int))] .empty with
    | none => simp [ht0] at hchk
    | some t0 =>
      simp only [ht0] at hchk
      obtain ⟨hw0t, he0⟩ := AccTree.addRow_sound (EntropyView.meaning table P) dCoord w0 _ .empty t0 (AccTree.wf_empty dCoord) ht0
      have hle := checkFastKL_go_sound dCoord dLib dCurve libTree curveTree table cap P
        hlib hcurveDen hcapDen hcap hcurve t0 hw0t entries hchk
      have hemp : AccTree.eval (EntropyView.meaning table P) dCoord 0 .empty = 0 := by
        cases dCoord <;> rfl
      rw [he0, hemp, zero_add] at hle
      have hnonpos : sparseValue [(0, (result.den : Int)), (1, -(result.num : Int))]
          (EntropyView.meaning table P) ≤ 0 :=
        nonpos_of_mul_nonpos_right hle (by exact_mod_cast hw0)
      simp [sparseValue, EntropyView.meaning, obj, dist, KLCoordinate.value] at hnonpos
      have denpos : (0 : ℝ) < result.den := by exact_mod_cast hresDen
      rw [KLCap.value, div_mul_eq_mul_div, le_div_iff₀ denpos]
      linarith
  · exact Bool.noConfusion hchk

/-- Pure-GMP-Nat direct-stage checker for an inner cyclic-envelope (`klbranch`) identity. -/
def checkFastInner (dCoord dOrd dSh dCurve : Nat)
    (ordTree : LookupTree OrdinarySource) (shTree : LookupTree SharedSource)
    (curveTree : LookupTree KLCurvePoint)
    (diag gen : KLCap) (target : SparseRow) (w0 : Nat)
    (entries : List (Nat × Bool × Nat × Nat)) : Bool :=
  if 0 < w0 && 0 < diag.den && 0 < gen.den then
    match AccTree.addRow dCoord w0 target .empty with
    | none => false
    | some t0 =>
      let rec go (t : AccTree) : List (Nat × Bool × Nat × Nat) → Bool
        | [] => t.allZero
        | (w, isShared, srcIdx, curveIdx) :: rest =>
          match curveTree.get? dCurve curveIdx with
          | none => false
          | some p =>
            let rOpt :=
              if isShared then
                (shTree.get? dSh srcIdx).map (fun s => s.terms p)
              else
                (ordTree.get? dOrd srcIdx).map (fun s => s.terms p diag gen)
            match rOpt with
            | none => false
            | some r =>
              match AccTree.addRow dCoord w r t with
              | some t1 => go t1 rest
              | none => false
      go t0 entries
  else false

private theorem checkFastInner_go_sound {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (dCoord dOrd dSh dCurve : Nat)
    (ordTree : LookupTree OrdinarySource) (shTree : LookupTree SharedSource)
    (curveTree : LookupTree KLCurvePoint)
    (o : Array OrdinaryColumn) (tCol : Array SharedColumn)
    (diag gen : KLCap) (pts : Array KLCurvePoint)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c = F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (ov : OrdinaryValues (homogeneous w F) τ o x)
    (sv : SharedValues w F τ tCol x)
    (cl : ClusterValues w F τ tCol x)
    (obj : x 0 = minimumCost τ - 2 * meanCost τ w F)
    (lic : DiagramLicenses τ diag.value gen.value pts)
    (hdiagDen : 0 < diag.den) (hgenDen : 0 < gen.den)
    (hord : ordTree.allOk (fun s => s.check o) = true)
    (hsh : shTree.allOk (fun s => s.check o tCol) = true)
    (hcurve : curveTree.allProp (fun p => ∃ j : Fin pts.size, pts[j] = p ∧ 0 < p.den))
    (acc : AccTree) (hw : AccTree.wf dCoord acc)
    (entries : List (Nat × Bool × Nat × Nat))
    (hgo : checkFastInner.go dCoord dOrd dSh dCurve ordTree shTree curveTree diag gen acc entries = true) :
    AccTree.eval x dCoord 0 acc ≤ 0 := by
  induction entries generalizing acc with
  | nil =>
    exact le_of_eq (AccTree.eval_allZero x dCoord 0 acc hgo)
  | cons e rest ih =>
    rcases e with ⟨wt, isSh, srcIdx, curveIdx⟩
    simp only [checkFastInner.go] at hgo
    cases hp : curveTree.get? dCurve curveIdx with
    | none => simp [hp] at hgo
    | some p =>
      simp only [hp] at hgo
      obtain ⟨j, hjEq, hpDen⟩ := LookupTree.get?_prop hcurve hp
      cases isSh with
      | true =>
        simp only [ite_true] at hgo
        cases hs : shTree.get? dSh srcIdx with
        | none => simp [hs] at hgo
        | some s =>
          simp only [hs, Option.map_some] at hgo
          cases ha2 : AccTree.addRow dCoord wt (s.terms p) acc with
          | none => simp [ha2] at hgo
          | some acc1 =>
            simp only [ha2] at hgo
            obtain ⟨hw1, he1⟩ := AccTree.addRow_sound x dCoord wt _ acc acc1 hw ha2
            have h1 := ih acc1 hw1 hgo
            have hsOk := LookupTree.get?_ok hsh hs
            have hterm : 0 ≤ sparseValue (s.terms p) x := by
              rw [← hjEq]
              exact s.sound hsOk w F sym τ ha ov sv cl obj lic j (hjEq ▸ hpDen)
            have hmul := mul_nonneg (Nat.cast_nonneg wt) hterm
            linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hgo
        cases hs : ordTree.get? dOrd srcIdx with
        | none => simp [hs] at hgo
        | some s =>
          simp only [hs, Option.map_some] at hgo
          cases ha2 : AccTree.addRow dCoord wt (s.terms p diag gen) acc with
          | none => simp [ha2] at hgo
          | some acc1 =>
            simp only [ha2] at hgo
            obtain ⟨hw1, he1⟩ := AccTree.addRow_sound x dCoord wt _ acc acc1 hw ha2
            have h1 := ih acc1 hw1 hgo
            have hsOk := LookupTree.get?_ok hord hs
            have hterm : 0 ≤ sparseValue (s.terms p diag gen) x := by
              rw [← hjEq]
              exact s.sound hsOk (homogeneous w F) τ ha ov
                (by rwa [homogeneous_baseline]) diag gen hdiagDen hgenDen lic j (hjEq ▸ hpDen)
            have hmul := mul_nonneg (Nat.cast_nonneg wt) hterm
            linarith

theorem checkFastInner_sound {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (dCoord dOrd dSh dCurve : Nat)
    (ordTree : LookupTree OrdinarySource) (shTree : LookupTree SharedSource)
    (curveTree : LookupTree KLCurvePoint)
    (o : Array OrdinaryColumn) (tCol : Array SharedColumn)
    (diag gen : KLCap) (pts : Array KLCurvePoint)
    (target : SparseRow) (w0 : Nat) (entries : List (Nat × Bool × Nat × Nat))
    (hord : ordTree.allOk (fun s => s.check o) = true)
    (hsh : shTree.allOk (fun s => s.check o tCol) = true)
    (hcurve : curveTree.allProp (fun p => ∃ j : Fin pts.size, pts[j] = p ∧ 0 < p.den))
    (hchk : checkFastInner dCoord dOrd dSh dCurve ordTree shTree curveTree diag gen target w0 entries = true)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c = F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (ov : OrdinaryValues (homogeneous w F) τ o x)
    (sv : SharedValues w F τ tCol x)
    (cl : ClusterValues w F τ tCol x)
    (obj : x 0 = minimumCost τ - 2 * meanCost τ w F)
    (lic : DiagramLicenses τ diag.value gen.value pts) :
    sparseValue target x ≤ 0 := by
  unfold checkFastInner at hchk
  split at hchk
  · rename_i hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
    obtain ⟨⟨hw0, hdiagDen⟩, hgenDen⟩ := hpos
    cases ht0 : AccTree.addRow dCoord w0 target .empty with
    | none => simp [ht0] at hchk
    | some t0 =>
      simp only [ht0] at hchk
      obtain ⟨hw0t, he0⟩ := AccTree.addRow_sound x dCoord w0 target .empty t0 (AccTree.wf_empty dCoord) ht0
      have hle := checkFastInner_go_sound dCoord dOrd dSh dCurve ordTree shTree curveTree
        o tCol diag gen pts w F sym τ ha ov sv cl obj lic hdiagDen hgenDen hord hsh hcurve
        t0 hw0t entries hchk
      have hemp : AccTree.eval x dCoord 0 .empty = 0 := by
        cases dCoord <;> rfl
      rw [he0, hemp, zero_add] at hle
      exact nonpos_of_mul_nonpos_right hle (by exact_mod_cast hw0)
  · exact Bool.noConfusion hchk

end MartonPFR.Certificate

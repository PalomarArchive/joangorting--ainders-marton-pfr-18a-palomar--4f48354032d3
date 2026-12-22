module

public import MartonPFR.SharedPotential
public import MartonPFR.OrdinaryLibrary


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows
noncomputable section

structure ClusterValues {G : Type} [Fintype G] [AddCommGroup G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ)
    (t : Array SharedColumn) (x : Nat → ℝ) : Prop where
  lower {j k} : t[j]?=some (.cluster #[18,1]) → t[k]?=some (.cluster #[18,8,4]) →
    0 ≤ x 2 + x j - x k
  upper {j k} : t[j]?=some (.cluster #[18,1]) → t[k]?=some (.cluster #[18,8,4]) →
    0 ≤ x 2 + x k - x j - (sharedSample τ 2 w F).center #[4,2]

inductive SharedSource where
 | rule (copies : Nat) (w : AdmissibleRowWitness SharedEntropy SharedFlagEntropy SharedPotential)
 | drop (copies : Nat) (h : SharedEntropy) (g : OrdinaryEntropy)
 | cluster (upper : Bool) (first second : Nat) (h : SharedEntropy)

def SharedSource.check (s : SharedSource) (o : Array OrdinaryColumn) (t : Array SharedColumn) : Bool :=
  match s with
  | .rule n w => w.check (sharedSyntax o t n)
  | .drop n h g => h.check o t n && g.check o n 0 && decide (h.raw=evenRows g.raw)
  | .cluster _ j k h => h.check o t 2 && decide (h.raw=#[4,2] ∧ t[j]?=some (.cluster #[18,1]) ∧ t[k]?=some (.cluster #[18,8,4]))

def SharedSource.terms (s : SharedSource) (p : KLCurvePoint) : SparseRow :=
  match s with
  | .rule n w => w.terms (sharedSyntax #[] #[] n) p
  | .drop _ h g => h.terms ++ scaledRow (-1) g.terms
  | .cluster false j k _ => [(2,1),(j,1),(k,-1)]
  | .cluster true j k h => [(2,1),(k,1),(j,-1)] ++ scaledRow (-1) h.terms

theorem shared_terms_table (n : Nat) (t : Array SharedColumn) (o : Array OrdinaryColumn) (p : KLCurvePoint)
    (w : AdmissibleRowWitness SharedEntropy SharedFlagEntropy SharedPotential) :
    w.terms (sharedSyntax #[] #[] n) p = w.terms (sharedSyntax o t n) p := by
  induction w with
  | add l r il ir => exact congrArg₂ List.append il ir
  | _ => rfl

theorem SharedSource.sound {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (s : SharedSource) {o : Array OrdinaryColumn} {t : Array SharedColumn} (ok : s.check o t = true)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (sym : ∀ c, translate (F c) c=F c)
    (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) {x : Nat → ℝ}
    (ov : OrdinaryValues (homogeneous w F) τ o x) (sv : SharedValues w F τ t x) (cl : ClusterValues w F τ t x)
    (obj : x 0=minimumCost τ-2*meanCost τ w F) {d g : ℝ} {pts : Array KLCurvePoint}
    (lic : DiagramLicenses τ d g pts) (j : Fin pts.size) (hp : 0 < pts[j].den) :
    0 ≤ sparseValue (s.terms pts[j]) x := by
  cases s with
  | rule n u =>
    rw [terms,shared_terms_table n t o]
    exact u.sound _ τ ha _ x (sharedModels o t n w F τ sym ha ov sv) _ hp obj (lic.cyclic j) ok
  | drop n h g =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hh,hg⟩,e⟩ := ok
    rw [terms,sparseValue_append,sparseValue_scale,h.sound w F τ hh sym ov sv,g.sound hg (homogeneous w F) τ ov,
      homogeneous_center,shared_center,e]
    simp only [evenRows,Array.size_map,Int.cast_neg,Int.cast_one,neg_one_mul]
    have D := shared_drop (n := n) w F g.raw
    unfold evenRows at D
    linarith only [D]
  | cluster upper k l h =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨hh,he,hk,hl⟩ := ok
    cases upper with
    | false =>
      simp [terms,sparseValue]
      linarith [cl.lower hk hl]
    | true =>
      rw [terms,sparseValue_append,sparseValue_scale,h.sound w F τ hh sym ov sv,he]
      simp [sparseValue]
      linarith [cl.upper hk hl]

end
end MartonPFR.Certificate

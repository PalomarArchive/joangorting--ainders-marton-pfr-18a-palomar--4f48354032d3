module

public import MartonPFR.BinaryCyclic
public import MartonPFR.KLRowWitness


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section

open BinaryRows
variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

def KLCyclicLicense (P : StdSimplex ℝ G) (a b : ℝ) : Prop :=
  ∀ (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G),
    optimum P ≤ 2 * meanCost (klPenalty P) w F + a*cyclicX w F + b*cyclicS w F

omit [Module (ZMod 2) G] in
theorem klPenalty_flag {n : Nat} (P : StdSimplex ℝ G) (X : StdSimplex ℝ (Fin n → G)) (w : Array Nat) (v : Nat) :
    2 * flagCost (klPenalty P) X w v =
      2 * flagCost (klProjection P) X w v + flagCost entropy X w v - entropy P := by
  let L := flagTable X w v
  have H (F : StdSimplex ℝ G) : 2*klPenalty P F = 2*klProjection P F + entropy F - entropy P := by
    unfold klPenalty
    ring
  unfold flagCost posteriorCost
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (2:ℝ),H,mul_sub,mul_add,mul_left_comm _ (2:ℝ),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    StdSimplex.total_of_fintype,one_mul]

theorem flag_entropy_same_base {n : Nat} (X : StdSimplex ℝ (Fin n → G)) (w z : Array Nat) (v : Nat)
    {fw bw : Array (List Nat)} (hf : reconstructs w z fw) (hb : reconstructs z w bw) :
    flagCost entropy X w v = flagCost entropy X z v := by
  let u : ConditioningWitness := ⟨w,z,v,0,fw,[]⟩
  let t : ConditioningWitness := ⟨z,w,v,0,bw,[]⟩
  let ref : StdSimplex ℝ G := StdSimplex.single 0
  have ⟨h₁,h₂⟩ := u.kl ⟨hf,rfl⟩ X ref
  have ⟨h₃,h₄⟩ := t.kl ⟨hb,rfl⟩ X ref
  simp only [u,t,Nat.xor_zero] at *
  linarith

namespace Certificate
structure KLCyclicWitness where
  a : Nat
  b : Nat
  den : Nat
  first : FlagEntropyView
  second : FlagEntropyView
  axis : FlagEntropyView
  fine : FlagEntropyView
  projection : ProjectionView
  forward : Array (List Nat)
  backward : Array (List Nat)

namespace KLCyclicWitness

def check (w : KLCyclicWitness) (t : Array KLCoordinate) : Bool :=
  w.first.check t && w.second.check t && w.axis.check t && w.fine.check t && w.projection.check t && decide
    (0 < w.den ∧ t[0]? = some .objective ∧
     w.second.base.raw = w.first.base.raw ∧ w.axis.base.raw = w.first.base.raw ∧
     w.second.output = w.axis.output ^^^ w.first.output ∧ w.fine.output = w.first.output ∧
     w.projection.base = w.fine.base.raw ∧ w.projection.output = w.first.output ∧
     w.second.base.width = w.first.base.width ∧ w.axis.base.width = w.first.base.width ∧
     w.fine.base.width = w.first.base.width ∧ w.projection.width = w.first.base.width ∧
     true) && reconstructsFast (w.first.base.raw.push w.axis.output) w.fine.base.raw w.forward &&
     reconstructsFast w.fine.base.raw (w.first.base.raw.push w.axis.output) w.backward

def terms (w : KLCyclicWitness) : SparseRow :=
  let sides := w.first.terms ++ w.second.terms
  scaledRow w.a (sides ++ scaledRow (-1) w.axis.terms ++ scaledRow (-1) w.fine.terms) ++
  scaledRow w.b (sides ++ scaledRow (-2) w.fine.terms) ++
  scaledRow w.den (scaledRow 2 w.projection.terms ++ w.fine.terms ++ [(0,-1)])

theorem sound (w : KLCyclicWitness) (table : Array KLCoordinate) (hw : w.check table = true)
    (P : StdSimplex ℝ G) (license : KLCyclicLicense P (w.a / (w.den : ℝ)) (w.b / (w.den : ℝ))) :
    0 ≤ sparseValue w.terms (EntropyView.meaning table P) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hF⟩,hJ⟩,hd,hobj,bA,cA,oB,oF,bJ,oJ,sB,sC,sF,sJ,_⟩,fwf⟩,bwf⟩ := hw
  have fw := reconstructsFast_sound fwf
  have bw := reconstructsFast_sound bwf
  let X := powerLaw w.first.base.width P
  let k := w.first.base.raw
  let s := w.axis.output
  let v := w.first.output
  have H := cyclic_binary_fibres (klPenalty P) (optimum P) _ _ license X k s v
  dsimp only at H
  have he := flag_entropy_same_base X (k.push s) w.fine.base.raw v fw bw
  have hj : flagCost (klProjection P) X (k.push s) v = flagCost (klProjection P) X w.fine.base.raw v :=
    flagCost_kl_basis (s := []) (t := []) fw bw (by simp [combine]) (by simp [combine]) X P
  rw [klPenalty_flag,hj,he] at H
  have pos : 0 < (w.den:ℝ) := by exact_mod_cast hd
  have H' := mul_le_mul_of_nonneg_left H pos.le
  have lin (q y : ℝ) : (w.den:ℝ) * (q / w.den * y) = q*y := by field_simp
  simp only [mul_add,lin] at H'
  have one : sparseValue [(0,-1)] (EntropyView.meaning table P) = - optimum P := by
    simp [sparseValue,EntropyView.meaning,hobj,KLCoordinate.value]
  simp only [terms,sparseValue_append,sparseValue_scale,w.first.sound table hA,w.second.sound table hB,
    w.axis.sound table hC,w.fine.sound table hF,w.projection.sound table hJ,one,Int.cast_natCast,
    Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  rw [sB,sC,sF,sJ,bA,cA,oB,oF,bJ,oJ]
  dsimp only [X,k,s,v] at H'
  linarith only [H']

end KLCyclicWitness
end Certificate
end
end MartonPFR

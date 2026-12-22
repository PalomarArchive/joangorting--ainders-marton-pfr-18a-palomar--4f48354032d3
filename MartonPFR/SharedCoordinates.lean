module

public import MartonPFR.SharedCodes
public import MartonPFR.AdmissibleRowWitness
public import MartonPFR.FastCodeCheck


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows
noncomputable section

inductive SharedColumn where
  | entropy (copies : Nat) (basis : Array Nat)
  | potential (copies : Nat) (basis : Array Nat) (output : Nat)
  | cluster (basis : Array Nat)
  | other
  deriving DecidableEq, Inhabited

structure SharedValues {G : Type} [Fintype G] [AddCommGroup G]
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ)
    (t : Array SharedColumn) (x : Nat → ℝ) : Prop where
  first : x 1 = cyclicX w F
  second : x 2 = cyclicS w F / 2
  entropy {j n b} : t[j]? = some (.entropy n b) → x j = (sharedSample τ n w F).center b
  potential {j n b v} : t[j]? = some (.potential n b v) → x j = (sharedSample τ n w F).pot τ b v

structure SharedBasis where
  raw : Array Nat
  mask : Nat
  code : CodeWitness

def SharedBasis.check (b : SharedBasis) (n m : Nat) : Bool := b.code.checkFast && decide
  (b.code.keepsLabel ∧ b.code.width=n+1 ∧ b.code.positions.size=m+1 ∧
   shearRows n b.mask b.raw=b.code.raw ∧ b.raw.size=b.code.canonical.size)

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
variable (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ)

theorem SharedBasis.sound {n m : Nat} (b : SharedBasis) (h : b.check n m = true)
    (sym : ∀ c, translate (F c) c=F c) :
    (sharedSample τ n w F).center b.raw = (sharedSample τ m w F).center b.code.canonical := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hdf,hl,hn,hm,he,hs⟩ := h
  have hd := b.code.checkFast_sound hdf
  rw [shared_center,shared_center,hs,shared_code w F b.code hd hl hn hm he sym]

inductive SharedEntropy where
  | empty
  | single (b : SharedBasis)
  | column (index copies : Nat) (b : SharedBasis)
  | label (raw : Array Nat) (projected : OrdinaryEntropy) (forward backward : Array (List Nat))

namespace SharedEntropy

def raw : SharedEntropy → Array Nat
  | .empty => #[]
  | .single b | .column _ _ b => b.raw
  | .label a .. => a

def terms : SharedEntropy → SparseRow
  | .empty => []
  | .single _ => [(2,1)]
  | .column j .. => [(j,1)]
  | .label _ p .. => [(2,2),(1,-1)] ++ p.terms

def check (ordinary : Array OrdinaryColumn) (table : Array SharedColumn) (n : Nat) : SharedEntropy → Bool
  | .empty => true
  | .single b => b.check n 1 && decide (b.code.canonical=#[2])
  | .column j m b => b.check n m && decide (table[j]?=some (.entropy m b.code.canonical))
  | .label a p fw bw => p.check ordinary n 0 && reconstructsFast a ((evenRows p.raw).push 1) fw && reconstructsFast ((evenRows p.raw).push 1) a bw && decide (a.size=p.raw.size+1)

theorem sound (v : SharedEntropy) {o : Array OrdinaryColumn} {t : Array SharedColumn} {n : Nat}
    (h : v.check o t n=true) (sym : ∀ c, translate (F c) c=F c) {x : Nat → ℝ}
    (ov : OrdinaryValues (homogeneous w F) τ o x) (sv : SharedValues w F τ t x) :
    sparseValue v.terms x = (sharedSample τ n w F).center v.raw := by
  cases v with
  | empty => simp [terms,sparseValue,raw,shared_center,empty_observation]
  | single b =>
    obtain ⟨hb,he⟩ : b.check n 1=true ∧ b.code.canonical=#[2] := by simpa [check] using h
    have H := b.sound w F τ hb sym
    rw [he] at H
    have K := shared_unit w F (0 : Fin 1) sym τ
    change (sharedSample τ 1 w F).center #[2] = _ at K
    simp [terms,raw,sparseValue,sv.second,H,K]
  | column j m b =>
    obtain ⟨hb,he⟩ : b.check n m=true ∧ t[j]?=some (.entropy m b.code.canonical) := by simpa [check] using h
    simp [terms,raw,sparseValue,sv.entropy he,b.sound w F τ hb sym]
  | label a p fw bw =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,hff⟩,hbf⟩,sz⟩ := h
    have hf := reconstructsFast_sound hff
    have hb := reconstructsFast_sound hbf
    rw [terms,sparseValue_append,p.sound hp (homogeneous w F) τ ov,homogeneous_center,raw,shared_center,
      entropyOf_basis _ hf hb,shared_label_entropy,sz]
    simp only [sparseValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_ofNat,Int.cast_neg,
      Int.cast_one,add_zero,sv.first,sv.second,Nat.cast_add,Nat.cast_one]
    unfold cyclicX cyclicS
    ring

end SharedEntropy
end
end MartonPFR.Certificate

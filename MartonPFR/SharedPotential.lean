module

public import MartonPFR.SharedCoordinates


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows
noncomputable section

structure SharedFlagEntropy where
  base : SharedEntropy
  top : SharedEntropy
  output : Nat
  forward : Array (List Nat)
  backward : Array (List Nat)

def SharedFlagEntropy.terms (u : SharedFlagEntropy) := u.top.terms ++ scaledRow (-1) u.base.terms

def SharedFlagEntropy.check (u : SharedFlagEntropy) (o : Array OrdinaryColumn) (t : Array SharedColumn) (n : Nat) : Bool :=
  u.base.check o t n && u.top.check o t n &&
  reconstructsFast (u.base.raw.push u.output) u.top.raw u.forward &&
  reconstructsFast u.top.raw (u.base.raw.push u.output) u.backward && decide (u.top.raw.size=u.base.raw.size+1)

inductive SharedPotential where
  | column (index copies : Nat) (raw : Array Nat) (output mask : Nat) (code : FlagWitness)
  | label (raw : Array Nat) (output : Nat) (projected : OrdinaryPotential)
      (forward backward : Array (List Nat)) (left right : List Nat)

namespace SharedPotential

def base : SharedPotential → Array Nat
  | .column _ _ a .. | .label a .. => a

def output : SharedPotential → Nat
  | .column _ _ _ v .. | .label _ v .. => v

def terms : SharedPotential → SparseRow
  | .column j .. => [(j,1)]
  | .label _ _ p .. => p.terms

def check (o : Array OrdinaryColumn) (t : Array SharedColumn) (n : Nat) : SharedPotential → Bool
  | .column j m a v mask d => d.checkFast && decide (d.toCodeWitness.keepsLabel ∧ d.width=n+1 ∧ d.positions.size=m+1 ∧
      shearRows n mask a=d.raw ∧ shearMask n mask v=d.sourceOutput ∧ t[j]?=some (.potential m d.canonical d.output))
  | .label a v p fw bw l r => p.check o n 0 && reconstructsFast a ((evenRows p.base).push 1) fw && reconstructsFast ((evenRows p.base).push 1) a bw && decide (
      combine a l = v ^^^ (2*p.output) ∧ combine ((evenRows p.base).push 1) r = (2*p.output) ^^^ v)

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
variable (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ)

theorem sound (v : SharedPotential) {o : Array OrdinaryColumn} {t : Array SharedColumn} {n : Nat}
    (h : v.check o t n=true) (sym : ∀ c, translate (F c) c=F c) {x : Nat → ℝ} (ha : Admissible τ)
    (ov : OrdinaryValues (homogeneous w F) τ o x) (sv : SharedValues w F τ t x) :
    sparseValue v.terms x = (sharedSample τ n w F).pot τ v.base v.output := by
  cases v with
  | column j m a u mask d =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hdf,hl,hn,hm,he,hu,ht⟩ := h
    have hd := d.checkFast_sound hdf
    simp only [terms,sparseValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,one_mul,
      add_zero,base,output,sv.potential ht,shared_pot]
    rw [shared_flag_code w F d hd hl hn hm he hu sym τ ha]
  | label a u p fw bw l r =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,hff⟩,hbf⟩,hl,hr⟩ := h
    have hf := reconstructsFast_sound hff
    have hb := reconstructsFast_sound hbf
    rw [terms,p.sound hp (homogeneous w F) τ ha ov,homogeneous_pot,base,output,shared_pot,
      flagCost_basis hf hb hl hr _ ha,shared_label_cost]

end SharedPotential

def sharedSyntax (o : Array OrdinaryColumn) (t : Array SharedColumn) (n : Nat) :
    ObservationSyntax SharedEntropy SharedFlagEntropy SharedPotential where
  basis := SharedEntropy.raw
  eTerms := SharedEntropy.terms
  eCheck := SharedEntropy.check o t n
  fBase := fun u => u.base.raw
  fOut := SharedFlagEntropy.output
  fTerms := SharedFlagEntropy.terms
  fCheck := fun u => u.check o t n
  vBase := SharedPotential.base
  vOut := SharedPotential.output
  vTerms := SharedPotential.terms
  vCheck := SharedPotential.check o t n

theorem sharedModels {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (o : Array OrdinaryColumn) (t : Array SharedColumn) (n : Nat)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ)
    (sym : ∀ c, translate (F c) c=F c) {x : Nat → ℝ} (ha : Admissible τ)
    (ov : OrdinaryValues (homogeneous w F) τ o x) (sv : SharedValues w F τ t x) :
    (sharedSyntax o t n).Models (sharedSample τ n w F) τ x := by
  constructor
  · exact fun v h => v.sound w F τ h sym ov sv
  · intro u h
    change u.check o t n = true at h
    simp only [SharedFlagEntropy.check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hb,ht⟩,fwf⟩,bwf⟩,sz⟩ := h
    have fw := reconstructsFast_sound fwf
    have bw := reconstructsFast_sound bwf
    change sparseValue u.terms x = _
    rw [SharedFlagEntropy.terms,sparseValue_append,sparseValue_scale,u.top.sound w F τ ht sym ov sv,
      u.base.sound w F τ hb sym ov sv]
    change _ = (sharedSample τ n w F).ent u.base.raw u.output
    rw [DiagramSample.flag_center _ fw bw sz]
    push_cast
    ring
  · exact fun v h => v.sound w F τ h sym ha ov sv

end
end MartonPFR.Certificate

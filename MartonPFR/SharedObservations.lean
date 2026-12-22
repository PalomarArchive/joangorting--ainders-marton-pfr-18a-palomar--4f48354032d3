module

public import MartonPFR.OrdinaryCoordinates
public import MartonPFR.ConditionalCopies


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section
open BinaryRows

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def homogeneous (w : StdSimplex ℝ I) (F : I → StdSimplex ℝ G) : SourceFamily I G := ⟨w,F,F⟩

omit [AddCommGroup G] in
theorem average_worlds (s : SourceFamily I G) (f : I → ℝ) :
    average s.worlds (fun i => f i.1) = average s.weights f := by
  have B : fairBit.weights true + fairBit.weights false = 1 := by
    simpa only [Fintype.sum_bool] using fairBit.total_of_fintype
  simp [average,SourceFamily.worlds,independent,Fintype.sum_prod_type,mul_right_comm _ _ (f _),← Finset.mul_sum,B]

omit [AddCommGroup G] in
theorem homogeneous_input (w : StdSimplex ℝ I) (F : I → StdSimplex ℝ G) (c : Nat) (i : I × Bool) (k : Nat) :
    (homogeneous w F).input c i k = F i.1 := by simp [SourceFamily.input,homogeneous]

omit [AddCommGroup G] in
theorem homogeneous_baseline (w : StdSimplex ℝ I) (F : I → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ) :
    (homogeneous w F).baseline τ = meanCost τ w F := by
  simp only [SourceFamily.baseline,homogeneous_input]
  exact average_worlds (homogeneous w F) (fun i => τ (F i))

theorem homogeneous_center (w : StdSimplex ℝ I) (F : I → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ)
    (n color : Nat) (b : Array Nat) :
    ((homogeneous w F).sample τ n color).center b =
      average w (fun i => entropyOf (powerLaw n (F i)) b) - b.size*meanCost entropy w F := by
  simp only [DiagramSample.center,SourceFamily.sample,homogeneous_input,homogeneous_baseline]
  exact congrArg (fun z => z-b.size*meanCost entropy w F) (average_worlds (homogeneous w F)
    (fun i => entropyOf (powerLaw n (F i)) b))

theorem homogeneous_pot (w : StdSimplex ℝ I) (F : I → StdSimplex ℝ G) (τ : StdSimplex ℝ G → ℝ)
    (n color : Nat) (b : Array Nat) (v : Nat) :
    ((homogeneous w F).sample τ n color).pot τ b v =
      average w (fun i => flagCost (potential τ) (powerLaw n (F i)) b v) -
        (2*meanCost τ w F+meanCost entropy w F) := by
  simp only [DiagramSample.pot,SourceFamily.sample,homogeneous_input,homogeneous_baseline]
  exact congrArg (fun z => z-(2*meanCost τ w F+meanCost entropy w F)) (average_worlds (homogeneous w F)
    (fun i => flagCost (potential τ) (powerLaw n (F i)) b v))

def sharedTuple (n : Nat) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) : StdSimplex ℝ (Fin (n+1) → G) :=
  (sharedCopies n w F).map (Fin.consEquiv (fun _ : Fin (n+1) => G))

def sharedSample (τ : StdSimplex ℝ G → ℝ) (n : Nat) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) :
    DiagramSample Unit G (n+1) where
  weight := StdSimplex.single ()
  law _ := sharedTuple n w F
  entropyBase := meanCost entropy w F
  penaltyBase := 2*meanCost τ w F

theorem shared_center (τ : StdSimplex ℝ G → ℝ) (n : Nat) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (b : Array Nat) :
    (sharedSample τ n w F).center b = entropyOf (sharedTuple n w F) b - b.size*meanCost entropy w F := by
  simp [DiagramSample.center,sharedSample,average_const]

theorem shared_pot (τ : StdSimplex ℝ G → ℝ) (n : Nat) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (b : Array Nat) (v : Nat) :
    (sharedSample τ n w F).pot τ b v = flagCost (potential τ) (sharedTuple n w F) b v -
      (2*meanCost τ w F+meanCost entropy w F) := by
  simp [DiagramSample.pot,sharedSample,average_const]

namespace BinaryRows

omit [Fintype G] in
theorem scalar_cons {n : Nat} (v : Nat) (c : G) (x : Fin n → G) :
    scalar v (Fin.cons c x) = (if v.testBit 0 then c else 0) + scalar (v >>> 1) x := by
  unfold scalar
  rw [Fin.sum_univ_succ]
  simp [Nat.testBit_shiftRight,Nat.add_comm]

def toggle : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, mask, v => (mask.testBit 0 && v.testBit 0) ^^ toggle n (mask >>> 1) (v >>> 1)

def shearMask (n mask v : Nat) : Nat := if toggle n mask (v >>> 1) then v ^^^ 1 else v

variable [Module (ZMod 2) G]

omit [Fintype G] in
theorem scalar_flip_inputs {n : Nat} (v mask : Nat) (c : G) (x : Fin n → G) :
    scalar v (fun j => if mask.testBit j then x j+c else x j) =
      scalar v x + (if toggle n mask v then c else 0) := by
  induction n generalizing v mask with
  | zero => simp [scalar,toggle]
  | succ n ih =>
    let tail := Fin.tail x
    have H := ih (v >>> 1) (mask >>> 1) tail
    have step {u : Nat} (y : Fin (n+1) → G) :
        scalar u y = (if u.testBit 0 then y 0 else 0)+scalar (u >>> 1) (Fin.tail y) := by
      conv_lhs => rw [← Fin.cons_self_tail y]
      exact scalar_cons _ _ _
    rw [step,step (u := v) x]
    have T : Fin.tail (fun j : Fin (n+1) => if mask.testBit j then x j+c else x j) =
        (fun j : Fin n => if (mask >>> 1).testBit j then tail j+c else tail j) := by
      funext j
      simp [Fin.tail,tail,Nat.testBit_shiftRight,Nat.add_comm]
    rw [T,H]
    change (if v.testBit 0 then (if mask.testBit 0 then x 0+c else x 0) else 0) +
      (scalar (v >>> 1) tail + (if toggle n (mask >>> 1) (v >>> 1) then c else 0)) =
      ((if v.testBit 0 then x 0 else 0)+scalar (v >>> 1) tail) +
      (if (mask.testBit 0 && v.testBit 0) ^^ toggle n (mask >>> 1) (v >>> 1) then c else 0)
    cases v.testBit 0 <;> cases mask.testBit 0 <;> cases toggle n (mask >>> 1) (v >>> 1) <;>
      simp only [Bool.and_self,Bool.false_and,Bool.true_and,Bool.xor_false,Bool.xor_true,Bool.not_false,
        Bool.not_true,ite_true,Bool.false_eq_true,ite_false,add_zero,zero_add] <;> try ac_rfl
    calc
      _ = (c+c)+(x 0+scalar (v >>> 1) tail) := by ac_rfl
      _ = _ := by rw [ZModModule.add_self,zero_add]

omit [Fintype G] in
theorem scalar_shear {n : Nat} (mask v : Nat) (z : G × (Fin n → G)) :
    scalar v (Fin.cons z.1 (flipCopies (fun j => mask.testBit j) z).2) =
      scalar (shearMask n mask v) (Fin.cons z.1 z.2) := by
  rw [scalar_cons]
  change (if v.testBit 0 then z.1 else 0)+scalar _ (fun j => if mask.testBit j then z.2 j+z.1 else z.2 j) = _
  rw [scalar_flip_inputs,shearMask]
  have E : scalar 1 (Fin.cons z.1 z.2) = z.1 := scalar_unit (0 : Fin (n+1)) _
  cases h : toggle n mask (v >>> 1) with
  | false => simp only [Bool.false_eq_true,ite_false,add_zero,scalar_cons]
  | true =>
    simp only [ite_true]
    rw [scalar_xor,E,scalar_cons,add_assoc]

end BinaryRows
end
end MartonPFR

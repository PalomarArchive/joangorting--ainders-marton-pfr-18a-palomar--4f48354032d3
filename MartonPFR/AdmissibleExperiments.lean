module

public import MartonPFR.FiniteLicenses
public import MartonPFR.BinaryDistances
public import MartonPFR.BridgeRows


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section
open BinaryRows Certificate

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def average (w : StdSimplex ℝ I) (f : I → ℝ) : ℝ := ∑ i, w.weights i * f i

theorem average_mono (w : StdSimplex ℝ I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    average w f ≤ average w g := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.weights_nonneg i)

theorem average_const (w : StdSimplex ℝ I) (c : ℝ) : average w (fun _ => c) = c := by simp [average,← Finset.sum_mul]

theorem average_add (w : StdSimplex ℝ I) (f g : I → ℝ) :
    average w (fun i => f i + g i) = average w f + average w g := by simp [average,mul_add,Finset.sum_add_distrib]

theorem average_sub (w : StdSimplex ℝ I) (f g : I → ℝ) :
    average w (fun i => f i - g i) = average w f - average w g := by simp [average,mul_sub,Finset.sum_sub_distrib]

theorem average_mul (w : StdSimplex ℝ I) (c : ℝ) (f : I → ℝ) :
    average w (fun i => c*f i) = c*average w f := by simp only [average,Finset.mul_sum,mul_left_comm]

omit [AddCommGroup G] in
theorem posteriorCost_potential {α : Type} [Fintype α] (τ : StdSimplex ℝ G → ℝ) (L : StdSimplex ℝ (α × G)) :
    posteriorCost (potential τ) L = 2*posteriorCost τ L + posteriorCost entropy L := by
  simp only [posteriorCost,potential,mul_add,mul_left_comm _ (2:ℝ),Finset.sum_add_distrib,← Finset.mul_sum]

structure DiagramSample (I G : Type) [Fintype I] [Fintype G] (n : Nat) where
  weight : StdSimplex ℝ I
  law : I → StdSimplex ℝ (Fin n → G)
  entropyBase : ℝ
  penaltyBase : ℝ

namespace DiagramSample
variable {n : Nat}

def center (e : DiagramSample I G n) (w : Array Nat) : ℝ :=
  average e.weight (fun i => entropyOf (e.law i) w) - w.size * e.entropyBase

def ent (e : DiagramSample I G n) (w : Array Nat) (v : Nat) : ℝ :=
  average e.weight (fun i => flagCost entropy (e.law i) w v) - e.entropyBase

def pot (e : DiagramSample I G n) (τ : StdSimplex ℝ G → ℝ) (w : Array Nat) (v : Nat) : ℝ :=
  average e.weight (fun i => flagCost (potential τ) (e.law i) w v) - (e.penaltyBase+e.entropyBase)

theorem fee_eq (e : DiagramSample I G n) (τ : StdSimplex ℝ G → ℝ) (w : Array Nat) (v : Nat) :
    e.pot τ w v - e.ent w v = 2*average e.weight (fun i => flagCost τ (e.law i) w v) - e.penaltyBase := by
  simp only [pot,ent,flagCost,posteriorCost_potential,average_add,average_mul]
  ring

variable [Module (ZMod 2) G]

theorem sub (e : DiagramSample I G n) (b : BinaryRows.RowWitness) (h : b.valid) :
    e.center b.u + e.center b.i ≤ e.center b.w + e.center b.z := by
  have B := average_mono e.weight (fun i => b.sound h (e.law i) e.entropyBase)
  simpa only [center,average_add,average_sub,average_const] using B

theorem coarsen (e : DiagramSample I G n) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    (b : ConditioningWitness) (h : b.valid) :
    0 ≤ e.pot τ b.z (b.v ^^^ b.shift) - e.pot τ b.w b.v ∧
    e.pot τ b.z (b.v ^^^ b.shift) - e.pot τ b.w b.v ≤ 2*(e.ent b.z (b.v ^^^ b.shift) - e.ent b.w b.v) := by
  have A := average_mono e.weight (fun i => (b.sound h (e.law i) ha).1)
  have B := average_mono e.weight (fun i => (b.sound h (e.law i) ha).2)
  simp only [average_const,average_mul,average_sub] at A B
  unfold ent pot
  constructor <;> linarith

theorem bridge (e : DiagramSample I G n) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    (b : BridgeWitness) (h : b.valid) :
    e.pot τ b.left b.v ≤ e.pot τ b.right b.u + 2*(e.ent b.left b.v-e.ent b.common b.u) := by
  have B := average_mono e.weight (fun i => b.sound h (e.law i) ha)
  simp only [average_add,average_mul,average_sub] at B
  unfold pot ent
  linarith

theorem flag_center (e : DiagramSample I G n) {w z : Array Nat} {v : Nat}
    {f b : Array (List Nat)} (hf : reconstructs (w.push v) z f) (hb : reconstructs z (w.push v) b)
    (hs : z.size = w.size+1) : e.ent w v = e.center z-e.center w := by
  simp only [ent,center,flagEntropy_basis _ hf hb,average_sub,hs,Nat.cast_add,Nat.cast_one]
  ring

theorem cyclic (e : DiagramSample I G n) (τ : StdSimplex ℝ G → ℝ) (M a b : ℝ)
    (lic : ∀ w F, M ≤ 2*meanCost τ w F + a*cyclicX w F + b*cyclicS w F)
    (k : Array Nat) (s v : Nat) :
    let A := e.ent k v
    let B := e.ent k (s ^^^ v)
    let C := e.ent k s
    let U := e.ent (k.push s) v
    M-e.penaltyBase ≤ e.pot τ (k.push s) v-U + a*(A+B-C-U)+b*(A+B-2*U) := by
  have B := average_mono e.weight (fun i => cyclic_binary_fibres τ M a b lic (e.law i) k s v)
  dsimp only at B ⊢
  simp only [average_const,average_sub,average_add,average_mul] at B
  rw [fee_eq]
  unfold ent
  linarith

end DiagramSample
end
end MartonPFR

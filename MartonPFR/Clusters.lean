module

public import MartonPFR.SharedSource


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]
variable (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G)

def clusterTuple : StdSimplex ℝ (Fin 6 → G) :=
  (independent (sharedTuple 2 w F) (sharedTuple 2 w F)).map (fun p => Fin.append p.1 p.2)

variable [Module (ZMod 2) G]

theorem splitCluster (p : PairBasis) (ok : p.valid)
    (f : (Fin 3 → G) → (Fin p.left.size → G)) (g : (Fin 3 → G) → (Fin p.right.size → G))
    (left : ∀ u v : Fin 3 → G, observation p.left (Fin.append u v) = f u)
    (right : ∀ u v : Fin 3 → G, observation p.right (Fin.append u v) = g v) :
    entropyOf (clusterTuple w F) p.top = entropy ((sharedTuple 2 w F).map f) + entropy ((sharedTuple 2 w F).map g) := by
  rw [p.lawEntropy ok,clusterTuple,← StdSimplex.map_comp]
  have E : (fun x : Fin 6 → G => (observation p.left x,observation p.right x)) ∘
      (fun z : (Fin 3 → G) × (Fin 3 → G) => Fin.append z.1 z.2) =
      fun z => (f z.1,g z.2) := funext (fun z => Prod.ext (left z.1 z.2) (right z.1 z.2))
  rw [E,map_independent,entropy_independent]

def parts0 : PairBasis := ⟨#[1], #[32], #[32,1], #[[1]], #[[0]], #[[],[0]], #[[0],[]]⟩
theorem pieces0 : entropyOf (clusterTuple w F) #[32,1] =
    entropyOf (sharedTuple 2 w F) #[1] + entropyOf (sharedTuple 2 w F) #[4] := by
  apply splitCluster w F parts0 (by decide +kernel) (observation #[1]) (observation #[4])
  · intro u v
    funext j
    change Fin 1 at j
    fin_cases j
    · change scalar 1 (Fin.append u v) = scalar 1 _
      rw [show (scalar 1 : (Fin 6 → G) → G) = fun x => x (0 : Fin 6) from funext (scalar_unit (0 : Fin 6))]
      rw [show (scalar 1 : (Fin 3 → G) → G) = fun x => x (0 : Fin 3) from funext (scalar_unit (0 : Fin 3))]
      rfl
  · intro u v
    funext j
    change Fin 1 at j
    fin_cases j
    · change scalar 32 (Fin.append u v) = scalar 4 _
      rw [show (scalar 32 : (Fin 6 → G) → G) = fun x => x (5 : Fin 6) from funext (scalar_unit (5 : Fin 6))]
      rw [show (scalar 4 : (Fin 3 → G) → G) = fun x => x (2 : Fin 3) from funext (scalar_unit (2 : Fin 3))]
      rfl

def parts1 : PairBasis := ⟨#[1], #[], #[1], #[[0]], #[], #[[0]], #[[]]⟩
theorem pieces1 : entropyOf (clusterTuple w F) #[1] =
    entropyOf (sharedTuple 2 w F) #[1] + entropyOf (sharedTuple 2 w F) #[] := by
  apply splitCluster w F parts1 (by decide +kernel) (observation #[1]) (observation #[])
  · intro u v
    funext j
    change Fin 1 at j
    fin_cases j
    · change scalar 1 (Fin.append u v) = scalar 1 _
      rw [show (scalar 1 : (Fin 6 → G) → G) = fun x => x (0 : Fin 6) from funext (scalar_unit (0 : Fin 6))]
      rw [show (scalar 1 : (Fin 3 → G) → G) = fun x => x (0 : Fin 3) from funext (scalar_unit (0 : Fin 3))]
      rfl
  · intro u v; funext j; exact Fin.elim0 j

def parts2 : PairBasis := ⟨#[2,1], #[16], #[16,2,1], #[[1],[2]], #[[0]], #[[],[0],[1]], #[[0],[],[]]⟩
theorem pieces2 : entropyOf (clusterTuple w F) #[16,2,1] =
    entropyOf (sharedTuple 2 w F) #[2,1] + entropyOf (sharedTuple 2 w F) #[2] := by
  apply splitCluster w F parts2 (by decide +kernel) (observation #[2,1]) (observation #[2])
  · intro u v
    funext j
    change Fin 2 at j
    fin_cases j
    · change scalar 2 (Fin.append u v) = scalar 2 _
      rw [show (scalar 2 : (Fin 6 → G) → G) = fun x => x (1 : Fin 6) from funext (scalar_unit (1 : Fin 6))]
      rw [show (scalar 2 : (Fin 3 → G) → G) = fun x => x (1 : Fin 3) from funext (scalar_unit (1 : Fin 3))]
      rfl
    · change scalar 1 (Fin.append u v) = scalar 1 _
      rw [show (scalar 1 : (Fin 6 → G) → G) = fun x => x (0 : Fin 6) from funext (scalar_unit (0 : Fin 6))]
      rw [show (scalar 1 : (Fin 3 → G) → G) = fun x => x (0 : Fin 3) from funext (scalar_unit (0 : Fin 3))]
      rfl
  · intro u v
    funext j
    change Fin 1 at j
    fin_cases j
    · change scalar 16 (Fin.append u v) = scalar 2 _
      rw [show (scalar 16 : (Fin 6 → G) → G) = fun x => x (4 : Fin 6) from funext (scalar_unit (4 : Fin 6))]
      rw [show (scalar 2 : (Fin 3 → G) → G) = fun x => x (1 : Fin 3) from funext (scalar_unit (1 : Fin 3))]
      rfl

def parts3 : PairBasis := ⟨#[2,1], #[32,16], #[32,16,2,1], #[[2],[3]], #[[0],[1]], #[[],[],[0],[1]], #[[0],[1],[],[]]⟩
theorem pieces3 : entropyOf (clusterTuple w F) #[32,16,2,1] =
    entropyOf (sharedTuple 2 w F) #[2,1] + entropyOf (sharedTuple 2 w F) #[4,2] := by
  apply splitCluster w F parts3 (by decide +kernel) (observation #[2,1]) (observation #[4,2])
  · intro u v
    funext j
    change Fin 2 at j
    fin_cases j
    · change scalar 2 (Fin.append u v) = scalar 2 _
      rw [show (scalar 2 : (Fin 6 → G) → G) = fun x => x (1 : Fin 6) from funext (scalar_unit (1 : Fin 6))]
      rw [show (scalar 2 : (Fin 3 → G) → G) = fun x => x (1 : Fin 3) from funext (scalar_unit (1 : Fin 3))]
      rfl
    · change scalar 1 (Fin.append u v) = scalar 1 _
      rw [show (scalar 1 : (Fin 6 → G) → G) = fun x => x (0 : Fin 6) from funext (scalar_unit (0 : Fin 6))]
      rw [show (scalar 1 : (Fin 3 → G) → G) = fun x => x (0 : Fin 3) from funext (scalar_unit (0 : Fin 3))]
      rfl
  · intro u v
    funext j
    change Fin 2 at j
    fin_cases j
    · change scalar 32 (Fin.append u v) = scalar 4 _
      rw [show (scalar 32 : (Fin 6 → G) → G) = fun x => x (5 : Fin 6) from funext (scalar_unit (5 : Fin 6))]
      rw [show (scalar 4 : (Fin 3 → G) → G) = fun x => x (2 : Fin 3) from funext (scalar_unit (2 : Fin 3))]
      rfl
    · change scalar 16 (Fin.append u v) = scalar 2 _
      rw [show (scalar 16 : (Fin 6 → G) → G) = fun x => x (4 : Fin 6) from funext (scalar_unit (4 : Fin 6))]
      rw [show (scalar 2 : (Fin 3 → G) → G) = fun x => x (1 : Fin 3) from funext (scalar_unit (1 : Fin 3))]
      rfl

def inequality0 : BinaryRows.RowWitness := ⟨#[32,1], #[18,1], #[1], #[32,18,1], #[[1]], #[[1]], #[[0],[],[1]], #[[],[0],[]]⟩

def inequality1 : BinaryRows.RowWitness := ⟨#[16,2,1], #[32,18,1], #[18,1], #[32,16,2,1], #[[0,1],[2]], #[[1],[2]], #[[],[0],[1],[2]], #[[0],[],[],[]]⟩

def clusterValue (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (key : Array Nat) : ℝ :=
  let b := if key=#[18,8,4] then #[32,18,1] else key
  entropyOf (clusterTuple w F) b - b.size*meanCost entropy w F

theorem concreteClusters (τ : StdSimplex ℝ G → ℝ) (sym : ∀ c, translate (F c) c=F c)
    {t : Array SharedColumn} {x : Nat → ℝ} (sv : SharedValues w F τ t x)
    (value : ∀ {j b}, t[j]?=some (.cluster b) → x j=clusterValue w F b) : ClusterValues w F τ t x := by
  let Q := sharedTuple 2 w F
  let C := clusterTuple w F
  let cost := meanCost entropy w F
  have one (i : Fin 2) := shared_unit w F i sym τ
  have A := one 0
  have B := one 1
  rw [shared_center] at A B
  norm_num at A B
  have E : entropyOf Q #[] = 0 := empty_observation _
  have small : clusterValue w F #[18,1] = entropyOf C #[18,1]-2*cost := by
    simp [clusterValue,C,cost]
  have big : clusterValue w F #[18,8,4] = entropyOf C #[32,18,1]-3*cost := by
    simp [clusterValue,C,cost]
  constructor
  · intro j k hj hk
    rw [sv.second,value hj,value hk,small,big]
    have H := inequality0.sound (by decide +kernel) C cost
    norm_num [inequality0] at H
    have X : entropyOf C #[32,1] = entropyOf Q #[1] + entropyOf Q #[4] := pieces0 w F
    have Y : entropyOf C #[1] = entropyOf Q #[1] + entropyOf Q #[] := pieces1 w F
    linarith only [H,X,Y,E,B]
  · intro j k hj hk
    rw [sv.second,value hj,value hk,small,big,shared_center]
    have H := inequality1.sound (by decide +kernel) C cost
    norm_num [inequality1] at H
    have X : entropyOf C #[16,2,1] = entropyOf Q #[2,1] + entropyOf Q #[2] := pieces2 w F
    have Y : entropyOf C #[32,16,2,1] = entropyOf Q #[2,1] + entropyOf Q #[4,2] := pieces3 w F
    norm_num
    linarith only [H,X,Y,A]

end
end MartonPFR.Certificate

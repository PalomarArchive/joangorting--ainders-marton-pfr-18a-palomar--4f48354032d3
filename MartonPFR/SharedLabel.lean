module

public import MartonPFR.SharedSelection
public import MartonPFR.PairObservationDistance


@[expose] public section

open Convexity
open scoped Classical
set_option maxHeartbeats 600000

namespace MartonPFR.BinaryRows
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] {n : Nat}

def evenRows (p : Array Nat) : Array Nat := p.map (fun r => 2*r)

omit [Fintype G] in
theorem scalar_even (r : Nat) (c : G) (x : Fin n → G) : scalar (2*r) (Fin.cons c x) = scalar r x := by
  rw [scalar_cons]
  simp [Nat.testBit_zero,Nat.shiftRight_one,Nat.mul_comm]

omit [Fintype G] in
def bareEquiv (p : Array Nat) : (Fin (evenRows p).size → G) ≃ (Fin p.size → G) :=
  relabelInputs (finCongr (by simp [evenRows]))

omit [Fintype G] in
theorem bare_eq (p : Array Nat) (c : G) (x : Fin n → G) :
    bareEquiv p (observation (evenRows p) (Fin.cons c x)) = observation p x := by
  funext j
  change scalar (evenRows p)[(finCongr (by simp [evenRows] : (evenRows p).size = p.size)).symm j] _ = _
  simp [evenRows,observation,scalar_even]
  rfl

variable (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G)

theorem labelled_joint (p : Array Nat) (v : Nat) :
    (sharedTuple n w F).map (fun x => (scalar 1 x,(bareEquiv p (observation (evenRows p) x),scalar (2*v) x))) =
      joint w (fun c => flagTable (powerLaw n (F c)) p v) := by
  rw [sharedTuple,← StdSimplex.map_comp]
  have E : (fun x : Fin (n+1) → G => (scalar 1 x,(bareEquiv p (observation (evenRows p) x),scalar (2*v) x))) ∘
      (Fin.consEquiv (fun _ : Fin (n+1) => G)) =
      (fun z : G × (Fin n → G) => (z.1,(observation p z.2,scalar v z.2))) := by
    funext z
    have H : scalar 1 (Fin.cons z.1 z.2) = z.1 := scalar_unit (0 : Fin (n+1)) _
    change (scalar 1 (Fin.cons z.1 z.2),_) = _
    rw [H]
    exact Prod.ext rfl (Prod.ext (bare_eq p z.1 z.2) (scalar_even v z.1 z.2))
  rw [E]
  exact map_joint_output w (fun c => powerLaw n (F c)) (fun x => (observation p x,scalar v x))

theorem shared_label_cost (τ : StdSimplex ℝ G → ℝ) (p : Array Nat) (v : Nat) :
    flagCost τ (sharedTuple n w F) ((evenRows p).push 1) (2*v) =
      average w (fun c => flagCost τ (powerLaw n (F c)) p v) := by
  let Q := sharedTuple n w F
  let L := Q.map (fun x => ((observation (evenRows p) x,scalar 1 x),scalar (2*v) x))
  let J := joint w (fun c => flagTable (powerLaw n (F c)) p v)
  let e := (Equiv.prodComm _ G).trans ((Equiv.refl G).prodCongr (bareEquiv (G := G) p))
  have M : L.map (fun z => (e z.1,z.2)) = J.map (Equiv.prodAssoc G (Fin p.size → G) G).symm := by
    rw [show J = _ from (labelled_joint (n := n) w F p v).symm,← StdSimplex.map_comp]
    rw [← StdSimplex.map_comp]
    rfl
  have K := posteriorCost_nested τ J
  have H := posteriorCost_label_equiv e L τ
  rw [M,K] at H
  rw [← flag_push_cost]
  change posteriorCost τ L = _
  rw [← H]
  change (∑ c, (firstMarginal (joint w _)).weights c * _) = _
  rw [joint_first]
  apply Finset.sum_congr rfl
  intro c _
  rcases (w.weights_nonneg c).eq_or_lt with hz | hp
  · simp [← hz]
  · change w.weights c * posteriorCost τ (conditioned (joint w _) c) = _
    rw [joint_cond_of_pos _ _ hp]
    rfl

theorem shared_label_entropy (p : Array Nat) :
    entropyOf (sharedTuple n w F) ((evenRows p).push 1) =
      entropy w + average w (fun c => entropyOf (powerLaw n (F c)) p) := by
  let Q := sharedTuple n w F
  let L := flagTable Q (evenRows p) 1
  let e := (Equiv.prodComm _ G).trans ((Equiv.refl G).prodCongr (bareEquiv (G := G) p))
  have M : L.map e = joint w (fun c => (powerLaw n (F c)).map (observation p)) := by
    unfold L flagTable Q
    rw [← StdSimplex.map_comp,sharedTuple,← StdSimplex.map_comp]
    have E (z : G × (Fin n → G)) : e (observation (evenRows p) (Fin.cons z.1 z.2),scalar 1 (Fin.cons z.1 z.2)) =
        (z.1,observation p z.2) := by
      exact Prod.ext (scalar_unit (0 : Fin (n+1)) _) (bare_eq p _ _)
    change (sharedCopies n w F).map (fun z => e (observation _ (Fin.cons z.1 z.2),scalar 1 (Fin.cons z.1 z.2))) = _
    simp_rw [E]
    exact map_joint_output w _ (observation p)
  have he := entropy_map_injective L e e.injective
  rw [M,entropy_joint] at he
  have H := flagEntropy_push Q (evenRows p) 1
  have H' := flag_entropy_table Q (evenRows p) 1
  change entropy L = _ at H'
  change entropyOf Q _ = _
  change _ + average w (fun c => entropyOf (powerLaw n (F c)) p) = entropy L at he
  linarith

end
end MartonPFR.BinaryRows

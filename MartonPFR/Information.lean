module

public import MartonPFR.Entropy
public import Mathlib.Analysis.Convex.Jensen


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Joint law of independent inputs. -/
def independent (P : StdSimplex ℝ α) (Q : StdSimplex ℝ β) : StdSimplex ℝ (α × β) :=
  lawOfWeights (fun z => P.weights z.1 * Q.weights z.2)
    (fun z => mul_nonneg (P.weights_nonneg _) (Q.weights_nonneg _))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum])

@[simp] theorem entropy_independent (P : StdSimplex ℝ α) (Q : StdSimplex ℝ β) :
    entropy (independent P Q) = entropy P + entropy Q := by
  simp [independent, entropy, Fintype.sum_prod_type, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Mixture with independently sampled weights. -/
def mixture (w : StdSimplex ℝ α) (P : α → StdSimplex ℝ β) : StdSimplex ℝ β :=
  lawOfWeights (fun y => ∑ i, w.weights i * (P i).weights y)
    (fun y => Finset.sum_nonneg fun i _ => mul_nonneg (w.weights_nonneg _) ((P i).weights_nonneg _))
    (by rw [Finset.sum_comm]; simp [← Finset.mul_sum])

theorem entropy_mixture (w : StdSimplex ℝ α) (P : α → StdSimplex ℝ β) :
    ∑ i, w.weights i * entropy (P i) ≤ entropy (mixture w P) := by
  simp only [mixture, lawOfWeights_apply, entropy, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  exact Real.concaveOn_negMulLog.le_map_sum (fun i _ => w.weights_nonneg i) w.total_of_fintype
    (fun i _ => (P i).weights_nonneg y)

def firstMarginal (P : StdSimplex ℝ (α × β)) : StdSimplex ℝ α :=
  lawOfWeights (fun i => ∑ y, P.weights (i, y))
    (fun i => Finset.sum_nonneg fun _ _ => P.weights_nonneg _)
    (by rw [← Fintype.sum_prod_type]; exact P.total_of_fintype)

def secondMarginal (P : StdSimplex ℝ (α × β)) : StdSimplex ℝ β :=
  lawOfWeights (fun y => ∑ i, P.weights (i, y))
    (fun y => Finset.sum_nonneg fun _ _ => P.weights_nonneg _)
    (by rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact P.total_of_fintype)

/-- On a zero-mass slice the choice has zero weight in every average. -/
def conditioned (P : StdSimplex ℝ (α × β)) (i : α) : StdSimplex ℝ β :=
  if h : (firstMarginal P).weights i = 0 then secondMarginal P else
    lawOfWeights (fun y => P.weights (i,y) / (firstMarginal P).weights i)
      (fun y => div_nonneg (P.weights_nonneg _) ((firstMarginal P).weights_nonneg _))
      (by rw [← Finset.sum_div]; exact div_self h)

theorem disintegrate_weight (P : StdSimplex ℝ (α × β)) (i : α) (y : β) :
    (firstMarginal P).weights i * (conditioned P i).weights y = P.weights (i, y) := by
  by_cases h : (firstMarginal P).weights i = 0
  · rw [h, zero_mul]
    apply le_antisymm (P.weights_nonneg _)
    calc
      _ ≤ ∑ z, P.weights (i,z) := Finset.single_le_sum (fun _ _ => P.weights_nonneg _) (Finset.mem_univ y)
      _ = 0 := by simpa [firstMarginal] using h
  · simp [conditioned, h, mul_div_cancel₀]

theorem mixture_conditioned (P : StdSimplex ℝ (α × β)) :
    mixture (firstMarginal P) (conditioned P) = secondMarginal P := by
  ext y
  simp [mixture, secondMarginal, disintegrate_weight]

/-- Shannon's chain rule with the conditional entropies written as a finite average. -/
theorem entropy_chain (P : StdSimplex ℝ (α × β)) :
    entropy P = entropy (firstMarginal P) +
      ∑ i, (firstMarginal P).weights i * entropy (conditioned P i) := by
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp_rw [← disintegrate_weight P, Real.negMulLog_mul]
  simp [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

theorem entropy_subadditive (P : StdSimplex ℝ (α × β)) :
    entropy P ≤ entropy (firstMarginal P) + entropy (secondMarginal P) := by
  rw [entropy_chain]
  gcongr
  simpa [mixture_conditioned] using entropy_mixture (firstMarginal P) (conditioned P)

/-- Sample the label first and then the law selected by that label. -/
def joint (w : StdSimplex ℝ α) (P : α → StdSimplex ℝ β) : StdSimplex ℝ (α × β) :=
  lawOfWeights (fun z => w.weights z.1 * (P z.1).weights z.2)
    (fun z => mul_nonneg (w.weights_nonneg _) ((P z.1).weights_nonneg _))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum])

theorem entropy_joint (w : StdSimplex ℝ α) (P : α → StdSimplex ℝ β) :
    entropy (joint w P) = entropy w + ∑ i, w.weights i * entropy (P i) := by
  simp [joint, entropy, Fintype.sum_prod_type, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

theorem joint_conditioned (P : StdSimplex ℝ (α × β)) :
    joint (firstMarginal P) (conditioned P) = P := by
  ext ⟨i,y⟩
  simp [joint, disintegrate_weight]

/-- Strong subadditivity. Both pairs retain the common label. Using the conditional
laws of any triple in this inequality recovers that triple's joint entropy. -/
theorem entropy_submodular (w : StdSimplex ℝ α) (P : α → StdSimplex ℝ (β × γ)) :
    entropy (joint w P) + entropy w ≤
      entropy (joint w fun i => firstMarginal (P i)) +
      entropy (joint w fun i => secondMarginal (P i)) := by
  simp only [entropy_joint]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (entropy_subadditive (P i)) (w.weights_nonneg i))
  simp only [mul_add, Finset.sum_add_distrib] at h
  linarith

end
end MartonPFR

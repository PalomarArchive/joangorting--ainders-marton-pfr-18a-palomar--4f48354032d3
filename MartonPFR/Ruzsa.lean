module

public import MartonPFR.Information


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Pull a law back along a bijective change of coordinates. -/
def reindex (P : StdSimplex ℝ α) (e : β ≃ α) : StdSimplex ℝ β :=
  lawOfWeights (fun z => P.weights (e z)) (fun _ => P.weights_nonneg _)
    ((e.sum_comp _).trans P.total_of_fintype)

@[simp] theorem entropy_reindex (P : StdSimplex ℝ α) (e : β ≃ α) :
    entropy (reindex P e) = entropy P := by
  simp only [entropy, reindex, lawOfWeights_apply]
  exact e.sum_comp (fun a => Real.negMulLog (P.weights a))

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem entropy_convolve_ge (P Q : StdSimplex ℝ G) :
    entropy Q ≤ entropy (convolve P Q) := by
  have eqn : convolve P Q = mixture P (fun x => reindex Q (Equiv.subRight x)) := by
    ext z
    simp [convolve, mixture, reindex]
  rw [eqn]
  simpa [← Finset.sum_mul] using entropy_mixture P (fun x => reindex Q (Equiv.subRight x))

theorem convolve_comm (P Q : StdSimplex ℝ G) : convolve P Q = convolve Q P := by
  ext z
  simp only [convolve, lawOfWeights_apply]
  let e : G ≃ G := ⟨(z - ·), (z - ·), fun x => sub_sub_cancel z x, fun x => sub_sub_cancel z x⟩
  simpa [e, mul_comm] using (e.sum_comp (fun y => Q.weights y * P.weights (z - y)))

theorem ruzsaDistance_nonneg (P Q : StdSimplex ℝ G) : 0 ≤ ruzsaDistance P Q := by
  have h := entropy_convolve_ge Q P
  rw [convolve_comm Q P] at h
  unfold ruzsaDistance
  linarith [entropy_convolve_ge P Q]

def sumAndLeft : G × G ≃ G × G where
  toFun z := (z.1 + z.2, z.1)
  invFun z := (z.2, z.1 - z.2)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

def sumLeftLaw (P R : StdSimplex ℝ G) : StdSimplex ℝ (G × G) :=
  reindex (independent P R) sumAndLeft.symm

theorem sumLeft_marginal (P R : StdSimplex ℝ G) :
    firstMarginal (sumLeftLaw P R) = convolve P R := by
  ext z
  simp [firstMarginal, sumLeftLaw, reindex, independent, sumAndLeft, convolve]

/-- In characteristic two these are the two adjoining sums of three independent inputs. -/
def adjacentSums (P Q R : StdSimplex ℝ G) : StdSimplex ℝ (G × G) :=
  let L := sumLeftLaw P R
  reindex (joint (firstMarginal L) fun c => convolve (conditioned L c) Q) sumAndLeft

@[simp] theorem sumLeftLaw_weight (P Q : StdSimplex ℝ G) (s x : G) :
    (sumLeftLaw P Q).weights (s,x) = P.weights x * Q.weights (s-x) := by
  rfl

@[simp] theorem entropy_sumLeftLaw (P Q : StdSimplex ℝ G) :
    entropy (sumLeftLaw P Q) = entropy P + entropy Q := by
  simp [sumLeftLaw]

theorem sumLeftLaw_expectation (P Q : StdSimplex ℝ G) (f : G × G → ℝ) :
    ∑ z : G × G, (sumLeftLaw P Q).weights z * f (z.2, z.1 - z.2) =
      ∑ z : G × G, (independent P Q).weights z * f z := by
  exact sumAndLeft.symm.sum_comp (fun z => (independent P Q).weights z * f z)

theorem adjacent_weight (P Q R : StdSimplex ℝ G) (u v : G) :
    (adjacentSums P Q R).weights (u,v) =
      ∑ x, P.weights x * R.weights (u + v - x) * Q.weights (u - x) := by
  simp only [adjacentSums, reindex, joint, convolve, sumAndLeft, lawOfWeights_apply,
    Equiv.coe_fn_mk, Finset.mul_sum, ← mul_assoc, disintegrate_weight]
  rfl

theorem adjacent_first (P Q R : StdSimplex ℝ G) :
    firstMarginal (adjacentSums P Q R) = convolve P Q := by
  ext u
  simp only [firstMarginal, lawOfWeights_apply, adjacent_weight, convolve]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h : (∑ v, R.weights (u + v - x)) = 1 := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      using Equiv.sum_comp (Equiv.addRight (u-x)) (fun v => R.weights v)
  rw [← Finset.sum_mul, ← Finset.mul_sum, h, mul_one]

theorem adjacent_second [Module (ZMod 2) G] (P Q R : StdSimplex ℝ G) :
    secondMarginal (adjacentSums P Q R) = convolve Q R := by
  ext v
  simp only [secondMarginal, lawOfWeights_apply, adjacent_weight, convolve]
  rw [Finset.sum_comm]
  have h (x : G) :
      ∑ u, R.weights (u + v - x) * Q.weights (u - x) =
        ∑ y, Q.weights y * R.weights (v - y) := by
    calc
      _ = ∑ u, Q.weights (u-x) * R.weights (v - (u-x)) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [mul_comm]
        congr 2
        simp [ZModModule.sub_eq_add, add_comm, add_left_comm]
      _ = _ := Equiv.sum_comp (Equiv.subRight x) (fun y => Q.weights y * R.weights (v-y))
  simp_rw [mul_assoc, ← Finset.mul_sum, h]
  rw [← Finset.sum_mul, P.total_of_fintype, one_mul]

/-- Entropic Ruzsa triangle inequality for finite binary vector spaces. -/
theorem ruzsa_triangle [Module (ZMod 2) G] (P Q R : StdSimplex ℝ G) :
    ruzsaDistance P R ≤ ruzsaDistance P Q + ruzsaDistance Q R := by
  have sub := entropy_subadditive (adjacentSums P Q R)
  rw [adjacent_first, adjacent_second, adjacentSums, entropy_reindex, entropy_joint] at sub
  let L := sumLeftLaw P R
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
    mul_le_mul_of_nonneg_left (entropy_convolve_ge (conditioned L c) Q)
      ((firstMarginal L).weights_nonneg c))
  rw [← Finset.sum_mul, (firstMarginal L).total_of_fintype, one_mul] at h
  change entropy (firstMarginal L) + _ ≤ _ at sub
  rw [show firstMarginal L = convolve P R from sumLeft_marginal _ _] at sub
  unfold ruzsaDistance
  dsimp [L] at h sub
  rw [sumLeft_marginal] at h
  linarith

end
end MartonPFR

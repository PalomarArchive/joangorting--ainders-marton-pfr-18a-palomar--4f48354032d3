module

public import MartonPFR.Ruzsa


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Conditional mutual information of the second label and the output given the first
label. The joint law is `joint L F`. -/
def conditionalInfo (L : StdSimplex ℝ (α × β)) (F : α × β → StdSimplex ℝ γ) : ℝ :=
  (∑ s, (firstMarginal L).weights s *
      entropy (mixture (conditioned L s) (fun p => F (s,p)))) -
    ∑ z, L.weights z * entropy (F z)

theorem conditionalInfo_nonneg (L : StdSimplex ℝ (α × β)) (F : α × β → StdSimplex ℝ γ) :
    0 ≤ conditionalInfo L F := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (entropy_mixture (conditioned L s) (fun p => F (s,p)))
      ((firstMarginal L).weights_nonneg s))
  unfold conditionalInfo
  rw [sub_nonneg, Fintype.sum_prod_type]
  simpa only [Finset.mul_sum, ← mul_assoc, disintegrate_weight] using H

variable {G : Type*} [AddCommGroup G] [Fintype G]

def sumPosterior (A B : StdSimplex ℝ G) (p : G) : StdSimplex ℝ G :=
  conditioned (sumLeftLaw A B) p

theorem sumPosterior_mass (A B : StdSimplex ℝ G) (p x : G) :
    (convolve A B).weights p * (sumPosterior A B p).weights x =
      A.weights x * B.weights (p-x) := by
  rw [← sumLeft_marginal]
  exact disintegrate_weight (sumLeftLaw A B) p x

theorem sumPosterior_entropy (A B : StdSimplex ℝ G) :
    ∑ p, (convolve A B).weights p * entropy (sumPosterior A B p) =
      entropy A + entropy B - entropy (convolve A B) := by
  have h := entropy_chain (sumLeftLaw A B)
  rw [entropy_sumLeftLaw, sumLeft_marginal] at h
  unfold sumPosterior
  linarith

/-- After observing the two pair sums, conditionally independent endpoints are added. -/
def fibreOutput (A B C D : StdSimplex ℝ G) (pq : G × G) : StdSimplex ℝ G :=
  convolve (sumPosterior A B pq.1) (sumPosterior C D pq.2)

/-- Regroup the four independent inputs along the other pairing of endpoints. -/
theorem four_rearrangement (A B C D : StdSimplex ℝ G) :
    let L := sumLeftLaw (convolve A B) (convolve C D)
    joint (firstMarginal L) (fun s => mixture (conditioned L s)
      (fun p => fibreOutput A B C D (p,s-p))) =
      sumLeftLaw (convolve A C) (convolve B D) := by
  dsimp only
  let L := sumLeftLaw (convolve A B) (convolve C D)
  ext ⟨s,r⟩
  change (firstMarginal L).weights s * (∑ p, (conditioned L s).weights p *
      (fibreOutput A B C D (p,s-p)).weights r) =
    (convolve A C).weights r * (convolve B D).weights (s-r)
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, disintegrate_weight]
  change ∑ p, ((convolve A B).weights p * (convolve C D).weights (s-p)) *
      (∑ x, (sumPosterior A B p).weights x * (sumPosterior C D (s-p)).weights (r-x)) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  change _ = (∑ x, A.weights x * C.weights (r-x)) * (convolve B D).weights (s-r)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ p, (A.weights x * C.weights (r-x)) *
          (B.weights (p-x) * D.weights ((s-r) - (p-x))) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show (s-r) - (p-x) = (s-p) - (r-x) by abel]
      calc
        _ = ((convolve A B).weights p * (sumPosterior A B p).weights x) *
          ((convolve C D).weights (s-p) * (sumPosterior C D (s-p)).weights (r-x)) := by ring
        _ = _ := by rw [sumPosterior_mass, sumPosterior_mass]; ring
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.subRight x) (fun y => B.weights y * D.weights ((s-r)-y))

/-- The expected fibre distance uses independently sampled labels. -/
def fibreDistance (A B C D : StdSimplex ℝ G) : ℝ :=
  ∑ z : G × G, (independent (convolve A B) (convolve C D)).weights z *
    ruzsaDistance (sumPosterior A B z.1) (sumPosterior C D z.2)

omit [AddCommGroup G] in
theorem expectation_left (P Q : StdSimplex ℝ G) (f : G → ℝ) :
    ∑ z : G × G, (independent P Q).weights z * f z.1 = ∑ x, P.weights x * f x := by
  simp [independent, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]

omit [AddCommGroup G] in
theorem expectation_right (P Q : StdSimplex ℝ G) (f : G → ℝ) :
    ∑ z : G × G, (independent P Q).weights z * f z.2 = ∑ y, Q.weights y * f y := by
  simp [independent, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

theorem fibring (A B C D : StdSimplex ℝ G) :
    let P := convolve A B
    let Q := convolve C D
    ruzsaDistance P Q + fibreDistance A B C D +
      conditionalInfo (sumLeftLaw P Q) (fun z => fibreOutput A B C D (z.2,z.1-z.2)) =
        ruzsaDistance A C + ruzsaDistance B D := by
  let P := convolve A B
  let Q := convolve C D
  let L := sumLeftLaw P Q
  let F := fibreOutput A B C D
  have ht := congrArg entropy (four_rearrangement A B C D)
  change entropy (joint (firstMarginal L) (fun s => mixture (conditioned L s)
    (fun p => F (p,s-p)))) = entropy (sumLeftLaw (convolve A C) (convolve B D)) at ht
  rw [entropy_joint, entropy_sumLeftLaw] at ht
  have hfst : firstMarginal L = convolve P Q := sumLeft_marginal _ _
  rw [hfst] at ht
  change ruzsaDistance P Q + fibreDistance A B C D +
    conditionalInfo L (fun z => F (z.2, z.1-z.2)) = _
  unfold conditionalInfo
  rw [hfst, sumLeftLaw_expectation P Q (fun z => entropy (F z))]
  unfold fibreDistance ruzsaDistance
  change _ + (∑ z : G × G, (independent P Q).weights z *
    (entropy (F z) - (entropy (sumPosterior A B z.1) + entropy (sumPosterior C D z.2)) / 2)) + _ = _
  simp_rw [mul_sub, ← mul_div_assoc, mul_add, Finset.sum_sub_distrib,
    ← Finset.sum_div, Finset.sum_add_distrib]
  rw [expectation_left P Q (fun p => entropy (sumPosterior A B p)),
    expectation_right P Q (fun q => entropy (sumPosterior C D q))]
  have hA := sumPosterior_entropy A B
  have hC := sumPosterior_entropy C D
  change ∑ p, P.weights p * entropy (sumPosterior A B p) = entropy A + entropy B - entropy P at hA
  change ∑ p, Q.weights p * entropy (sumPosterior C D p) = entropy C + entropy D - entropy Q at hC
  linarith

end
end MartonPFR

module

public import MartonPFR.Minimizer


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

def cutJoint (A B C D : StdSimplex ℝ G) : StdSimplex ℝ ((G × G) × G) :=
  joint (sumLeftLaw (convolve A B) (convolve C D)) (fun z => fibreOutput A B C D (z.2,z.1-z.2))

theorem cutJoint_weight (A B C D : StdSimplex ℝ G) (s p r : G) :
    (cutJoint A B C D).weights ((s,p),r) = ∑ x, (A.weights x * B.weights (p-x)) *
      (C.weights (r-x) * D.weights ((s-p)-(r-x))) := by
  change ((convolve A B).weights p * (convolve C D).weights (s-p)) *
      (∑ x, (sumPosterior A B p).weights x * (sumPosterior C D (s-p)).weights (r-x)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← sumPosterior_mass A B p x, ← sumPosterior_mass C D (s-p) (r-x)]
  ring

theorem cutInfo_identity (A B C D : StdSimplex ℝ G) :
    let P := convolve A B
    let Q := convolve C D
    cutInformation A B C D = entropy P + entropy Q + entropy (convolve A C) + entropy (convolve B D) -
      entropy (convolve P Q) - entropy (cutJoint A B C D) := by
  let L := sumLeftLaw (convolve A B) (convolve C D)
  let F := fun z : G × G => fibreOutput A B C D (z.2,z.1-z.2)
  have he := congrArg entropy (four_rearrangement A B C D)
  change entropy (joint (firstMarginal L) (fun s => mixture (conditioned L s) (fun p => F (s,p)))) = _ at he
  rw [entropy_joint, entropy_sumLeftLaw] at he
  have hc : entropy (cutJoint A B C D) = entropy L + ∑ z, L.weights z * entropy (F z) := entropy_joint L F
  have hL : entropy L = entropy (convolve A B) + entropy (convolve C D) := entropy_sumLeftLaw _ _
  have hs : firstMarginal L = convolve (convolve A B) (convolve C D) := sumLeft_marginal _ _
  change (∑ s, (firstMarginal L).weights s * entropy (mixture (conditioned L s) (fun p => F (s,p)))) -
    _ = _
  rw [hs] at he ⊢
  linarith

def pairingEquiv : ((G × G) × G) ≃ ((G × G) × G) where
  toFun z := ((z.1.1,z.1.1-(z.1.2+z.2)), z.1.2)
  invFun z := ((z.1.1,z.2),z.1.1-z.1.2-z.2)
  left_inv := by rintro ⟨⟨s,p⟩,r⟩; simp
  right_inv := by rintro ⟨⟨s,w⟩,p⟩; simp

theorem crossed_entropy [Module (ZMod 2) G] (X Y : StdSimplex ℝ G) :
    entropy (cutJoint X Y Y X) = entropy (cutJoint X X Y Y) := by
  have he : cutJoint X Y Y X = reindex (cutJoint X X Y Y) pairingEquiv := by
    ext ⟨⟨s,p⟩,r⟩
    change (cutJoint X Y Y X).weights ((s,p),r) = (cutJoint X X Y Y).weights ((s,s-(p+r)),p)
    rw [cutJoint_weight, cutJoint_weight]
    apply Finset.sum_congr rfl
    intro x _
    have h₁ : s-(p+r)-x = (s-p)-(r-x) := by
      rw [show (s-p)-(r-x) = s-(p+r)+x by abel, ZModModule.sub_eq_add]
    have h₂ : (s-(s-(p+r)))-(p-x) = r-x := by
      rw [show (s-(s-(p+r)))-(p-x) = r+x by abel, ZModModule.sub_eq_add]
    rw [h₁,h₂]
    ring
  rw [he, entropy_reindex]

theorem same_total (X Y : StdSimplex ℝ G) :
    convolve (convolve X Y) (convolve Y X) = convolve (convolve X X) (convolve Y Y) := by
  rw [convolve_comm Y X, convolve_assoc, ← convolve_assoc Y X Y,
    convolve_comm Y X, convolve_assoc X Y Y, ← convolve_assoc X X _]

theorem self_posterior_shift [Module (ZMod 2) G] (X : StdSimplex ℝ G) (p : G)
    (hp : 0 < (convolve X X).weights p) :
    translate (sumPosterior X X p) p = sumPosterior X X p := by
  ext x
  apply mul_left_cancel₀ hp.ne'
  rw [translate_weight, sumPosterior_mass, sumPosterior_mass]
  have he : x-p = p-x := by simp [ZModModule.sub_eq_add, add_comm]
  rw [he,sub_sub_cancel,mul_comm]

theorem self_fibre_shift [Module (ZMod 2) G] (X Y : StdSimplex ℝ G) (s p : G)
    (hp : 0 < (convolve X X).weights p) :
    translate (fibreOutput X X Y Y (p,s-p)) p = fibreOutput X X Y Y (p,s-p) := by
  unfold fibreOutput
  rw [convolve_comm, ← convolve_translate, self_posterior_shift X p hp]

theorem same_cut_cost [Module (ZMod 2) G] {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (X Y : StdSimplex ℝ G) :
    let L := sumLeftLaw (convolve X X) (convolve Y Y)
    let F := fun z : G × G => fibreOutput X X Y Y (z.2,z.1-z.2)
    2 * meanCost τ L F ≤ τ X + τ Y + 4 * ruzsaDistance X Y := by
  let P := convolve X X
  let Q := convolve Y Y
  let w := independent P Q
  have he := sumLeftLaw_expectation P Q (fun z => τ (fibreOutput X X Y Y z))
  change 2 * (∑ z, (sumLeftLaw P Q).weights z * τ (fibreOutput X X Y Y (z.2,z.1-z.2))) ≤ _
  rw [he, Finset.mul_sum]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun z : G × G => fun _ =>
    mul_le_mul_of_nonneg_left (h.cut_costs (sumPosterior X X z.1) (sumPosterior Y Y z.2)).1 (w.weights_nonneg z))
  have hs : (∑ z : G × G, w.weights z * (τ (sumPosterior X X z.1) + τ (sumPosterior Y Y z.2))) =
      meanCost τ P (sumPosterior X X) + meanCost τ Q (sumPosterior Y Y) :=
    independent_mean P Q (fun x => τ (sumPosterior X X x)) (fun y => τ (sumPosterior Y Y y))
  have hsum : ∑ z : G × G, 2 * (w.weights z * τ (fibreOutput X X Y Y z)) ≤
      meanCost τ P (sumPosterior X X) + meanCost τ Q (sumPosterior Y Y) + fibreDistance X X Y Y := by
    rw [← hs]
    calc
      _ = ∑ z : G × G, w.weights z * (2 * τ (fibreOutput X X Y Y z)) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ ≤ _ := H
      _ = _ := by
        unfold fibreDistance
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        rw [mul_add]
  have fd := fibring X X Y Y
  have nn := conditionalInfo_nonneg (sumLeftLaw P Q)
    (fun z => fibreOutput X X Y Y (z.2,z.1-z.2))
  have nnd := ruzsaDistance_nonneg P Q
  change ruzsaDistance P Q + fibreDistance X X Y Y + _ = _ at fd
  have hX := (h.cut_costs X X).2
  have hY := (h.cut_costs Y Y).2
  change 2 * meanCost τ P _ ≤ _ at hX
  change 2 * meanCost τ Q _ ≤ _ at hY
  have t := ruzsa_triangle X Y X
  have u := ruzsa_triangle Y X Y
  have sym : ruzsaDistance Y X = ruzsaDistance X Y := by
    unfold ruzsaDistance
    rw [convolve_comm Y X, add_comm (entropy Y)]
  rw [sym] at t u
  linarith

end
end MartonPFR

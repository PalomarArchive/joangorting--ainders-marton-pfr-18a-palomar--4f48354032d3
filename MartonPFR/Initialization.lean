module

public import MartonPFR.FourCopy


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α β G : Type} [Fintype α] [Fintype β] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem iterated_mean (L : StdSimplex ℝ (α × β)) (f : α × β → ℝ) :
    (∑ s, (firstMarginal L).weights s * (∑ w, (conditioned L s).weights w * f (s,w))) =
      ∑ z, L.weights z * f z := by
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, ← mul_assoc, disintegrate_weight]

theorem cyclic_at_label (L : StdSimplex ℝ (G × G)) (F : G × G → StdSimplex ℝ G)
    (hinv : ∀ s w, 0 < L.weights (s,w) → translate (F (s,w)) w = F (s,w)) :
    (∑ z, L.weights z * entropy (convolve (F z) (F z))) +
      (∑ s, (firstMarginal L).weights s * entropy (conditioned L s)) +
      2 * (∑ z, L.weights z * entropy (F z)) ≤
      4 * (∑ s, (firstMarginal L).weights s * entropy (mixture (conditioned L s) (fun w => F (s,w)))) := by
  let S := firstMarginal L
  have slice (s : G) : S.weights s * ((∑ w, (conditioned L s).weights w *
      entropy (convolve (F (s,w)) (F (s,w)))) + entropy (conditioned L s) +
      2 * (∑ w, (conditioned L s).weights w * entropy (F (s,w)))) ≤
      S.weights s * (4 * entropy (mixture (conditioned L s) fun w => F (s,w))) := by
    rcases (S.weights_nonneg s).eq_or_lt with hz | hs
    · simp [← hz]
    have eqm : mixture (conditioned L s) (fun w => translate (F (s,w)) w) =
        mixture (conditioned L s) (fun w => F (s,w)) := by
      ext y
      simp only [mixture, lawOfWeights_apply]
      apply Finset.sum_congr rfl
      intro w _
      rcases ((conditioned L s).weights_nonneg w).eq_or_lt with hz | hw
      · simp [← hz]
      · have ht := mul_pos hs hw
        change 0 < (firstMarginal L).weights s * (conditioned L s).weights w at ht
        rw [disintegrate_weight] at ht
        rw [hinv s w ht]
    have h := cyclic_copy (conditioned L s) (fun w => F (s,w))
    rw [eqm] at h
    apply mul_le_mul_of_nonneg_left _ hs.le
    linarith
  have H := Finset.sum_le_sum (s := Finset.univ) (fun s _ => slice s)
  simp only [S, mul_add, Finset.sum_add_distrib] at H
  simp_rw [mul_left_comm _ (2:ℝ), mul_left_comm _ (4:ℝ)] at H
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    iterated_mean L (fun z => entropy (convolve (F z) (F z))),
    iterated_mean L (fun z => entropy (F z))] at H
  exact H

theorem same_cut_energy (X Y : StdSimplex ℝ G) :
    let L := sumLeftLaw (convolve X X) (convolve Y Y)
    let F := fun z : G × G => fibreOutput X X Y Y (z.2,z.1-z.2)
    (∑ z, L.weights z * ruzsaDistance (F z) (F z)) ≤
      cutInformation X Y Y X + 2 * cutInformation X X Y Y := by
  let P := convolve X X
  let Q := convolve Y Y
  let M := convolve X Y
  let L := sumLeftLaw P Q
  let S := firstMarginal L
  let F := fun z : G × G => fibreOutput X X Y Y (z.2,z.1-z.2)
  change (∑ z, L.weights z * ruzsaDistance (F z) (F z)) ≤ _
  have hinv (s w : G) (hpos : 0 < L.weights (s,w)) :
      translate (F (s,w)) w = F (s,w) := by
    change 0 < P.weights w * Q.weights (s-w) at hpos
    exact self_fibre_shift X Y s w (pos_of_mul_pos_left hpos (Q.weights_nonneg _))
  have hc := cyclic_at_label L F hinv
  let t := ∑ z, L.weights z * entropy (F z)
  let d := ∑ z, L.weights z * entropy (convolve (F z) (F z))
  let row := ∑ s, S.weights s * entropy (conditioned L s)
  let mix := ∑ s, S.weights s * entropy (mixture (conditioned L s) (fun w => F (s,w)))
  change d + row + 2*t ≤ 4*mix at hc
  have hL : entropy L = entropy S + row := entropy_chain L
  have hpair : entropy L = entropy P + entropy Q := entropy_sumLeftLaw P Q
  have hC : entropy (cutJoint X X Y Y) = entropy L + t := entropy_joint L F
  have ht := congrArg entropy (four_rearrangement X X Y Y)
  rw [entropy_joint, entropy_sumLeftLaw] at ht
  change entropy S + mix = entropy M + entropy M at ht
  have hsame : S = convolve P Q := sumLeft_marginal _ _
  have hi := cutInfo_identity X Y Y X
  have hj := cutInfo_identity X X Y Y
  dsimp only at hi hj
  rw [same_total X Y, convolve_comm Y X, crossed_entropy] at hi
  change cutInformation X Y Y X = entropy M + entropy M + entropy M + entropy M -
      entropy (convolve P Q) - entropy (cutJoint X X Y Y) at hi
  change cutInformation X X Y Y = entropy P + entropy Q + entropy M + entropy M -
      entropy (convolve P Q) - entropy (cutJoint X X Y Y) at hj
  rw [← hsame] at hi hj
  have he : (∑ z, L.weights z * ruzsaDistance (F z) (F z)) = d-t := by
    unfold ruzsaDistance d t
    simp_rw [show ∀ x : ℝ, (x+x)/2 = x by intro x; ring, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  linarith

theorem IsMinimizingPair.distance_zero {τ : StdSimplex ℝ G → ℝ} {X Y : StdSimplex ℝ G}
    (hm : IsMinimizingPair τ X Y) (h : Admissible τ) : ruzsaDistance X Y = 0 := by
  let L := sumLeftLaw (convolve X X) (convolve Y Y)
  let F := fun z : G × G => fibreOutput X X Y Y (z.2,z.1-z.2)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun z _ =>
    mul_le_mul_of_nonneg_left (hm (F z) (F z)) (L.weights_nonneg z))
  rw [← Finset.sum_mul, L.total_of_fintype, one_mul] at he
  have bound : pairScore τ X Y ≤
      16 * (∑ z, L.weights z * ruzsaDistance (F z) (F z)) + 2 * meanCost τ L F := by
    apply he.trans_eq
    unfold pairScore meanCost
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp_rw [mul_left_comm _ (16:ℝ), two_mul, Finset.sum_add_distrib]
    ring
  have c := same_cut_cost h X Y
  change 2 * meanCost τ L F ≤ _ at c
  have e := same_cut_energy X Y
  change (∑ z, L.weights z * ruzsaDistance (F z) (F z)) ≤ _ at e
  obtain ⟨i,j⟩ := hm.small_information h
  unfold pairScore at bound
  linarith [ruzsaDistance_nonneg X Y]

/-- Every admissible translation-invariant cost satisfies the initial bound with coefficient 16. -/
theorem Admissible.initial_pair {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) (A B : StdSimplex ℝ G) :
    ∃ H : AddSubgroup G, 2 * τ (subgroupLaw H) ≤ τ A + τ B + 16 * ruzsaDistance A B := by
  obtain ⟨X,Y,hm⟩ := h.has_minimizer
  have hz := hm.distance_zero h
  obtain ⟨H,s,t,hs,ht⟩ := zeroDistance_structure X Y hz
  have hi := hm A B
  unfold pairScore at hi
  rw [hz, hs, ht, h.shift, h.shift] at hi
  exact ⟨H, by linarith⟩

end
end MartonPFR

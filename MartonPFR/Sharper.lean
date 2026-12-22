module

public import MartonPFR.Seeds


@[expose] public section

open Convexity
open scoped Classical Pointwise

namespace MartonPFR

set_option maxHeartbeats 1600000

noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

/-- Difference of the information on the same-type and crossed cuts. -/
theorem cut_information_difference (X Y : StdSimplex ℝ G) :
    cutInformation X X Y Y - cutInformation X Y Y X =
      ruzsaDistance X X + ruzsaDistance Y Y - 2*ruzsaDistance X Y := by
  have H := cutInfo_identity X X Y Y
  have K := cutInfo_identity X Y Y X
  dsimp only at H K
  rw [same_total X Y,convolve_comm Y X,crossed_entropy] at K
  rw [H,K]
  unfold ruzsaDistance
  ring

theorem mean_fibre_cost (τ : StdSimplex ℝ G → ℝ) (h : Admissible τ) (X Y : StdSimplex ℝ G) :
    let P := convolve X X
    let Q := convolve Y Y
    let L := sumLeftLaw P Q
    let F := fun z : G × G => fibreOutput X X Y Y (z.2,z.1-z.2)
    2 * meanCost τ L F ≤ τ X + τ Y +
      (ruzsaDistance X X + ruzsaDistance Y Y)/2 + 2*ruzsaDistance X Y - cutInformation X X Y Y - ruzsaDistance P Q := by
  let P := convolve X X
  let Q := convolve Y Y
  let w := independent P Q
  have ha := (h.cut_costs X X).2
  have hb := (h.cut_costs Y Y).2
  have hi := fibring X X Y Y
  change ruzsaDistance P Q + fibreDistance X X Y Y + cutInformation X X Y Y = _ at hi
  have H := Finset.sum_le_sum (s := Finset.univ) (fun z : G × G => fun _ =>
    mul_le_mul_of_nonneg_left (h.cut_costs (sumPosterior X X z.1) (sumPosterior Y Y z.2)).1 (w.weights_nonneg z))
  simp_rw [mul_add,mul_left_comm _ (2:ℝ),Finset.sum_add_distrib,← Finset.mul_sum] at H
  have hx := independent_mean P Q (fun x => τ (sumPosterior X X x)) (fun y => τ (sumPosterior Y Y y))
  simp only [mul_add,Finset.sum_add_distrib] at hx
  change (∑ z, w.weights z * τ (sumPosterior X X z.1)) + (∑ z, w.weights z * τ (sumPosterior Y Y z.2)) =
    meanCost τ P (sumPosterior X X) + meanCost τ Q (sumPosterior Y Y) at hx
  change 2 * (∑ z, w.weights z * τ (fibreOutput X X Y Y z)) ≤ _ + _ + fibreDistance X X Y Y at H
  rw [hx] at H
  dsimp only
  unfold meanCost
  rw [sumLeftLaw_expectation P Q (fun z => τ (fibreOutput X X Y Y z))]
  change 2 * (∑ z, w.weights z * τ (fibreOutput X X Y Y z)) ≤ _
  change 2 * meanCost τ P _ ≤ _ at ha
  change 2 * meanCost τ Q _ ≤ _ at hb
  linarith

def gain (τ : StdSimplex ℝ G → ℝ) (A B : StdSimplex ℝ G) : ℝ :=
  63 * ruzsaDistance A B + 8*τ A + 8*τ B

theorem compact_min {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {f : T → ℝ} (h : Continuous f) : ∃ t, ∀ u, f t ≤ f u := by
  obtain ⟨t,_,ht⟩ := IsCompact.exists_isMinOn (s := (Set.univ : Set T)) (f := f)
    isCompact_univ Set.univ_nonempty h.continuousOn
  exact ⟨t,fun u => ht (Set.mem_univ u)⟩

omit [Module (ZMod 2) G] in
theorem minimum_gain {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) :
    ∃ X Y : StdSimplex ℝ G, ∀ A B : StdSimplex ℝ G, gain τ X Y ≤ gain τ A B := by
  let f := fun q : StdSimplex ℝ G × StdSimplex ℝ G => gain τ q.1 q.2
  have hc : Continuous f := by
    change Continuous (fun q : StdSimplex ℝ G × StdSimplex ℝ G =>
      63 * ruzsaDistance q.1 q.2 + 8 * τ q.1 + 8 * τ q.2)
    apply Continuous.add
    · apply Continuous.add
      · exact continuous_const.mul (ruzsaDistance_continuous (G := G))
      · exact continuous_const.mul (h.continuous.comp continuous_fst)
    · exact continuous_const.mul (h.continuous.comp continuous_snd)
  obtain ⟨q,hq⟩ := compact_min (f := f) hc
  exact ⟨q.1,q.2,fun A B => hq (A,B)⟩

theorem gain_cut {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) {X Y : StdSimplex ℝ G}
    (hm : ∀ A B, gain τ X Y ≤ gain τ A B) (A B C D : StdSimplex ℝ G) :
    2*gain τ X Y + 63*cutInformation A B C D ≤ 63*(ruzsaDistance A C+ruzsaDistance B D) +
      8*(τ A+τ B+τ C+τ D+ruzsaDistance A B+ruzsaDistance C D) := by
  let P := convolve A B
  let Q := convolve C D
  let w := independent P Q
  have hs := hm P Q
  have H := Finset.sum_le_sum (s := Finset.univ) (fun z : G × G => fun _ =>
    mul_le_mul_of_nonneg_left (hm (sumPosterior A B z.1) (sumPosterior C D z.2)) (w.weights_nonneg z))
  rw [← Finset.sum_mul,w.total_of_fintype,one_mul] at H
  have hg (U V : StdSimplex ℝ G) : gain τ U V = 63*ruzsaDistance U V + 8*(τ U+τ V) := by unfold gain; ring
  simp_rw [hg, mul_add, mul_left_comm _ (63:ℝ), mul_left_comm _ (8:ℝ),
    Finset.sum_add_distrib, ← Finset.mul_sum] at H
  have hx := independent_mean P Q (fun x => τ (sumPosterior A B x)) (fun y => τ (sumPosterior C D y))
  simp only [mul_add,Finset.sum_add_distrib] at hx
  change (∑ z, w.weights z * τ (sumPosterior A B z.1)) + (∑ z, w.weights z * τ (sumPosterior C D z.2)) =
    meanCost τ P (sumPosterior A B) + meanCost τ Q (sumPosterior C D) at hx
  change _ ≤ 63*fibreDistance A B C D + (8*(∑ z,w.weights z * τ (sumPosterior A B z.1)) +
    8*(∑ z,w.weights z * τ (sumPosterior C D z.2))) at H
  have eqn := fibring A B C D
  change ruzsaDistance P Q + fibreDistance A B C D + cutInformation A B C D = _ at eqn
  obtain ⟨a₁,a₂⟩ := h.cut_costs A B
  obtain ⟨b₁,b₂⟩ := h.cut_costs C D
  change 2*τ P ≤ _ at a₁
  change 2*τ Q ≤ _ at b₁
  change 2*meanCost τ P _ ≤ _ at a₂
  change 2*meanCost τ Q _ ≤ _ at b₂
  simp only [hg] at hs ⊢
  linarith

/-- Keeping the difference of the two cut informations improves the elementary
coefficient before any large matrix is used. -/
theorem Admissible.sharper_pair {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) (A B : StdSimplex ℝ G) :
    ∃ V : AddSubgroup G, 2 * τ (subgroupLaw V) ≤ τ A + τ B + (63/8:ℝ) * ruzsaDistance A B := by
  obtain ⟨X,Y,hm⟩ := minimum_gain h
  let L := sumLeftLaw (convolve X X) (convolve Y Y)
  let F := fun z : G × G => fibreOutput X X Y Y (z.2,z.1-z.2)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun z _ =>
    mul_le_mul_of_nonneg_left (hm (F z) (F z)) (L.weights_nonneg z))
  rw [← Finset.sum_mul, L.total_of_fintype,one_mul] at he
  have rev : ruzsaDistance Y X = ruzsaDistance X Y := by
    unfold ruzsaDistance
    rw [convolve_comm Y X, add_comm (entropy Y)]
  have i := gain_cut h hm X Y Y X
  have j := gain_cut h hm X X Y Y
  rw [rev] at i
  have eqn := cut_information_difference X Y
  have en := same_cut_energy X Y
  have cost := mean_fibre_cost τ h X Y
  have sumMin := hm (convolve X X) (convolve Y Y)
  unfold gain at sumMin
  have sumX := (h.cut_costs X X).1
  have sumY := (h.cut_costs Y Y).1
  change (∑ z, L.weights z * ruzsaDistance (F z) (F z)) ≤ _ at en
  change 2 * meanCost τ L F ≤ _ at cost
  simp only [gain,mul_add,mul_left_comm _ (63:ℝ),mul_left_comm _ (8:ℝ),Finset.sum_add_distrib,← Finset.mul_sum] at he
  unfold gain at i j
  unfold meanCost at cost
  have hz : ruzsaDistance X Y = 0 := by linarith [ruzsaDistance_nonneg X Y]
  obtain ⟨V,s,t,hs,ht⟩ := zeroDistance_structure X Y hz
  have hi := hm A B
  unfold gain at hi
  rw [hz,hs,ht,h.shift,h.shift] at hi
  exact ⟨V,by linarith⟩

theorem sharper_kl : KLSubgroupBound G (63/8:ℝ) := by
  intro P
  obtain ⟨H,h⟩ := (admissible_klPenalty P).sharper_pair P P
  obtain ⟨t,ht,_,hs⟩ := klPenalty_subgroup P H
  refine ⟨H,t,ht,?_⟩
  have hz : klPenalty P P = 0 := by simp [klPenalty]
  rw [hz,hs] at h
  linarith

theorem sharper_covering (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ (71/8:ℝ) := by
  have H := covering_of_kl_subgroup_bound (by norm_num : (0:ℝ) ≤ 63/8) sharper_kl A hA
  norm_num only at H ⊢
  exact H

end
end MartonPFR

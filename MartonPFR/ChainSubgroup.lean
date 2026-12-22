module

public import MartonPFR.ChainPenalty


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G N : Type} [Fintype G] [AddCommGroup G] [Fintype N] [AddCommGroup N]

omit [AddCommGroup G] [AddCommGroup N] in
theorem chainCost_joint (τ : StdSimplex ℝ G → ℝ) (σ : StdSimplex ℝ N → ℝ)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ N) :
    chainCost τ σ (joint w F) = τ w + meanCost σ w F := by
  simp only [chainCost, posteriorCost, meanCost, joint_first]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases (w.weights_nonneg i).eq_or_lt with hz | hi
  · simp [← hz]
  · rw [joint_cond_of_pos _ _ hi]

omit [AddCommGroup G] [AddCommGroup N] in
theorem chainCost_independent (τ : StdSimplex ℝ G → ℝ) (σ : StdSimplex ℝ N → ℝ)
    (P : StdSimplex ℝ G) (Q : StdSimplex ℝ N) :
    chainCost τ σ (independent P Q) = τ P + σ Q := by
  change chainCost τ σ (joint P (fun _ => Q)) = _
  rw [chainCost_joint]
  simp [meanCost, ← Finset.sum_mul]

def sectionPoint (H : AddSubgroup (G × N)) (x : G) : N :=
  if h : x ∈ horizontal H then ((horizontal_iff H x).mp h).choose else 0

theorem subgroup_disintegration (H : AddSubgroup (G × N)) :
    subgroupLaw H = joint (subgroupLaw (horizontal H))
      (fun x => translate (subgroupLaw (vertical H)) (sectionPoint H x)) := by
  ext ⟨x,y⟩
  simp only [joint, lawOfWeights_apply, translate_weight, subgroupLaw_weight]
  by_cases hx : x ∈ horizontal H
  · have hc : (x,sectionPoint H x) ∈ H := by
      rw [sectionPoint, dite_eq_left hx]
      exact ((horizontal_iff H x).mp hx).choose_spec
    rw [ite_eq_left hx, propext (vertical_iff H hc)]
    by_cases hz : y-sectionPoint H x ∈ vertical H
    · simp only [ite_eq_left hz, card_horizontal_vertical H, Nat.cast_mul, mul_inv_rev]
      exact mul_comm _ _
    · simp [hz]
  · have hy : (x,y) ∉ H := fun h => hx ((horizontal_iff _ _).mpr ⟨y,h⟩)
    simp [hx,hy]

theorem chainCost_subgroup (τ : StdSimplex ℝ G → ℝ) {σ : StdSimplex ℝ N → ℝ} (hσ : Admissible σ)
    (H : AddSubgroup (G × N)) :
    chainCost τ σ (subgroupLaw H) = τ (subgroupLaw (horizontal H)) + σ (subgroupLaw (vertical H)) := by
  rw [subgroup_disintegration, chainCost_joint]
  simp only [meanCost, hσ.shift, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

omit [Fintype G] [Fintype N] in
theorem horizontal_prod (V : AddSubgroup G) (W : AddSubgroup N) :
    horizontal (V.prod W) = V := by
  ext x
  rw [horizontal_iff]
  constructor
  · rintro ⟨y,h⟩
    exact h.1
  · intro hx
    exact ⟨0,hx,W.zero_mem⟩

omit [Fintype G] [Fintype N] in
theorem vertical_prod (V : AddSubgroup G) (W : AddSubgroup N) :
    vertical (V.prod W) = W := by
  ext y
  change (0 ∈ V ∧ y ∈ W) ↔ _
  simp

theorem minimumCost_chainCost (τ : StdSimplex ℝ G → ℝ) {σ : StdSimplex ℝ N → ℝ} (hσ : Admissible σ) :
    minimumCost (chainCost τ σ) = minimumCost τ + minimumCost σ := by
  apply le_antisymm
  · obtain ⟨V,hV⟩ := minimumCost_attained τ
    obtain ⟨W,hW⟩ := minimumCost_attained σ
    apply (minimumCost_le _ (V.prod W)).trans
    rw [chainCost_subgroup τ hσ, horizontal_prod, vertical_prod, ← hV, ← hW]
    exact le_of_eq (by ring)
  · obtain ⟨H,hH⟩ := minimumCost_attained (chainCost τ σ)
    rw [← hH, chainCost_subgroup τ hσ, mul_add]
    exact add_le_add (minimumCost_le _ _) (minimumCost_le _ _)

theorem minimumCost_klPenalty (P : StdSimplex ℝ G) : minimumCost (klPenalty P) = optimum P := by
  have H (V : AddSubgroup G) : 2 * klPenalty P (subgroupLaw V) = subgroupCost P V := by
    obtain ⟨t,_,hmax,h⟩ := klPenalty_subgroup P V
    have hm : cosetMass P V t = cosetPeak P V :=
      le_antisymm (mass_le_peak _ _ _) (Finset.sup'_le _ _ (fun x _ => hmax x))
    rwa [subgroupCost, ← hm]
  apply le_antisymm
  · obtain ⟨V,hV⟩ := optimum_attained P
    exact (minimumCost_le _ V).trans_eq ((H V).trans hV)
  · obtain ⟨V,hV⟩ := minimumCost_attained (klPenalty P)
    exact (optimum_le _ V).trans_eq ((H V).symm.trans hV)

end
end MartonPFR

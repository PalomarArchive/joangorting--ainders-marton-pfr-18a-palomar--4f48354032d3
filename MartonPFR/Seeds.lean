module

public import MartonPFR.Initialization


@[expose] public section

open Convexity
open scoped Classical Pointwise

namespace MartonPFR

noncomputable section

variable {ι G : Type} [Fintype ι] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

def minimumCost (τ : StdSimplex ℝ G → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun V => 2 * τ (subgroupLaw V))

omit [Module (ZMod 2) G] in
theorem minimumCost_le (τ : StdSimplex ℝ G → ℝ) (V : AddSubgroup G) :
    minimumCost τ ≤ 2 * τ (subgroupLaw V) := Finset.inf'_le _ (Finset.mem_univ _)

omit [Module (ZMod 2) G] in
theorem minimumCost_attained (τ : StdSimplex ℝ G → ℝ) :
    ∃ V : AddSubgroup G, 2 * τ (subgroupLaw V) = minimumCost τ := by
  obtain ⟨V,_,h⟩ := Finset.exists_min_image (Finset.univ : Finset (AddSubgroup G))
    (fun V => 2 * τ (subgroupLaw V)) Finset.univ_nonempty
  exact ⟨V, le_antisymm (Finset.le_inf' _ _ (fun W hW => h W hW)) (minimumCost_le _ _)⟩

theorem Admissible.initial_diagonal {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) (F : StdSimplex ℝ G) :
    minimumCost τ ≤ 2 * τ F + 16 * ruzsaDistance F F := by
  obtain ⟨V,hV⟩ := h.initial_pair F F
  apply (minimumCost_le _ V).trans
  linarith

def cyclicX (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) : ℝ :=
  entropy (mixture w F) + entropy (mixture w fun c => translate (F c) c) -
    entropy w - meanCost entropy w F

def cyclicS (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) : ℝ :=
  entropy (mixture w F) + entropy (mixture w fun c => translate (F c) c) -
    2 * meanCost entropy w F

omit [Module (ZMod 2) G] in
theorem cyclicX_nonneg (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) : 0 ≤ cyclicX w F := by
  let L := joint w F
  let f := fun z : G × G => z.2
  let g := fun z : G × G => z.1+z.2
  have H := entropy_mapped_pair L f g
  have eqA : L.map f = mixture w F := by
    change (joint w F).map (fun z => z.2) = _
    rw [map_joint w F (fun _ x => x)]
    congr 1
    funext c
    exact StdSimplex.map_id (F c)
  have eqB : L.map g = mixture w (fun c => translate (F c) c) := by
    change (joint w F).map (fun z => z.1+z.2) = _
    rw [map_joint w F (fun c x => c+x)]
    simp only [map_shift]
  have hi : Function.Injective (fun z => (f z,g z)) := by
    rintro ⟨c,x⟩ ⟨d,y⟩ he
    change (x,c+x) = (y,d+y) at he
    obtain ⟨rfl,hc⟩ := Prod.mk.inj he
    have := add_right_cancel hc
    exact Prod.ext this rfl
  rw [entropy_map_injective _ _ hi, eqA, eqB] at H
  change entropy (joint w F) ≤ _ at H
  rw [entropy_joint] at H
  unfold cyclicX meanCost
  linarith

omit [Module (ZMod 2) G] in
theorem cyclicS_nonneg (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) : 0 ≤ cyclicS w F := by
  have hA := entropy_mixture w F
  have hB := entropy_mixture w (fun c => translate (F c) c)
  simp only [entropy_translate] at hB
  unfold cyclicS meanCost
  linarith

theorem Admissible.initial_cyclic {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) :
    minimumCost τ ≤ 2 * meanCost τ w F + 16 * cyclicX w F + 16 * cyclicS w F := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
    mul_le_mul_of_nonneg_left (h.initial_diagonal (F c)) (w.weights_nonneg c))
  rw [← Finset.sum_mul, w.total_of_fintype, one_mul] at H
  simp only [ruzsaDistance, mul_add, Finset.sum_add_distrib] at H
  have half (a : ℝ) : (a+a)/2 = a := by ring
  simp_rw [half, mul_left_comm _ (2:ℝ), mul_left_comm _ (16:ℝ), mul_sub, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at H
  rw [← Finset.mul_sum, ← Finset.mul_sum] at H
  unfold cyclicX cyclicS meanCost
  linarith [cyclic_copy w F]

/-- Initial universal KL bound, before the simultaneous certificate improvements. -/
theorem initial_kl : KLSubgroupBound G 16 := by
  intro P
  obtain ⟨H,h⟩ := (admissible_klPenalty P).initial_pair P P
  obtain ⟨t,ht,_,hs⟩ := klPenalty_subgroup P H
  refine ⟨H,t,ht,?_⟩
  have hz : klPenalty P P = 0 := by simp [klPenalty]
  rw [hz, hs] at h
  linarith

/-- The covering bound at the initial stage of the bootstrap. -/
theorem initial_covering (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty) :
    ∃ (H : AddSubgroup (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
        (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ (17:ℝ) := by
  have H := covering_of_kl_subgroup_bound (by norm_num : (0:ℝ) ≤ 16) initial_kl A hA
  norm_num only at H
  exact H

end
end MartonPFR

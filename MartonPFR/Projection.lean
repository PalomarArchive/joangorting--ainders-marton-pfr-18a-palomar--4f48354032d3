module

public import MartonPFR.KL


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- The finite KL values attained by convolutions with the fixed reference. -/
def projectionValues (P F : StdSimplex ℝ G) : Set ℝ :=
  {z | ∃ T, supportedBy F (convolve P T) ∧ klSum F (convolve P T) = z}

def klProjection (P F : StdSimplex ℝ G) : ℝ := sInf (projectionValues P F)

theorem values_bounded (P F : StdSimplex ℝ G) : BddBelow (projectionValues P F) :=
  ⟨0, fun _ ⟨_, h, hz⟩ => hz ▸ klSum_nonneg h⟩

theorem values_nonempty (P F : StdSimplex ℝ G) : (projectionValues P F).Nonempty := by
  classical
  let T := subgroupLaw (⊤ : AddSubgroup G)
  have hc : (0 : ℝ) < Nat.card (⊤ : AddSubgroup G) := by exact_mod_cast Nat.card_pos
  refine ⟨_, T, ?_, rfl⟩
  intro x _
  change 0 < ∑ y, P.weights y * T.weights (x-y)
  simp only [T, subgroupLaw_weight, AddSubgroup.mem_top, ite_true, ← Finset.sum_mul,
    P.total_of_fintype, one_mul, inv_pos]
  exact hc

theorem klProjection_nonneg (P F : StdSimplex ℝ G) : 0 ≤ klProjection P F :=
  le_csInf (values_nonempty P F) fun _ ⟨_, h, hz⟩ => hz ▸ klSum_nonneg h

theorem klProjection_le {P F T : StdSimplex ℝ G} (h : supportedBy F (convolve P T)) :
    klProjection P F ≤ klSum F (convolve P T) :=
  csInf_le (values_bounded _ _) ⟨T, h, rfl⟩

theorem klProjection_convolve (P T : StdSimplex ℝ G) : klProjection P (convolve P T) = 0 := by
  apply le_antisymm _ (klProjection_nonneg _ _)
  have h : supportedBy (convolve P T) (convolve P T) := fun _ h => h
  simpa [klSum] using klProjection_le h

/-- Subgroup evaluation of the real-valued projected KL divergence. -/
theorem klProjection_subgroup (P : StdSimplex ℝ G) (V : AddSubgroup G) :
    ∃ t, 0 < cosetMass P V t ∧ (∀ s, cosetMass P V s ≤ cosetMass P V t) ∧
      klProjection P (subgroupLaw V) = -Real.log (cosetMass P V t) := by
  classical
  obtain ⟨t, ht, hmax, ⟨T, hT⟩, hmin⟩ := kl_subgroup_projection P V
  refine ⟨t, ht, hmax, le_antisymm ?_ ?_⟩
  · have hs : supportedBy (subgroupLaw V) (convolve P T) := by
      by_contra hn
      change relativeEntropy (subgroupLaw V) (convolve P T) = _ at hT
      simp only [relativeEntropy, ite_eq_right hn] at hT
      exact WithTop.top_ne_coe hT
    change relativeEntropy (subgroupLaw V) (convolve P T) = _ at hT
    simp only [relativeEntropy, ite_eq_left hs, WithTop.coe_eq_coe] at hT
    exact (klProjection_le hs).trans_eq hT
  · apply le_csInf (values_nonempty _ _)
    rintro r ⟨T', hs, rfl⟩
    have H := hmin (Set.mem_range_self T')
    change ((_ : ℝ) : WithTop ℝ) ≤ relativeEntropy (subgroupLaw V) (convolve P T') at H
    simpa only [relativeEntropy, ite_eq_left hs, WithTop.coe_le_coe] using H

end
end MartonPFR

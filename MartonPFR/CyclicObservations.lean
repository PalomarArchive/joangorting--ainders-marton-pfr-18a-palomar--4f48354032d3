module

public import MartonPFR.CyclicComparisons
public import MartonPFR.ObservedFlags


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section

variable {α β Ω G : Type} [Fintype α] [Fintype β] [Fintype Ω] [Fintype G]

theorem posteriorCost_nested (τ : StdSimplex ℝ G → ℝ) (P : StdSimplex ℝ (α × (β × G))) :
    posteriorCost τ (P.map (Equiv.prodAssoc α β G).symm) =
      ∑ i, (firstMarginal P).weights i * posteriorCost τ (conditioned P i) := by
  let J := P.map (Equiv.prodAssoc α β G).symm
  have hw (i : α) (j : β) (v : G) : J.weights ((i,j),v) = P.weights (i,(j,v)) := by
    change (P.map (Equiv.prodAssoc α β G).symm).weights _ = _
    rw [reindex_map_equiv]
    rfl
  have hb (i : α) (j : β) : (firstMarginal J).weights (i,j) =
      (firstMarginal P).weights i * (firstMarginal (conditioned P i)).weights j := by
    simp only [firstMarginal,lawOfWeights_apply] at *
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    exact (hw i j v).trans (disintegrate_weight P i (j,v)).symm
  unfold posteriorCost
  change (∑ z, (firstMarginal J).weights z * τ (conditioned J z)) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,← hb]
  rcases ((firstMarginal J).weights_nonneg (i,j)).eq_or_lt with hz | hp
  · simp [← hz]
  · have eqn : conditioned J (i,j) = conditioned (conditioned P i) j := by
      ext v
      apply mul_left_cancel₀ hp.ne'
      rw [disintegrate_weight,hw,hb,mul_assoc,disintegrate_weight,disintegrate_weight]
    rw [eqn]

theorem joint_map_fibre {γ δ : Type} [Fintype γ] [Fintype δ] (P : StdSimplex ℝ (α × γ)) (f : γ → δ) :
    joint (firstMarginal P) (fun i => (conditioned P i).map f) =
      P.map (fun p => (p.1,f p.2)) := by
  ext ⟨i,y⟩
  simp only [joint,lawOfWeights_apply,map_weight,Fintype.sum_prod_type,Prod.mk.injEq,ite_and,
    Finset.sum_ite_irrel]
  simp [Finset.mul_sum,mul_ite,disintegrate_weight]

variable [AddCommGroup G]

omit [Fintype Ω] in
/-- Apply a cyclic comparison to three scalar observations above any finite label. -/
theorem cyclic_observed (τ : StdSimplex ℝ G → ℝ) (M a b : ℝ)
    (license : ∀ (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G),
      M ≤ 2 * meanCost τ w F + a*cyclicX w F + b*cyclicS w F)
    (P : StdSimplex ℝ Ω) (base : Ω → α) (axis out : Ω → G) :
    let E := fun f : Ω → G => entropy (P.map (fun x => (base x,f x)))
    let J := P.map (fun x => ((base x,axis x),out x))
    let sides := E out + E (fun x => axis x + out x)
    M ≤ 2 * posteriorCost τ J +
      a * (sides - entropy J - entropy (P.map base)) +
      b * (2 * E axis + sides - 2*entropy J - 2*entropy (P.map base)) := by
  let L := P.map (fun x => (base x,(axis x,out x)))
  have hb : firstMarginal L = P.map base := by
    rw [firstMarginal_eq_map,← StdSimplex.map_comp]
    rfl
  have H := cyclic_comparison_on_fibres τ M a b license (firstMarginal L) (conditioned L)
  dsimp only at H ⊢
  simp only [cyclicA,cyclicB,firstMarginal_eq_map (conditioned L _),joint_map_fibre,joint_conditioned,
    ← posteriorCost_nested] at H
  rw [hb] at H
  have eqe : entropy L = entropy (P.map fun x => ((base x,axis x),out x)) := by
    have hh := entropy_map_injective L _ (Equiv.prodAssoc α G G).symm.injective
    rw [← StdSimplex.map_comp] at hh
    exact hh.symm
  rw [eqe] at H
  simpa only [L,← StdSimplex.map_comp,Function.comp_def,Equiv.prodAssoc,Equiv.coe_fn_symm_mk,add_assoc] using H

end
end MartonPFR

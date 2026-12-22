module

public import MartonPFR.BinaryCyclic


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section

variable {α β κ ι G : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι] [Fintype G]

theorem map_joint_output (w : StdSimplex ℝ α) (F : α → StdSimplex ℝ β) (f : β → κ) :
    (joint w F).map (fun p => (p.1,f p.2)) = joint w (fun i => (F i).map f) := by
  ext ⟨i,y⟩
  simp only [map_weight,Fintype.sum_prod_type,Prod.mk.injEq,ite_and,Finset.sum_ite_irrel,
    joint,lawOfWeights_apply]
  simp [Finset.mul_sum,mul_ite]

theorem posteriorCost_joint (w : StdSimplex ℝ α) (F : α → StdSimplex ℝ β) (τ : StdSimplex ℝ β → ℝ) :
    posteriorCost τ (joint w F) = meanCost τ w F := by
  unfold posteriorCost meanCost
  rw [joint_first]
  apply Finset.sum_congr rfl
  intro i _
  rcases (w.weights_nonneg i).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [joint_cond_of_pos _ _ hp]

variable [AddCommGroup G]

theorem independent_sum_map (P Q : StdSimplex ℝ G) :
    (independent P Q).map (fun p => p.1 + p.2) = convolve P Q := by
  ext z
  rw [map_weight]
  simp only [Fintype.sum_prod_type,independent,lawOfWeights_apply,convolve]
  apply Finset.sum_congr rfl
  intro x _
  have eqn (y : G) : x+y=z ↔ y=z-x := by rw [add_comm,eq_sub_iff_add_eq]
  simp_rw [eqn]
  simp

def labelledSum (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G)) :
    StdSimplex ℝ ((α × β) × G) :=
  (independent L R).map fun p => ((p.1.1,p.2.1),p.1.2+p.2.2)

theorem labelledSum_joint (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G)) :
    labelledSum L R = joint (independent (firstMarginal L) (firstMarginal R))
      (fun p => convolve (conditioned L p.1) (conditioned R p.2)) := by
  let e := Equiv.prodProdProdComm α G β G
  let w := independent (firstMarginal L) (firstMarginal R)
  let F := fun p : α × β => independent (conditioned L p.1) (conditioned R p.2)
  have he : (independent L R).map e = joint w F := by
    ext ⟨⟨a,b⟩,x,y⟩
    rw [reindex_map_equiv]
    change L.weights (a,x) * R.weights (b,y) = ((firstMarginal L).weights a * (firstMarginal R).weights b) *
      ((conditioned L a).weights x * (conditioned R b).weights y)
    rw [← disintegrate_weight L a x, ← disintegrate_weight R b y]
    ring
  change ((independent L R).map ((fun p => (p.1,(p.2.1 + p.2.2))) ∘ e)) = _
  rw [StdSimplex.map_comp,he,map_joint_output w F (fun p : G × G => p.1 + p.2)]
  simp only [F,independent_sum_map,w]

def crossDistance (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G)) : ℝ :=
  posteriorCost (fun P => posteriorCost (fun Q => ruzsaDistance P Q) R) L

theorem crossDistance_sum (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G)) :
    crossDistance L R = ∑ p : α × β, (independent (firstMarginal L) (firstMarginal R)).weights p *
      ruzsaDistance (conditioned L p.1) (conditioned R p.2) := by
  simp [crossDistance,posteriorCost,Fintype.sum_prod_type,independent,Finset.mul_sum,mul_assoc]

theorem crossDistance_formula (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G)) :
    crossDistance L R = posteriorCost entropy (labelledSum L R) -
      (posteriorCost entropy L + posteriorCost entropy R)/2 := by
  rw [crossDistance_sum,labelledSum_joint,posteriorCost_joint]
  unfold ruzsaDistance meanCost posteriorCost
  simp only [mul_sub,← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div]
  rw [independent_mean _ _ (fun i => entropy (conditioned L i)) (fun i => entropy (conditioned R i))]

end
end MartonPFR

module

public import MartonPFR.CodeEquivalence


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α β κ ι G B D : Type} [Fintype κ] [Fintype α] [Fintype β] [Fintype ι]
  [Fintype G] [Fintype B] [Fintype D]

/-- Restricting independent inputs to disjoint coordinate blocks gives an
independent pair, for arbitrary finite alphabets and input distributions. -/
theorem disjoint_input_laws (f : α ↪ ι) (g : β ↪ ι) (h : ∀ i j, f i ≠ g j)
    (P : ι → StdSimplex ℝ G) :
    (independentInputs P).map (fun x => (x ∘ f,x ∘ g)) =
      independent (independentInputs fun i => P (f i)) (independentInputs fun j => P (g j)) := by
  let u : α ⊕ β ↪ ι := ⟨Sum.elim f g, by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (f.injective he)
    · exact (h a b he).elim
    · exact (h b a he.symm).elim
    · exact congrArg Sum.inr (g.injective he)⟩
  have H := selectedInputs u P
  let e := Equiv.sumArrowEquivProdArrow α β G
  have K := congrArg (StdSimplex.map (R := ℝ) e) H
  rw [← StdSimplex.map_comp] at K
  have hu : (fun i => P (u i)) = Sum.elim (fun i => P (f i)) (fun j => P (g j)) := by
    funext z
    cases z <;> rfl
  rw [hu] at K
  exact K.trans (independentInputs_product _ _)

theorem disjoint_observations (f : α ↪ ι) (g : β ↪ ι) (h : ∀ i j, f i ≠ g j)
    (P : ι → StdSimplex ℝ G) (a : (α → G) → B) (b : (β → G) → D) :
    (independentInputs P).map (fun x => (a (x ∘ f),b (x ∘ g))) =
      independent ((independentInputs (fun i => P (f i))).map a) ((independentInputs (fun j => P (g j))).map b) := by
  rw [← map_independent, ← disjoint_input_laws f g h P, ← StdSimplex.map_comp]
  rfl

theorem entropy_disjoint_observations (f : α ↪ ι) (g : β ↪ ι) (h : ∀ i j, f i ≠ g j)
    (P : ι → StdSimplex ℝ G) (a : (α → G) → B) (b : (β → G) → D) :
    entropy ((independentInputs P).map (fun x => (a (x ∘ f),b (x ∘ g)))) =
      entropy ((independentInputs (fun i => P (f i))).map a) + entropy ((independentInputs (fun j => P (g j))).map b) := by
  rw [disjoint_observations f g h,entropy_independent]

/-- A random variable independent of the existing label and its output can be
included in that label without changing any posterior average. -/
theorem posteriorCost_independent_label (P : StdSimplex ℝ (α × G)) (Q : StdSimplex ℝ β)
    (τ : StdSimplex ℝ G → ℝ) :
    posteriorCost τ ((independent P Q).map (fun p => ((p.1.1,p.2),p.1.2))) = posteriorCost τ P := by
  let e : ((α × G) × β) ≃ ((α × β) × G) :=
    (Equiv.prodAssoc α G β).trans (((Equiv.refl α).prodCongr (Equiv.prodComm G β)).trans (Equiv.prodAssoc α β G).symm)
  let J := (independent P Q).map e
  have H (a : α) (b : β) (v : G) : J.weights ((a,b),v) = P.weights (a,v)*Q.weights b := by
    change ((independent P Q).map e).weights _ = _
    rw [reindex_map_equiv]
    rfl
  have hf (a : α) (b : β) : (firstMarginal J).weights (a,b) = (firstMarginal P).weights a * Q.weights b := by
    simp only [firstMarginal,lawOfWeights_apply,H,← Finset.sum_mul]
  change posteriorCost τ J = _
  unfold posteriorCost
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a, ∑ b, (firstMarginal P).weights a * τ (conditioned P a) * Q.weights b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [hf]
      rcases (mul_nonneg ((firstMarginal P).weights_nonneg a) (Q.weights_nonneg b)).eq_or_lt with hz | hp
      · rw [← hz, zero_mul, mul_right_comm, ← hz, zero_mul]
      · have hc : conditioned J (a,b) = conditioned P a := by
          ext v
          apply mul_left_cancel₀ hp.ne'
          rw [← hf,disintegrate_weight,H,hf,mul_right_comm,disintegrate_weight]
        rw [hc,mul_right_comm]
    _ = _ := by simp [← Finset.mul_sum]

end
end MartonPFR

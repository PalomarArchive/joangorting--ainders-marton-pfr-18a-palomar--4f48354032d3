module

public import MartonPFR.Tensor


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

theorem supported_first {P Q : StdSimplex ℝ (α × β)} (h : supportedBy P Q) :
    supportedBy (firstMarginal P) (firstMarginal Q) := by
  intro i hi
  change 0 < ∑ y, P.weights (i,y) at hi
  obtain ⟨y, _, hy⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ => P.weights_nonneg (i,z)).mp hi
  exact (h (i,y) hy).trans_le (Finset.single_le_sum (fun z _ => Q.weights_nonneg (i,z)) (Finset.mem_univ y))

theorem supported_conditioned {P Q : StdSimplex ℝ (α × β)} (h : supportedBy P Q)
    (i : α) (hi : 0 < (firstMarginal P).weights i) :
    supportedBy (conditioned P i) (conditioned Q i) := by
  intro y hy
  have hp := mul_pos hi hy
  rw [disintegrate_weight] at hp
  have hq := h (i,y) hp
  rw [← disintegrate_weight Q i y] at hq
  exact pos_of_mul_pos_right hq ((firstMarginal Q).weights_nonneg _)

/-- Finite KL chain rule, including zero-probability fibres. -/
theorem klSum_chain {P Q : StdSimplex ℝ (α × β)} (h : supportedBy P Q) :
    klSum P Q = klSum (firstMarginal P) (firstMarginal Q) +
      ∑ i, (firstMarginal P).weights i * klSum (conditioned P i) (conditioned Q i) := by
  have term (i : α) (y : β) :
      P.weights (i,y) * (Real.log (P.weights (i,y)) - Real.log (Q.weights (i,y))) =
      P.weights (i,y) * (Real.log ((firstMarginal P).weights i) - Real.log ((firstMarginal Q).weights i)) +
      (firstMarginal P).weights i * ((conditioned P i).weights y *
        (Real.log ((conditioned P i).weights y) - Real.log ((conditioned Q i).weights y))) := by
    rcases (P.weights_nonneg (i,y)).eq_or_lt with hz | hp
    · rw [← mul_assoc, disintegrate_weight, ← hz]
      ring
    · have hp' := hp
      have hq := h _ hp
      rw [← disintegrate_weight P i y] at hp'
      rw [← disintegrate_weight Q i y] at hq
      have hp₁ := pos_of_mul_pos_left hp' ((conditioned P i).weights_nonneg _)
      have hp₂ := pos_of_mul_pos_right hp' ((firstMarginal P).weights_nonneg _)
      have hq₁ := pos_of_mul_pos_left hq ((conditioned Q i).weights_nonneg _)
      have hq₂ := pos_of_mul_pos_right hq ((firstMarginal Q).weights_nonneg _)
      rw [← disintegrate_weight P i y, ← disintegrate_weight Q i y,
        Real.log_mul hp₁.ne' hp₂.ne', Real.log_mul hq₁.ne' hq₂.ne']
      ring
  unfold klSum
  rw [Fintype.sum_prod_type]
  simp_rw [term, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rfl

theorem klSum_product (F P : StdSimplex ℝ α) (G Q : StdSimplex ℝ β)
    (h₁ : supportedBy F P) (h₂ : supportedBy G Q) :
    klSum (independent F G) (independent P Q) = klSum F P + klSum G Q := by
  have term (x : α) (y : β) :
      (F.weights x * G.weights y) * (Real.log (F.weights x * G.weights y) -
        Real.log (P.weights x * Q.weights y)) =
      (F.weights x * (Real.log (F.weights x) - Real.log (P.weights x))) * G.weights y +
      F.weights x * (G.weights y * (Real.log (G.weights y) - Real.log (Q.weights y))) := by
    rcases (F.weights_nonneg x).eq_or_lt with h | hf
    · simp [← h]
    rcases (G.weights_nonneg y).eq_or_lt with h | hg
    · simp [← h]
    rw [Real.log_mul hf.ne' hg.ne', Real.log_mul (h₁ x hf).ne' (h₂ y hg).ne']
    ring
  simp only [klSum, independent, lawOfWeights_apply, Fintype.sum_prod_type]
  simp_rw [term, Finset.sum_add_distrib]
  simp [← Finset.mul_sum, ← Finset.sum_mul]

end
end MartonPFR

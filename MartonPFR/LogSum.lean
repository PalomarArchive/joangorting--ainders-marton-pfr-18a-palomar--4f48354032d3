module

public import MartonPFR.Projection


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

theorem log_sum_inequality (a b : α → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, 0 < a i → 0 < b i) :
    (∑ i, a i) * (Real.log (∑ i, a i) - Real.log (∑ i, b i)) ≤
      ∑ i, a i * (Real.log (a i) - Real.log (b i)) := by
  let A := ∑ i, a i
  let B := ∑ i, b i
  have ha0 : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  rcases ha0.eq_or_lt with hA | hA
  · have H (i : α) : a i = 0 := by
      apply le_antisymm _ (ha _)
      exact (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ _)).trans_eq hA.symm
    simp [H]
  have hB : 0 < B := by
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg fun j _ => ha j).mp hA
    exact (hab i hi).trans_le (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i))
  have term (i : α) :
      a i - A * (b i / B) ≤
        a i * (Real.log (a i) - Real.log (b i)) -
          a i * (Real.log A - Real.log B) := by
    rcases (ha i).eq_or_lt with hi | hi
    · rw [← hi]
      simp [mul_nonneg hA.le (div_nonneg (hb i) hB.le)]
    · have hbi := hab i hi
      have g := gibbs_term (div_nonneg hi.le hA.le) (div_nonneg hbi.le hB.le)
        (fun _ => div_pos hbi hB)
      rw [Real.log_div hi.ne' hA.ne', Real.log_div hbi.ne' hB.ne'] at g
      have g' := mul_le_mul_of_nonneg_left g hA.le
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hA.ne'] at g'
      linarith
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul] at H
  change A - A * (B / B) ≤ _ - A * (Real.log A - Real.log B) at H
  rw [div_self hB.ne', mul_one, sub_self] at H
  exact sub_nonneg.mp H

theorem mixture_supported (w : StdSimplex ℝ α) (P Q : α → StdSimplex ℝ β)
    (h : ∀ i, supportedBy (P i) (Q i)) : supportedBy (mixture w P) (mixture w Q) := by
  intro x hx
  change 0 < ∑ i, w.weights i * (P i).weights x at hx
  change 0 < ∑ i, w.weights i * (Q i).weights x
  have nonneg (i : α) := mul_nonneg (w.weights_nonneg i) ((P i).weights_nonneg x)
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => nonneg j)).mp hx
  have hw := pos_of_mul_pos_left hi ((P i).weights_nonneg x)
  have hp := pos_of_mul_pos_right hi (w.weights_nonneg i)
  exact (mul_pos hw (h i x hp)).trans_le (Finset.single_le_sum
    (fun j _ => mul_nonneg (w.weights_nonneg j) ((Q j).weights_nonneg x)) (Finset.mem_univ i))

theorem klSum_mixture_le (w : StdSimplex ℝ α) (P Q : α → StdSimplex ℝ β)
    (h : ∀ i, supportedBy (P i) (Q i)) :
    klSum (mixture w P) (mixture w Q) ≤ ∑ i, w.weights i * klSum (P i) (Q i) := by
  simp only [klSum, mixture, lawOfWeights_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  apply le_trans (log_sum_inequality _ _
    (fun i => mul_nonneg (w.weights_nonneg i) ((P i).weights_nonneg x))
    (fun i => mul_nonneg (w.weights_nonneg i) ((Q i).weights_nonneg x)) ?_)
  · apply Finset.sum_le_sum
    intro i _
    rcases (w.weights_nonneg i).eq_or_lt with hw | hw
    · simp [← hw]
    rcases ((P i).weights_nonneg x).eq_or_lt with hp | hp
    · simp [← hp]
    rw [Real.log_mul hw.ne' hp.ne', Real.log_mul hw.ne' (h i x hp).ne']
    exact le_of_eq (by ring)
  · intro i hi
    exact mul_pos (pos_of_mul_pos_left hi ((P i).weights_nonneg x))
      (h i x (pos_of_mul_pos_right hi (w.weights_nonneg i)))

/-- The gap for a common reference is exactly the entropy gained by mixing the laws. -/
theorem klSum_mixture_identity (w : StdSimplex ℝ α) (P : α → StdSimplex ℝ β) (Q : StdSimplex ℝ β) :
    ∑ i, w.weights i * klSum (P i) Q + ∑ i, w.weights i * entropy (P i) =
      klSum (mixture w P) Q + entropy (mixture w P) := by
  have cross (F : StdSimplex ℝ β) :
      klSum F Q + entropy F = -∑ x, F.weights x * Real.log (Q.weights x) := by
    simp only [klSum, entropy, Real.negMulLog_def, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [← Finset.sum_add_distrib, cross]
  simp_rw [← mul_add, cross]
  simp only [mixture, lawOfWeights_apply, Finset.sum_mul, mul_neg,
    Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.mul_sum, mul_assoc]

end
end MartonPFR

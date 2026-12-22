module

public import MartonPFR.Stability


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem admissible_halfEntropy : Admissible (fun F : StdSimplex ℝ G => entropy F / 2) where
  shift := by intros; rw [entropy_translate]
  reveal := by
    intro ι _ w F
    simp only [meanCost, ← mul_div_assoc, ← Finset.sum_div, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [abs_of_nonpos (sub_nonpos.mpr (entropy_mixture w F))]
    ring_nf
    exact le_rfl

theorem entropy_of_dominated (P Q : StdSimplex ℝ G) {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1)
    (dom : ∀ x, m * P.weights x ≤ Q.weights x) :
    |entropy P - entropy Q| ≤
      2 * (1-m) * Real.log (Fintype.card G) + 2 * Real.log 2 := by
  have hol : m ≤ overlap P Q := by
    calc
      _ = ∑ x, m * P.weights x := by rw [← Finset.mul_sum, P.total_of_fintype, mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => le_min (mul_le_of_le_one_left (P.weights_nonneg x) hm.2) (dom x))
  have hl : 0 ≤ Real.log (Fintype.card G) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := G))
  obtain ⟨hlap,huap⟩ := overlap_bounds P Q
  have H := admissible_halfEntropy.stability P Q
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at H
  have hprob : 1-overlap P Q ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbin := entropy_le_log_card (bernoulli _ hprob) Finset.univ Finset.univ_nonempty (by simp)
  rw [entropy_bernoulli, sub_sub_cancel] at hbin
  simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat] at hbin
  have hcost := mul_le_mul_of_nonneg_right (sub_le_sub_left hol 1) hl
  linarith

theorem convolve_dominated (P Q : StdSimplex ℝ G) {m : ℝ} (hm : 0 ≤ m)
    (dom : ∀ x, m * P.weights x ≤ Q.weights x) (z : G) :
    m^2 * (convolve P P).weights z ≤ (convolve Q Q).weights z := by
  simp only [convolve, lawOfWeights_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  calc
    _ = (m * P.weights x) * (m * P.weights (z-x)) := by ring
    _ ≤ _ := mul_le_mul (dom x) (dom (z-x)) (mul_nonneg hm (P.weights_nonneg _)) (Q.weights_nonneg x)

end
end MartonPFR

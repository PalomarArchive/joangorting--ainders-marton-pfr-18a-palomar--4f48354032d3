module

public import MartonPFR.Powers
public import MartonPFR.Stability


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α G : Type} [Fintype α] [Fintype G]

def eventMass (P : StdSimplex ℝ α) (E : Finset α) : ℝ := ∑ x ∈ E, P.weights x

theorem eventMass_le_one (P : StdSimplex ℝ α) (E : Finset α) : eventMass P E ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
    (fun x _ _ => P.weights_nonneg x)).trans_eq P.total_of_fintype

def eventLaw (P : StdSimplex ℝ α) (E : Finset α) (h : 0 < eventMass P E) : StdSimplex ℝ α :=
  lawOfWeights (fun x => if x ∈ E then P.weights x / eventMass P E else 0)
    (fun x => by split_ifs; exact div_nonneg (P.weights_nonneg x) h.le; exact le_rfl)
    (by
      simp only [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
      exact div_self h.ne')

theorem eventLaw_le (P : StdSimplex ℝ α) (E : Finset α) (h : 0 < eventMass P E) (x : α) :
    eventMass P E * (eventLaw P E h).weights x ≤ P.weights x := by
  by_cases hx : x ∈ E
  · simp [eventLaw, hx, mul_div_cancel₀ _ h.ne']
  · simp [eventLaw, hx]

def typical (P Q : StdSimplex ℝ α) (ε : ℝ) (n : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter (fun x =>
    (∑ i, (Real.log (P.weights (x i)) - Real.log (Q.weights (x i)) - klSum P Q)) ≤ n*ε)

def likelihoodVariance (P Q : StdSimplex ℝ α) : ℝ :=
  ∑ x, P.weights x * (Real.log (P.weights x) - Real.log (Q.weights x) - klSum P Q)^2

/-- Finite Chebyshev bound for an independent product, with the factor of `n` cleared. -/
theorem typical_complement (P Q : StdSimplex ℝ α) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    (1 - eventMass (powerLaw n P) (typical P Q ε n)) * n ≤ likelihoodVariance P Q / ε^2 := by
  let f := fun x => Real.log (P.weights x) - Real.log (Q.weights x) - klSum P Q
  let U := powerLaw n P
  let E := typical P Q ε n
  let V := likelihoodVariance P Q
  have hc : ∑ x, P.weights x * f x = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
    unfold klSum
    simp [mul_sub, Finset.sum_sub_distrib]
  have var := (power_centered_moments P f hc n).2
  change (∑ x, U.weights x * (∑ i, f (x i))^2) = n*V at var
  have prob : ∑ x, (if x ∈ E then 0 else U.weights x) = 1 - eventMass U E := by
    rw [← U.total_of_fintype]
    unfold eventMass
    rw [show (∑ x ∈ E, U.weights x) = ∑ x, if x ∈ E then U.weights x else 0 by simp]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ∈ E <;> simp [h]
  have H : (1-eventMass U E)*(n*ε)^2 ≤ (n:ℝ)*V := by
    rw [← prob, Finset.sum_mul, ← var]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ E
    · simp [hx, mul_nonneg (U.weights_nonneg _) (sq_nonneg _)]
    · have hlt : n*ε < ∑ i, f (x i) := lt_of_not_ge (fun H => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩))
      rw [ite_eq_right hx]
      apply mul_le_mul_of_nonneg_left _ (U.weights_nonneg _)
      exact pow_le_pow_left₀ (by positivity) hlt.le _
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change (1-eventMass U E)*n ≤ V / ε^2
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    _ = (1-eventMass U E)*(n*ε)^2 := by ring
    _ ≤ _ := H

/-- On the retained event, the likelihood ratio grows at most exponentially in its
mean plus `ε`. The renormalization is made explicit. -/
theorem typical_domination (P Q : StdSimplex ℝ α) (hs : supportedBy P Q) (ε : ℝ) (n : ℕ)
    (h : 0 < eventMass (powerLaw n P) (typical P Q ε n)) (x : Fin n → α) :
    (eventLaw (powerLaw n P) (typical P Q ε n) h).weights x ≤
      (Real.exp (n*(klSum P Q + ε)) / eventMass (powerLaw n P) (typical P Q ε n)) *
        (powerLaw n Q).weights x := by
  let m := eventMass (powerLaw n P) (typical P Q ε n)
  by_cases he : x ∈ typical P Q ε n
  · simp only [eventLaw, lawOfWeights_apply, ite_eq_left he]
    rw [show Real.exp (n*(klSum P Q+ε)) / m * (powerLaw n Q).weights x =
        (Real.exp (n*(klSum P Q+ε)) * (powerLaw n Q).weights x)/m by ring]
    apply div_le_div_of_nonneg_right _ h.le
    rcases ((powerLaw n P).weights_nonneg x).eq_or_lt with hz | hp
    · rw [← hz]; exact mul_nonneg (Real.exp_pos _).le ((powerLaw n Q).weights_nonneg _)
    · have hpi (i : Fin n) : 0 < P.weights (x i) := by
        apply lt_of_le_of_ne (P.weights_nonneg _)
        intro hz
        exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)
      have hqi (i : Fin n) := hs (x i) (hpi i)
      have hq : 0 < (powerLaw n Q).weights x := Finset.prod_pos (s := Finset.univ) (fun i _ => hqi i)
      apply (Real.log_le_log_iff hp (mul_pos (Real.exp_pos _) hq)).mp
      rw [Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp,
        powerLaw_weight, powerLaw_weight, Real.log_prod (fun i _ => (hpi i).ne'),
        Real.log_prod (fun i _ => (hqi i).ne')]
      have H := (Finset.mem_filter.mp he).2
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at H
      linarith
  · simp only [eventLaw, lawOfWeights_apply, ite_eq_right he]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le h.le) ((powerLaw n Q).weights_nonneg _)

end
end MartonPFR

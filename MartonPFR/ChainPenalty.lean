module

public import MartonPFR.Coarsening
public import MartonPFR.Seeds


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {ι G N : Type} [Fintype ι] [Fintype G] [AddCommGroup G] [Fintype N] [AddCommGroup N]

def chainCost (τ : StdSimplex ℝ G → ℝ) (σ : StdSimplex ℝ N → ℝ)
    (F : StdSimplex ℝ (G × N)) : ℝ := τ (firstMarginal F) + posteriorCost σ F

def mixedJoint (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ (G × N)) :
    StdSimplex ℝ ((ι × G) × N) := reindex (joint w F) (Equiv.prodAssoc ι G N)

omit [AddCommGroup G] [AddCommGroup N] in
theorem mixed_weight (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ (G × N)) (i : ι) (x : G) (y : N) :
    (mixedJoint w F).weights ((i,x),y) = w.weights i * (F i).weights (x,y) := rfl

omit [AddCommGroup G] [AddCommGroup N] in
theorem mixed_first (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ (G × N)) (i : ι) (x : G) :
    (firstMarginal (mixedJoint w F)).weights (i,x) = w.weights i * (firstMarginal (F i)).weights x := by
  simp [firstMarginal, mixed_weight, Finset.mul_sum]

omit [AddCommGroup G] [AddCommGroup N] in
theorem mixed_coarse (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ (G × N)) :
    (mixedJoint w F).map (fun p => (p.1.2,p.2)) = mixture w F := by
  ext ⟨x,y⟩
  rw [map_weight]
  simp [Fintype.sum_prod_type, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel, mixed_weight, mixture]

omit [AddCommGroup G] [AddCommGroup N] in
theorem mixed_posteriorCost (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ (G × N))
    (σ : StdSimplex ℝ N → ℝ) :
    posteriorCost σ (mixedJoint w F) = meanCost (posteriorCost σ) w F := by
  unfold posteriorCost meanCost
  rw [Fintype.sum_prod_type]
  simp_rw [mixed_first, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  rcases (mul_nonneg (w.weights_nonneg i) ((firstMarginal (F i)).weights_nonneg x)).eq_or_lt with hz | hp
  · simp [← hz]
  · have eqn : conditioned (mixedJoint w F) (i,x) = conditioned (F i) x := by
      ext y
      apply mul_left_cancel₀ hp.ne'
      calc
        _ = (mixedJoint w F).weights ((i,x),y) := by rw [← mixed_first, disintegrate_weight]
        _ = _ := by rw [mixed_weight, mul_assoc, disintegrate_weight]
    rw [eqn]

omit [AddCommGroup G] [AddCommGroup N] in
theorem first_mixture (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ (G × N)) :
    firstMarginal (mixture w F) = mixture w (fun i => firstMarginal (F i)) := by
  ext x
  simp only [firstMarginal, mixture, lawOfWeights_apply]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

omit [AddCommGroup G] [AddCommGroup N] in
theorem posterior_potential (σ : StdSimplex ℝ N → ℝ) (F : StdSimplex ℝ (G × N)) :
    posteriorCost (potential σ) F = 2 * posteriorCost σ F + posteriorCost entropy F := by
  unfold posteriorCost potential
  simp_rw [mul_add, mul_left_comm _ (2:ℝ), Finset.sum_add_distrib, ← Finset.mul_sum]

theorem chainCost_reveal {τ : StdSimplex ℝ G → ℝ} {σ : StdSimplex ℝ N → ℝ} (hτ : Admissible τ)
    (hσ : Admissible σ) (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ (G × N)) :
    |meanCost (chainCost τ σ) w F - chainCost τ σ (mixture w F)| ≤
      (entropy (mixture w F) - meanCost entropy w F)/2 := by
  let M := mixture w F
  let B := fun i => firstMarginal (F i)
  have hc := hσ.coarsening_rows (mixedJoint w F) Prod.snd
  dsimp only at hc
  rw [mixed_coarse, mixed_posteriorCost, mixed_posteriorCost] at hc
  have H (Q : StdSimplex ℝ (G × N)) : entropy Q = entropy (firstMarginal Q) + posteriorCost entropy Q :=
    entropy_chain Q
  have hh (a : StdSimplex ℝ G → ℝ) (d : StdSimplex ℝ N → ℝ) :
      meanCost (chainCost a d) w F = meanCost a w B + meanCost (posteriorCost d) w F := by
    simp [meanCost,chainCost,B,mul_add,Finset.sum_add_distrib]
  have e₁ : meanCost entropy w F = meanCost entropy w B + meanCost (posteriorCost entropy) w F := by
    have eq (Q : StdSimplex ℝ (G × N)) : entropy Q = chainCost entropy entropy Q := H Q
    calc
      _ = meanCost (chainCost entropy entropy) w F := by unfold meanCost; simp_rw [eq]
      _ = _ := hh _ _
  have e₂ : meanCost (posteriorCost (potential σ)) w F =
      2 * meanCost (posteriorCost σ) w F + meanCost (posteriorCost entropy) w F := by
    simp only [meanCost, posterior_potential, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_left_comm _ (2:ℝ), ← Finset.mul_sum]
  obtain ⟨l₁,u₁⟩ := abs_le.mp (hτ.reveal w B)
  have hf : mixture w B = firstMarginal M := (first_mixture w F).symm
  rw [hf] at l₁ u₁
  rw [e₂, posterior_potential] at hc
  rw [hh, e₁, abs_le]
  change 0 ≤ 2*posteriorCost σ M + posteriorCost entropy M - _ ∧ _ ≤ _ at hc
  obtain ⟨hl,hu⟩ := hc
  change _ ≤ 2*(posteriorCost entropy M - _) at hu
  change _ ≤ _ - chainCost τ σ M ∧ _ - chainCost τ σ M ≤ _
  unfold chainCost
  have hM := H M
  constructor <;> linarith

theorem first_translate (F : StdSimplex ℝ (G × N)) (t : G × N) :
    firstMarginal (translate F t) = translate (firstMarginal F) t.1 := by
  ext x
  simp only [firstMarginal, lawOfWeights_apply, translate_weight]
  exact Equiv.sum_comp (Equiv.subRight t.2) (fun y => F.weights (x-t.1,y))

theorem posterior_translate (F : StdSimplex ℝ (G × N)) (t : G × N)
    (σ : StdSimplex ℝ N → ℝ) (hσ : Admissible σ) : posteriorCost σ (translate F t) = posteriorCost σ F := by
  unfold posteriorCost
  rw [first_translate]
  calc
    _ = ∑ x, (firstMarginal F).weights (x-t.1) * σ (conditioned F (x-t.1)) := by
      apply Finset.sum_congr rfl
      intro x _
      rcases ((firstMarginal F).weights_nonneg (x-t.1)).eq_or_lt with hz | hp
      · simp [← hz]
      · have he : conditioned (translate F t) x = translate (conditioned F (x-t.1)) t.2 := by
          ext y
          apply mul_left_cancel₀ hp.ne'
          have H := disintegrate_weight (translate F t) x y
          rw [first_translate] at H
          exact H.trans (disintegrate_weight F (x-t.1) (y-t.2)).symm
        rw [he, hσ.shift, translate_weight]
    _ = _ := Equiv.sum_comp (Equiv.subRight t.1) (fun x => (firstMarginal F).weights x * σ (conditioned F x))

theorem admissible_chainCost {τ : StdSimplex ℝ G → ℝ} {σ : StdSimplex ℝ N → ℝ} (hτ : Admissible τ)
    (hσ : Admissible σ) : Admissible (chainCost τ σ) where
  shift := by intro F t; rw [chainCost, first_translate, hτ.shift, posterior_translate F t σ hσ]; rfl
  reveal := chainCost_reveal hτ hσ

end
end MartonPFR

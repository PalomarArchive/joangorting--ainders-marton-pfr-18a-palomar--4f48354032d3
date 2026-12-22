module

public import MartonPFR.KLSymmetrization


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {ι G : Type} [Fintype ι] [Fintype G] [AddCommGroup G]

def cyclicA (J : StdSimplex ℝ (G × G)) : StdSimplex ℝ G := J.map Prod.snd
def cyclicB (J : StdSimplex ℝ (G × G)) : StdSimplex ℝ G := J.map (fun p => p.1+p.2)

omit [AddCommGroup G] in
theorem cyclicA_fibres (J : StdSimplex ℝ (G × G)) :
    cyclicA J = mixture (firstMarginal J) (conditioned J) := by
  have H := map_joint (firstMarginal J) (conditioned J) (fun _ x => x)
  simp only [joint_conditioned] at H
  change cyclicA J = mixture (firstMarginal J) (fun i => (conditioned J i).map id) at H
  simpa only [StdSimplex.map_id] using H

theorem cyclicB_fibres (J : StdSimplex ℝ (G × G)) :
    cyclicB J = mixture (firstMarginal J) (fun c => translate (conditioned J c) c) := by
  have H := map_joint (firstMarginal J) (conditioned J) (fun c x => c+x)
  simp only [joint_conditioned,map_shift] at H
  exact H

theorem cyclicX_law (J : StdSimplex ℝ (G × G)) :
    cyclicX (firstMarginal J) (conditioned J) = entropy (cyclicA J) + entropy (cyclicB J) - entropy J := by
  rw [cyclicX,← cyclicA_fibres,← cyclicB_fibres,entropy_chain J]
  unfold meanCost
  ring

theorem cyclicS_law (J : StdSimplex ℝ (G × G)) :
    cyclicS (firstMarginal J) (conditioned J) =
      entropy (cyclicA J) + entropy (cyclicB J) + 2*entropy (firstMarginal J) - 2*entropy J := by
  rw [cyclicS,← cyclicA_fibres,← cyclicB_fibres,entropy_chain J]
  unfold meanCost
  ring

theorem cyclic_comparison_on_fibres (τ : StdSimplex ℝ G → ℝ) (M a b : ℝ)
    (license : ∀ (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G),
      M ≤ 2 * meanCost τ w F + a*cyclicX w F + b*cyclicS w F)
    (p : StdSimplex ℝ ι) (J : ι → StdSimplex ℝ (G × G)) :
    let A := entropy (joint p (fun i => cyclicA (J i)))
    let B := entropy (joint p (fun i => cyclicB (J i)))
    let C := entropy (joint p (fun i => firstMarginal (J i)))
    let T := entropy (joint p J)
    M ≤ 2 * (∑ i, p.weights i * posteriorCost τ (J i)) +
      a * (A+B-T-entropy p) + b * (2*C+A+B-2*T-2*entropy p) := by
  have Ch (i : ι) := license (firstMarginal (J i)) (conditioned (J i))
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (Ch i) (p.weights_nonneg i)
  rw [← Finset.sum_mul, p.total_of_fintype,one_mul] at H
  simp_rw [cyclicX_law,cyclicS_law] at H
  have weighted (c : ℝ) (f : ι → ℝ) : (∑ i, p.weights i * (c*f i)) = c * ∑ i, p.weights i * f i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,weighted] at H
  dsimp only
  simp only [entropy_joint,posteriorCost]
  unfold meanCost at H
  linarith

end
end MartonPFR

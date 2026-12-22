module

public import MartonPFR.Exchangeable


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {ι G : Type} [Fintype ι] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem expectation_le_add (w : StdSimplex ℝ ι) {f g : ι → ℝ} {a : ℝ} (h : ∀ i, f i ≤ g i+a) :
    (∑ i, w.weights i * f i) ≤ (∑ i, w.weights i * g i)+a := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (w.weights_nonneg i))
  simpa only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,StdSimplex.total_of_fintype,one_mul] using H

omit [Module (ZMod 2) G] in
theorem meanCost_chain_product (τ : StdSimplex ℝ G → ℝ) (w : StdSimplex ℝ ι)
    (F : ι → StdSimplex ℝ G) (n : ℕ) :
    meanCost (chainPower τ n) (powerLaw n w) (productFamily F) = n * meanCost τ w F := by
  unfold meanCost
  simp_rw [chainPower_productFamily]
  exact sum_expectation_powerLaw w (fun i => τ (F i)) n

omit [Module (ZMod 2) G] [AddCommGroup G] in
theorem meanEntropy_product (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) (n : ℕ) :
    meanCost entropy (powerLaw n w) (productFamily F) = n * meanCost entropy w F := by
  unfold meanCost
  simp_rw [entropy_productFamily]
  exact sum_expectation_powerLaw w (fun i => entropy (F i)) n

omit [Module (ZMod 2) G] in
theorem symmetrized_product_cost {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (n : ℕ) :
    meanCost (chainPower τ n) (powerLaw n w) (symmetrizedKernel (productFamily F)) ≤
      n * meanCost τ w F + entropy fairBit/2 := by
  rw [← meanCost_chain_product]
  exact expectation_le_add _ (symmetrizedKernel_cost (admissible_chainPower h n) _)

omit [Module (ZMod 2) G] in
theorem symmetrized_product_laws (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (n : ℕ) :
    mixture (powerLaw n w) (symmetrizedKernel (productFamily F)) =
      averageLaw (powerLaw n (mixture w F)) (powerLaw n (mixture w fun c => translate (F c) c)) := by
  unfold symmetrizedKernel
  simp_rw [← productFamily_translate]
  rw [mixture_averageLaw,mixture_productFamily,mixture_productFamily]

theorem symmetrized_product_charges (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (n : ℕ) :
    let S := symmetrizedKernel (productFamily F)
    cyclicX (powerLaw n w) S ≤ n * cyclicX w F + 2 * entropy fairBit ∧
    cyclicS (powerLaw n w) S ≤ n * cyclicS w F + 2 * entropy fairBit := by
  let S := symmetrizedKernel (productFamily F (n := n))
  have HL := (entropy_averageLaw (powerLaw n (mixture w F)) (powerLaw n (mixture w fun c => translate (F c) c))).2
  rw [← symmetrized_product_laws,entropy_powerLaw,entropy_powerLaw] at HL
  have HL' : n * meanCost entropy w F ≤ meanCost entropy (powerLaw n w) S := by
    rw [← meanEntropy_product]
    exact Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (symmetrizedKernel_entropy (productFamily F) i).1 ((powerLaw n w).weights_nonneg i))
  change cyclicX (powerLaw n w) S ≤ _ ∧ cyclicS (powerLaw n w) S ≤ _
  unfold cyclicX cyclicS
  have hi : (fun c => translate (S c) c) = S := funext (symmetrizedKernel_invariant _)
  rw [hi,entropy_powerLaw]
  change entropy (mixture (powerLaw n w) S) ≤ _ at HL
  constructor <;> linarith

/-- A cyclic comparison on posterior laws invariant under their label gives the
same coefficients for every cyclic triple. The single random bit is shared by
all coordinates of the product. -/
theorem admissible_cyclic_symmetrization {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (comparison : ∀ n (w' : StdSimplex ℝ (Fin n → G)) (Q : (Fin n → G) → StdSimplex ℝ (Fin n → G)),
      (∀ c, translate (Q c) c = Q c) →
      minimumCost (chainPower τ n) ≤ 2 * meanCost (chainPower τ n) w' Q + a*cyclicX w' Q + b*cyclicS w' Q) :
    minimumCost τ ≤ 2*meanCost τ w F + a*cyclicX w F + b*cyclicS w F := by
  apply slope_le (N := 0) (c := (1+2*a+2*b)*entropy fairBit)
  intro n _
  let W := powerLaw n w
  let S := symmetrizedKernel (productFamily F (n := n))
  have cmp := comparison n W S (symmetrizedKernel_invariant _)
  rw [minimumCost_chainPower h] at cmp
  obtain ⟨hu,hv⟩ := symmetrized_product_charges w F n
  have U := mul_le_mul_of_nonneg_left hu ha
  have V := mul_le_mul_of_nonneg_left hv hb
  have K := symmetrized_product_cost h w F n
  change a * cyclicX W S ≤ _ at U
  change b * cyclicS W S ≤ _ at V
  change meanCost (chainPower τ n) W S ≤ _ at K
  linarith

end
end MartonPFR

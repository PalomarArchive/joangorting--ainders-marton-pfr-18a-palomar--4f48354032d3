module

public import MartonPFR.Symmetrization


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {ι G N : Type} [Fintype ι] [Fintype G] [AddCommGroup G] [Fintype N] [AddCommGroup N]

theorem convolve_map_equiv (e : G ≃+ N) (P T : StdSimplex ℝ G) :
    convolve (P.map e) (T.map e) = (convolve P T).map e := by
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective e.injective]
  change (∑ y, (P.map e).weights y * (T.map e).weights (e x-y)) = _
  rw [← Equiv.sum_comp e.toEquiv]
  change (∑ y, (P.map e).weights (e y) * (T.map e).weights (e x-e y)) = ∑ y, P.weights y * T.weights (x-y)
  simp only [← e.map_sub,StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective e.injective]

theorem klProjection_map_le (e : G ≃+ N) (P F : StdSimplex ℝ G) :
    klProjection (P.map e) (F.map e) ≤ klProjection P F := by
  apply le_csInf (values_nonempty _ _)
  rintro r ⟨T,hs,rfl⟩
  have H : supportedBy (F.map e) (convolve (P.map e) (T.map e)) := by
    rw [convolve_map_equiv]
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective e.injective] using hs x
  apply (klProjection_le H).trans_eq
  rw [convolve_map_equiv]
  exact klSum_equiv _ _ e.toEquiv

theorem klProjection_map_equiv (e : G ≃+ N) (P F : StdSimplex ℝ G) :
    klProjection (P.map e) (F.map e) = klProjection P F := by
  apply le_antisymm (klProjection_map_le e P F)
  have H := klProjection_map_le e.symm (P.map e) (F.map e)
  simpa only [← StdSimplex.map_comp,AddEquiv.symm_comp_self,StdSimplex.map_id] using H

omit [Fintype ι] in
theorem klProjection_productFamily (P : StdSimplex ℝ G) (F : ι → StdSimplex ℝ G) {n : ℕ} (a : Fin n → ι) :
    klProjection (powerLaw n P) (productFamily F a) = ∑ j, klProjection P (F (a j)) := by
  induction n with
  | zero =>
    have he : productFamily F a = powerLaw 0 P := by
      exact Subsingleton.elim _ _
    rw [he]
    simp
  | succ n ih =>
    rw [powerLaw_succ,productFamily_succ]
    change klProjection ((independent P (powerLaw n P)).map (consAddEquiv n))
      ((independent _ _).map (consAddEquiv n)) = _
    rw [klProjection_map_equiv,klProjection_independent,ih,Fin.sum_univ_succ]
    rfl

omit [Fintype ι] in
theorem klPenalty_productFamily (P : StdSimplex ℝ G) (F : ι → StdSimplex ℝ G) {n : ℕ} (a : Fin n → ι) :
    klPenalty (powerLaw n P) (productFamily F a) = ∑ j, klPenalty P (F (a j)) := by
  simp only [klPenalty,klProjection_productFamily,entropy_powerLaw,entropy_productFamily,
    Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem symmetrized_kl_cost (P : StdSimplex ℝ G) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (n : ℕ) :
    meanCost (klPenalty (powerLaw n P)) (powerLaw n w) (symmetrizedKernel (productFamily F)) ≤
      n * meanCost (klPenalty P) w F + entropy fairBit/2 := by
  have H : meanCost (klPenalty (powerLaw n P)) (powerLaw n w) (productFamily F) = n*meanCost (klPenalty P) w F := by
    unfold meanCost
    simp_rw [klPenalty_productFamily]
    exact sum_expectation_powerLaw w (fun i => klPenalty P (F i)) n
  rw [← H]
  exact expectation_le_add _ (symmetrizedKernel_cost (admissible_klPenalty _) _)

theorem kl_cyclic_symmetrization [Module (ZMod 2) G]
    (P w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (comparison : ∀ n (w' : StdSimplex ℝ (Fin n → G)) (Q : (Fin n → G) → StdSimplex ℝ (Fin n → G)),
      (∀ c, translate (Q c) c = Q c) →
      optimum (powerLaw n P) ≤ 2 * meanCost (klPenalty (powerLaw n P)) w' Q + a*cyclicX w' Q + b*cyclicS w' Q) :
    optimum P ≤ 2*meanCost (klPenalty P) w F + a*cyclicX w F + b*cyclicS w F := by
  apply slope_le (N := 0) (c := (1+2*a+2*b)*entropy fairBit)
  intro n _
  let W := powerLaw n w
  let S := symmetrizedKernel (productFamily F (n := n))
  have cmp := comparison n W S (symmetrizedKernel_invariant _)
  rw [optimum_powerLaw] at cmp
  obtain ⟨hu,hv⟩ := symmetrized_product_charges w F n
  have U := mul_le_mul_of_nonneg_left hu ha
  have V := mul_le_mul_of_nonneg_left hv hb
  have K := symmetrized_kl_cost P w F n
  change a * cyclicX W S ≤ _ at U
  change b * cyclicS W S ≤ _ at V
  change meanCost (klPenalty (powerLaw n P)) W S ≤ _ at K
  linarith

end
end MartonPFR

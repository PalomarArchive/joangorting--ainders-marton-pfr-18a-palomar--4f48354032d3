module

public import MartonPFR.PairObservationDistance


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section

def UniversalKL (b : ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] [AddCommGroup T] [Module (ZMod 2) T], KLSubgroupBound T b

variable {α β κ G : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype G] [AddCommGroup G]

theorem UniversalKL.labelled {b : ℝ} (h : UniversalKL b) (hb : 0 ≤ b) (P : StdSimplex ℝ G)
    [Module (ZMod 2) G] (J : StdSimplex ℝ (α × G)) :
    optimum P ≤ b * crossDistance J J + 2 * posteriorCost (klProjection P) J +
      posteriorCost entropy J - entropy P := by
  have K := ensemble_kl_transfer P (firstMarginal J) (conditioned J) hb
    (fun m n => (klBound_iff_optimum _).mp (h (Fin n → Fin m → G)))
  simpa only [crossDistance_sum,ensembleDistance,posteriorCost,meanCost] using K

def sumWeights (w : StdSimplex ℝ α) (v : StdSimplex ℝ β) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) : StdSimplex ℝ (α ⊕ β) :=
  lawOfWeights (Sum.elim (fun i => p*w.weights i) (fun j => q*v.weights j))
    (fun i => by cases i with
                 | inl i => exact mul_nonneg hp (w.weights_nonneg _)
                 | inr j => exact mul_nonneg hq (v.weights_nonneg _))
    (by simpa [Fintype.sum_sum_type,← Finset.mul_sum] using hs)

def mixedLabels (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) : StdSimplex ℝ ((α ⊕ β) × G) :=
  joint (sumWeights (firstMarginal L) (firstMarginal R) p q hp hq hs)
    (Sum.elim (conditioned L) (conditioned R))

omit [AddCommGroup G] in
theorem mixedLabels_cost (τ : StdSimplex ℝ G → ℝ) (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) :
    posteriorCost τ (mixedLabels L R hp hq hs) = p * posteriorCost τ L + q * posteriorCost τ R := by
  rw [mixedLabels,posteriorCost_joint]
  simp [meanCost,posteriorCost,Fintype.sum_sum_type,sumWeights,
    mul_assoc,← Finset.mul_sum]

theorem crossDistance_comm (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G)) :
    crossDistance L R = crossDistance R L := by
  simp only [crossDistance_sum,Fintype.sum_prod_type,independent,lawOfWeights_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm ((firstMarginal L).weights a),ruzsaDistance,ruzsaDistance,convolve_comm,
    add_comm (entropy (conditioned L a))]

theorem crossDistance_mixed (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G))
    (J : StdSimplex ℝ (κ × G)) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) :
    crossDistance (mixedLabels L R hp hq hs) J = p*crossDistance L J + q*crossDistance R J :=
  mixedLabels_cost _ L R hp hq hs

theorem UniversalKL.twoLabels {b : ℝ} (h : UniversalKL b) (hb : 0 ≤ b) (P : StdSimplex ℝ G)
    [Module (ZMod 2) G] (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) :
    optimum P ≤ b * (p^2*crossDistance L L + 2*p*q*crossDistance L R + q^2*crossDistance R R) +
      p*(2*posteriorCost (klProjection P) L + posteriorCost entropy L - entropy P) +
      q*(2*posteriorCost (klProjection P) R + posteriorCost entropy R - entropy P) := by
  let J := mixedLabels L R hp hq hs
  have H := h.labelled hb P J
  have d : crossDistance J J = p^2*crossDistance L L + 2*p*q*crossDistance L R + q^2*crossDistance R R := by
    rw [crossDistance_mixed L R J hp hq hs,crossDistance_comm L J,crossDistance_comm R J,
      crossDistance_mixed L R L hp hq hs,crossDistance_mixed L R R hp hq hs,crossDistance_comm R L]
    ring
  rw [d,mixedLabels_cost,mixedLabels_cost] at H
  have E := congrArg (fun z : ℝ => z * entropy P) hs
  linarith only [H,E]

end
end MartonPFR

module

public import MartonPFR.Initialization
public import MartonPFR.BinaryRows


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α β γ G : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype G] [AddCommGroup G]

def posteriorCost (τ : StdSimplex ℝ G → ℝ) (J : StdSimplex ℝ (α × G)) : ℝ :=
  ∑ i, (firstMarginal J).weights i * τ (conditioned J i)

omit [Fintype β] [AddCommGroup G] in
theorem push_joint_pair (J : StdSimplex ℝ (α × G)) (f : α → β) (b : β) (x : G) :
    (J.map (fun z => (f z.1,z.2))).weights (b,x) =
      ∑ a, if f a = b then J.weights (a,x) else 0 := by
  rw [map_weight]
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = b <;> simp [h]

def labelJoint (w : StdSimplex ℝ α) (f : α → β) : StdSimplex ℝ (β × α) :=
  w.map fun a => (f a,a)

omit [Fintype β] in
theorem labelJoint_weight (w : StdSimplex ℝ α) (f : α → β) (b : β) (a : α) :
    (labelJoint w f).weights (b,a) = if f a = b then w.weights a else 0 := by
  rw [labelJoint, map_weight]
  simp [Prod.mk.injEq, and_comm, ite_and]

theorem labelJoint_first (w : StdSimplex ℝ α) (f : α → β) :
    firstMarginal (labelJoint w f) = w.map f := by
  rw [firstMarginal_eq_map, labelJoint, ← StdSimplex.map_comp]
  rfl

omit [AddCommGroup G] in
theorem coarsening_base (J : StdSimplex ℝ (α × G)) (f : α → β) :
    firstMarginal (J.map (fun z => (f z.1,z.2))) = (firstMarginal J).map f := by
  rw [firstMarginal_eq_map, firstMarginal_eq_map, ← StdSimplex.map_comp, ← StdSimplex.map_comp]
  rfl

omit [AddCommGroup G] in
theorem coarsening_posterior (J : StdSimplex ℝ (α × G)) (f : α → β) (b : β)
    (hb : 0 < ((firstMarginal J).map f).weights b) :
    conditioned (J.map (fun z => (f z.1,z.2))) b =
      mixture (conditioned (labelJoint (firstMarginal J) f) b) (conditioned J) := by
  ext x
  apply mul_left_cancel₀ hb.ne'
  calc
    _ = (J.map (fun z => (f z.1,z.2))).weights (b,x) := by
      rw [← coarsening_base, disintegrate_weight]
    _ = _ := by
      rw [push_joint_pair]
      change _ = ((firstMarginal J).map f).weights b *
        (∑ a, (conditioned (labelJoint (firstMarginal J) f) b).weights a * (conditioned J a).weights x)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_assoc, ← labelJoint_first, disintegrate_weight, labelJoint_weight]
      by_cases h : f a = b <;> simp [h, disintegrate_weight]

omit [AddCommGroup G] in
theorem posterior_iterate (τ : StdSimplex ℝ G → ℝ) (J : StdSimplex ℝ (α × G)) (f : α → β) :
    ∑ b, ((firstMarginal J).map f).weights b *
      (∑ a, (conditioned (labelJoint (firstMarginal J) f) b).weights a * τ (conditioned J a)) =
        posteriorCost τ J := by
  rw [← labelJoint_first, iterated_mean (labelJoint (firstMarginal J) f) (fun z => τ (conditioned J z.2))]
  exact expect_map (firstMarginal J) (fun a => (f a,a)) (fun z => τ (conditioned J z.2))

theorem Admissible.coarsening_rows {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (J : StdSimplex ℝ (α × G)) (f : α → β) :
    let K := J.map (fun z => (f z.1,z.2))
    0 ≤ posteriorCost (potential τ) K - posteriorCost (potential τ) J ∧
    posteriorCost (potential τ) K - posteriorCost (potential τ) J ≤
      2 * (posteriorCost entropy K - posteriorCost entropy J) := by
  let K := J.map (fun z => (f z.1,z.2))
  let w := (firstMarginal J).map f
  let v := conditioned (labelJoint (firstMarginal J) f)
  let F := conditioned J
  have slice (b : β) :
      0 ≤ w.weights b * (potential τ (conditioned K b) - meanCost (potential τ) (v b) F) ∧
      w.weights b * (potential τ (conditioned K b) - meanCost (potential τ) (v b) F) ≤
        2 * (w.weights b * (entropy (conditioned K b) - meanCost entropy (v b) F)) := by
    rcases (w.weights_nonneg b).eq_or_lt with hb | hb
    · simp [← hb]
    have H := h.conditioning_rows (v b) F
    change 0 ≤ _ ∧ _ ≤ _ at H
    rw [show conditioned K b = mixture (v b) F from coarsening_posterior J f b hb]
    exact ⟨mul_nonneg hb.le H.1,
      (mul_le_mul_of_nonneg_left H.2 hb.le).trans_eq (by ring)⟩
  have hl := Finset.sum_nonneg (s := Finset.univ) (fun b _ => (slice b).1)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun b _ => (slice b).2)
  have simpSum (a : StdSimplex ℝ G → ℝ) :
      ∑ b, w.weights b * (a (conditioned K b) - meanCost a (v b) F) =
        posteriorCost a K - posteriorCost a J := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    apply congrArg₂ (· - ·)
    · unfold posteriorCost
      rw [show firstMarginal K = w from coarsening_base J f]
    · exact posterior_iterate a J f
  rw [simpSum] at hl
  rw [simpSum, ← Finset.mul_sum, simpSum] at hu
  exact ⟨hl,hu⟩

end
end MartonPFR

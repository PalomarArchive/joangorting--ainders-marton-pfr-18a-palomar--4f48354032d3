module

public import MartonPFR.LogSum


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {α G : Type*} [Fintype α] [Fintype G] [AddCommGroup G]

theorem convolve_mixture (P : StdSimplex ℝ G) (w : StdSimplex ℝ α)
    (T : α → StdSimplex ℝ G) :
    convolve P (mixture w T) = mixture w (fun i => convolve P (T i)) := by
  ext x
  simp only [mixture, convolve, lawOfWeights_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem klProjection_convex (P : StdSimplex ℝ G) (w : StdSimplex ℝ α) (F : α → StdSimplex ℝ G) :
    klProjection P (mixture w F) ≤ ∑ i, w.weights i * klProjection P (F i) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have pick (i : α) : ∃ T, supportedBy (F i) (convolve P T) ∧
      klSum (F i) (convolve P T) < klProjection P (F i) + ε := by
    obtain ⟨_, ⟨T, hs, rfl⟩, h⟩ := exists_lt_of_csInf_lt (values_nonempty P (F i))
      (show klProjection P (F i) < klProjection P (F i) + ε by linarith)
    exact ⟨T, hs, h⟩
  choose T hs hu using pick
  have hm := mixture_supported w F (fun i => convolve P (T i)) hs
  rw [← convolve_mixture] at hm
  apply (klProjection_le hm).trans
  rw [convolve_mixture]
  apply (klSum_mixture_le w F (fun i => convolve P (T i)) hs).trans
  calc
    _ ≤ ∑ i, w.weights i * (klProjection P (F i) + ε) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i).le (w.weights_nonneg i))
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]

theorem klProjection_mixture_le (P : StdSimplex ℝ G) (w : StdSimplex ℝ α) (F : α → StdSimplex ℝ G) :
    (∑ i, w.weights i * klProjection P (F i)) - klProjection P (mixture w F) ≤
      entropy (mixture w F) - ∑ i, w.weights i * entropy (F i) := by
  have h : (∑ i, w.weights i * klProjection P (F i)) -
      (entropy (mixture w F) - ∑ i, w.weights i * entropy (F i)) ≤
      klProjection P (mixture w F) := by
    apply le_csInf (values_nonempty P (mixture w F))
    rintro r ⟨T, hs, rfl⟩
    have H := klSum_mixture_identity w F (convolve P T)
    have hsum : ∑ i, w.weights i * klProjection P (F i) ≤
        ∑ i, w.weights i * klSum (F i) (convolve P T) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (w.weights_nonneg i).eq_or_lt with hzero | hi
      · simp [← hzero]
      apply mul_le_mul_of_nonneg_left _ hi.le
      apply klProjection_le
      intro x hx
      apply hs
      exact (mul_pos hi hx).trans_le (Finset.single_le_sum (f := fun j => w.weights j * (F j).weights x)
        (fun j _ => mul_nonneg (w.weights_nonneg j) ((F j).weights_nonneg x)) (Finset.mem_univ i))
    linarith
  linarith

def klPenalty (P F : StdSimplex ℝ G) : ℝ :=
  klProjection P F + (entropy F - entropy P) / 2

/-- Revealing a finite label changes the average penalty by at most half the
mutual information between the label and the sampled outcome. -/
theorem klPenalty_conditioning (P : StdSimplex ℝ G) (w : StdSimplex ℝ α) (F : α → StdSimplex ℝ G) :
    |(∑ i, w.weights i * klPenalty P (F i)) - klPenalty P (mixture w F)| ≤
      (entropy (mixture w F) - ∑ i, w.weights i * entropy (F i)) / 2 := by
  have h₁ := klProjection_convex P w F
  have h₂ := klProjection_mixture_le P w F
  unfold klPenalty
  simp_rw [mul_add, ← mul_div_assoc, mul_sub, Finset.sum_add_distrib,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, w.total_of_fintype, one_mul]
  rw [abs_le]
  constructor <;> linarith

end
end MartonPFR

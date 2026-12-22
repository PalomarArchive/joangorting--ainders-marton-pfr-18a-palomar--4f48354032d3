module

public import MartonPFR.KLChain


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G N : Type*} [Fintype G] [AddCommGroup G] [Fintype N] [AddCommGroup N]

theorem convolve_assoc (A B C : StdSimplex ℝ G) :
    convolve (convolve A B) C = convolve A (convolve B C) := by
  ext z
  simp only [convolve, lawOfWeights_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ u, B.weights (u-x) * C.weights ((z-x)-(u-x)) := by simp
    _ = _ := Equiv.sum_comp (Equiv.subRight x) (fun u => B.weights u * C.weights (z-x-u))

theorem convolve_independent (A B : StdSimplex ℝ G) (C D : StdSimplex ℝ N) :
    convolve (independent A C) (independent B D) =
      independent (convolve A B) (convolve C D) := by
  ext ⟨x,y⟩
  simp only [convolve, independent, lawOfWeights_apply, Fintype.sum_prod_type, Prod.mk_sub_mk,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

omit [AddCommGroup G] [AddCommGroup N] in
theorem product_supported {A B : StdSimplex ℝ G} {C D : StdSimplex ℝ N}
    (h : supportedBy A B) (k : supportedBy C D) : supportedBy (independent A C) (independent B D) := by
  rintro ⟨x,y⟩ hxy
  change 0 < A.weights x * C.weights y at hxy
  exact mul_pos (h x (pos_of_mul_pos_left hxy (C.weights_nonneg y)))
    (k y (pos_of_mul_pos_right hxy (A.weights_nonneg x)))

/-- Given the first output, the second is a convolution with the posterior of the shift. -/
theorem second_noise (T : StdSimplex ℝ (G × N)) (Q : StdSimplex ℝ N) :
    convolve T (independent (StdSimplex.single 0) Q) =
      joint (firstMarginal T) (fun x => convolve (conditioned T x) Q) := by
  ext ⟨x,y⟩
  simp only [convolve, independent, joint, lawOfWeights_apply, Fintype.sum_prod_type, Prod.mk_sub_mk,
    Finset.mul_sum, ← mul_assoc, disintegrate_weight, StdSimplex.weights_single, Finsupp.single_apply]
  have term (u : G) : (0 = x - u) ↔ u = x := by rw [eq_comm, sub_eq_zero, eq_comm]
  simp_rw [term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [mul_ite, ite_mul]

theorem joint_first {α β : Type*} [Fintype α] [Fintype β] (w : StdSimplex ℝ α)
    (F : α → StdSimplex ℝ β) : firstMarginal (joint w F) = w := by
  ext x
  simp [firstMarginal, joint, ← Finset.mul_sum]

theorem joint_cond_of_pos {α β : Type*} [Fintype α] [Fintype β] (w : StdSimplex ℝ α)
    (F : α → StdSimplex ℝ β) {x : α} (hx : 0 < w.weights x) :
    conditioned (joint w F) x = F x := by
  ext y
  have H := disintegrate_weight (joint w F) x y
  rw [joint_first] at H
  exact mul_left_cancel₀ hx.ne' H

theorem first_noise (P : StdSimplex ℝ G) (T : StdSimplex ℝ (G × N)) :
    firstMarginal (convolve (independent P (StdSimplex.single 0)) T) =
      convolve P (firstMarginal T) := by
  ext x
  simp only [firstMarginal, convolve, independent, lawOfWeights_apply, Fintype.sum_prod_type,
    Prod.mk_sub_mk, StdSimplex.weights_single, Finsupp.single_apply, mul_ite, mul_zero,
    mul_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_zero]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum]

theorem klProjection_independent (P F : StdSimplex ℝ G) (Q K : StdSimplex ℝ N) :
    klProjection (independent P Q) (independent F K) = klProjection P F + klProjection Q K := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have e : 0 < ε / 2 := half_pos hε
    obtain ⟨_, ⟨T, hs, rfl⟩, hT⟩ := exists_lt_of_csInf_lt (values_nonempty P F)
      (show klProjection P F < klProjection P F + ε/2 by linarith)
    obtain ⟨_, ⟨S, ht, rfl⟩, hS⟩ := exists_lt_of_csInf_lt (values_nonempty Q K)
      (show klProjection Q K < klProjection Q K + ε/2 by linarith)
    have h := product_supported hs ht
    rw [← convolve_independent] at h
    apply (klProjection_le h).trans
    rw [convolve_independent, klSum_product _ _ _ _ hs ht]
    linarith
  · apply le_csInf (values_nonempty _ _)
    rintro r ⟨T, ht, rfl⟩
    let U := convolve (independent P (StdSimplex.single (0:N))) T
    let M := convolve P (firstMarginal T)
    let L := fun x => convolve (conditioned U x) Q
    have hbase : firstMarginal U = M := first_noise P T
    have hfactor : independent P Q =
        convolve (independent P (StdSimplex.single (0:N))) (independent (StdSimplex.single (0:G)) Q) := by
      rw [convolve_independent, convolve_comm (StdSimplex.single 0), convolve_point, convolve_point]
      congr 1 <;> ext x <;> simp
    have hrep : convolve (independent P Q) T = joint M L := by
      rw [hfactor, convolve_assoc, convolve_comm _ T, ← convolve_assoc, second_noise]
      exact congrArg (fun w => joint w L) hbase
    have hFK : independent F K = joint F (fun _ => K) := rfl
    rw [hrep, hFK] at ht ⊢
    rw [klSum_chain ht, joint_first, joint_first]
    have hm := supported_first ht
    rw [joint_first, joint_first] at hm
    have hu : klProjection P F ≤ klSum F M := klProjection_le hm
    have hK : klProjection Q K ≤ ∑ x, F.weights x *
        klSum (conditioned (joint F fun _ => K) x) (conditioned (joint M L) x) := by
      calc
        _ = ∑ x, F.weights x * klProjection Q K := by rw [← Finset.sum_mul, F.total_of_fintype, one_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro x _
          rcases (F.weights_nonneg x).eq_or_lt with hz | hx
          · simp [← hz]
          have conds := supported_conditioned ht x (by simpa only [joint_first] using hx)
          rw [joint_cond_of_pos _ _ hx, joint_cond_of_pos _ _ (hm x hx)] at conds ⊢
          have HH : supportedBy K (convolve Q (conditioned U x)) := by
            rw [convolve_comm]
            exact conds
          have hc := klProjection_le HH
          rw [convolve_comm Q] at hc
          exact mul_le_mul_of_nonneg_left hc hx.le
    exact add_le_add hu hK

end
end MartonPFR

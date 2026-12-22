module

public import MartonPFR.Penalty


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {α G : Type*} [Fintype α] [Fintype G] [AddCommGroup G]

def translate (F : StdSimplex ℝ G) (t : G) : StdSimplex ℝ G := reindex F (Equiv.subRight t)

@[simp] theorem translate_weight (F : StdSimplex ℝ G) (t z : G) :
    (translate F t).weights z = F.weights (z - t) := rfl

@[simp] theorem entropy_translate (F : StdSimplex ℝ G) (t : G) : entropy (translate F t) = entropy F :=
  entropy_reindex _ _

theorem translate_undo (F : StdSimplex ℝ G) (t : G) : translate (translate F t) (-t) = F := by
  ext x
  simp

theorem convolve_translate (P T : StdSimplex ℝ G) (t : G) :
    convolve P (translate T t) = translate (convolve P T) t := by
  ext x
  simp only [translate_weight, convolve, lawOfWeights_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [show x - y - t = x - t - y by abel]

theorem convolve_as_mixture (P Q : StdSimplex ℝ G) :
    convolve P Q = mixture P (translate Q) := by
  ext x
  rfl

theorem klSum_translate (F Q : StdSimplex ℝ G) (t : G) :
    klSum (translate F t) (translate Q t) = klSum F Q :=
  Equiv.sum_comp (Equiv.subRight t) (fun x => F.weights x * (Real.log (F.weights x) - Real.log (Q.weights x)))

theorem supported_translate {F Q : StdSimplex ℝ G} (h : supportedBy F Q) (t : G) :
    supportedBy (translate F t) (translate Q t) := fun x => h (x-t)

theorem klProjection_translate_le (P F : StdSimplex ℝ G) (t : G) :
    klProjection P (translate F t) ≤ klProjection P F := by
  apply le_csInf (values_nonempty P F)
  rintro r ⟨T, hs, rfl⟩
  have ht := supported_translate hs t
  rw [← convolve_translate] at ht
  apply (klProjection_le ht).trans_eq
  rw [convolve_translate, klSum_translate]

@[simp] theorem klProjection_translate (P F : StdSimplex ℝ G) (t : G) :
    klProjection P (translate F t) = klProjection P F := by
  apply le_antisymm (klProjection_translate_le _ _ _)
  simpa only [translate_undo] using klProjection_translate_le P (translate F t) (-t)

theorem klProjection_convolution_le (P F Q : StdSimplex ℝ G) :
    klProjection P (convolve F Q) ≤ klProjection P F := by
  rw [convolve_comm, convolve_as_mixture]
  simpa [← Finset.sum_mul] using klProjection_convex P Q (translate F)

theorem klProjection_convolution_loss (P F Q : StdSimplex ℝ G) :
    klProjection P F - klProjection P (convolve F Q) ≤ entropy (convolve F Q) - entropy F := by
  rw [convolve_comm, convolve_as_mixture]
  simpa [← Finset.sum_mul] using klProjection_mixture_le P Q (translate F)

theorem convolve_point (P : StdSimplex ℝ G) (t : G) :
    convolve P (StdSimplex.single t) = translate P t := by
  classical
  rw [convolve_comm]
  ext x
  simp [convolve, Finsupp.single_apply, ite_mul]

@[simp] theorem klProjection_self (P : StdSimplex ℝ G) : klProjection P P = 0 := by
  have h : translate P 0 = P := by ext x; simp
  simpa [convolve_point, h] using klProjection_convolve P (StdSimplex.single 0)

@[simp] theorem entropy_subgroupLaw (V : AddSubgroup G) :
    entropy (subgroupLaw V) = Real.log (Nat.card V) := by
  classical
  have hp : (points V).Nonempty := ⟨0, mem_points.mpr V.zero_mem⟩
  have he : subgroupLaw V = uniform (points V) hp := by
    ext x
    rw [subgroupLaw_weight, uniform_apply, card_points]
    by_cases h : x ∈ V <;> simp [h]
  rw [he, entropy_uniform, card_points]

theorem klPenalty_subgroup (P : StdSimplex ℝ G) (V : AddSubgroup G) :
    ∃ t, 0 < cosetMass P V t ∧ (∀ s, cosetMass P V s ≤ cosetMass P V t) ∧
      2 * klPenalty P (subgroupLaw V) =
        Real.log (Nat.card V) - entropy P - 2 * Real.log (cosetMass P V t) := by
  obtain ⟨t, ht, hmax, h⟩ := klProjection_subgroup P V
  refine ⟨t, ht, hmax, ?_⟩
  rw [klPenalty, h, entropy_subgroupLaw]
  ring

end
end MartonPFR

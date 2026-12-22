module

public import MartonPFR.ZeroDistance
public import MartonPFR.Observations


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem secondMarginal_eq_map (P : StdSimplex ℝ (α × β)) :
    secondMarginal P = P.map Prod.snd := by
  ext x
  rw [map_weight]
  simp [secondMarginal, Fintype.sum_prod_type]

omit [Fintype α] in
theorem entropy_mapped_pair (P : StdSimplex ℝ α) (f : α → β) (g : α → γ) :
    entropy (P.map (fun x => (f x,g x))) ≤ entropy (P.map f) + entropy (P.map g) := by
  have H := entropy_subadditive (P.map (fun x => (f x,g x)))
  rw [firstMarginal_eq_map, secondMarginal_eq_map, ← StdSimplex.map_comp, ← StdSimplex.map_comp] at H
  exact H

theorem map_joint (w : StdSimplex ℝ α) (F : α → StdSimplex ℝ β) (f : α → β → γ) :
    (joint w F).map (fun p => f p.1 p.2) = mixture w (fun i => (F i).map (f i)) := by
  ext z
  rw [map_weight]
  simp only [mixture, lawOfWeights_apply, Fintype.sum_prod_type, joint, map_weight, Finset.mul_sum,
    mul_ite, mul_zero]

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem add_independent (F Q : StdSimplex ℝ G) :
    (independent F Q).map (fun p => p.1 + p.2) = convolve F Q := by
  ext z
  rw [map_weight]
  simp only [Fintype.sum_prod_type, independent, lawOfWeights_apply, convolve]
  apply Finset.sum_congr rfl
  intro x _
  have eqn (y : G) : x + y = z ↔ y = z-x := by rw [add_comm, eq_sub_iff_add_eq]
  simp_rw [eqn]
  simp

theorem map_shift (F : StdSimplex ℝ G) (c : G) :
    F.map (c + ·) = translate F c := by
  ext z
  rw [map_weight, translate_weight]
  have eqn (y : G) : c + y = z ↔ y = z-c := by rw [add_comm, eq_sub_iff_add_eq]
  simp_rw [eqn]
  simp

omit [AddCommGroup G] in
theorem independent_fst (F : StdSimplex ℝ G) :
    (independent F F).map Prod.fst = F := by
  rw [← firstMarginal_eq_map]
  ext x
  simp [firstMarginal, independent, ← Finset.mul_sum]

omit [AddCommGroup G] in
theorem independent_snd (F : StdSimplex ℝ G) :
    (independent F F).map Prod.snd = F := by
  rw [← secondMarginal_eq_map]
  ext x
  simp [secondMarginal, independent, ← Finset.sum_mul]

/-- Reflection of two conditionally independent copies of one endpoint of a cyclic triple.
The same input label is shared by the two copies. -/
theorem cyclic_copy [Module (ZMod 2) G] (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) :
    (∑ c, w.weights c * entropy (convolve (F c) (F c))) + entropy w +
      2 * (∑ c, w.weights c * entropy (F c)) ≤
      2 * entropy (mixture w F) + 2 * entropy (mixture w fun c => translate (F c) c) := by
  let L := joint w fun c => independent (F c) (F c)
  let A := fun z : G × (G × G) => z.2
  let B := fun z : G × (G × G) => (z.1+z.2.1, z.1+z.2.2)
  let sum := fun p : G × G => p.1 + p.2
  have common (z : G × (G × G)) : sum (A z) = sum (B z) := by
    change _ = (z.1+z.2.1) + (z.1+z.2.2)
    rw [show (z.1+z.2.1) + (z.1+z.2.2) = z.1+z.1+(z.2.1+z.2.2) by abel,
      ZModModule.add_self, zero_add]
  have S := entropy_common_function L A B sum sum common
  have hi : Function.Injective (fun z => (A z,B z)) := by
    rintro ⟨c,x,y⟩ ⟨d,u,v⟩ h
    change ((x,y),(c+x,c+y)) = ((u,v),(d+u,d+v)) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl⟩, hh, _⟩ := h
    have hc : c = d := add_right_cancel hh
    subst d
    rfl
  rw [entropy_map_injective _ _ hi] at S
  have hs : L.map (sum ∘ A) = mixture w (fun c => convolve (F c) (F c)) := by
    change (joint w _).map (fun z => sum z.2) = _
    rw [map_joint w _ (fun _ z => sum z)]
    simp only [sum, add_independent]
  rw [hs] at S
  have he : entropy L = entropy w + 2 * ∑ c, w.weights c * entropy (F c) := by
    simp [L, entropy_joint, entropy_independent, mul_add, Finset.sum_add_distrib, two_mul]
  rw [he] at S
  have hA₁ : L.map (fun z => (A z).1) = mixture w F := by
    change (joint w _).map (fun z : G × (G × G) => z.2.1) = _
    rw [map_joint w _ (fun _ => Prod.fst)]
    simp [independent_fst]
  have hA₂ : L.map (fun z => (A z).2) = mixture w F := by
    change (joint w _).map (fun z : G × (G × G) => z.2.2) = _
    rw [map_joint w _ (fun _ => Prod.snd)]
    simp [independent_snd]
  have hB₁ : L.map (fun z => (B z).1) = mixture w (fun c => translate (F c) c) := by
    change (joint w _).map (fun z : G × (G × G) => z.1 + z.2.1) = _
    rw [map_joint w (fun c => independent (F c) (F c)) (fun c (z : G × G) => c + z.1)]
    have e (c : G) : (independent (F c) (F c)).map (fun z => c+z.1) = translate (F c) c := by
      change ((independent (F c) (F c)).map ((c+·) ∘ Prod.fst)) = _
      rw [StdSimplex.map_comp, independent_fst, map_shift]
    simp only [e]
  have hB₂ : L.map (fun z => (B z).2) = mixture w (fun c => translate (F c) c) := by
    change (joint w _).map (fun z : G × (G × G) => z.1 + z.2.2) = _
    rw [map_joint w (fun c => independent (F c) (F c)) (fun c (z : G × G) => c + z.2)]
    have e (c : G) : (independent (F c) (F c)).map (fun z => c+z.2) = translate (F c) c := by
      change ((independent (F c) (F c)).map ((c+·) ∘ Prod.snd)) = _
      rw [StdSimplex.map_comp, independent_snd, map_shift]
    simp only [e]
  have ha := entropy_mapped_pair L (fun z => (A z).1) (fun z => (A z).2)
  have hb := entropy_mapped_pair L (fun z => (B z).1) (fun z => (B z).2)
  rw [hA₁,hA₂] at ha
  rw [hB₁,hB₂] at hb
  change entropy (L.map A) ≤ _ at ha
  change entropy (L.map B) ≤ _ at hb
  linarith [entropy_mixture w (fun c => convolve (F c) (F c))]

end
end MartonPFR

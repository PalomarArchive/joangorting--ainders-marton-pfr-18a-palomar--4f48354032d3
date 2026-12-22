module

public import MartonPFR.Fibring


@[expose] public section

open Convexity

namespace MartonPFR

noncomputable section

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

omit [Fintype β] in
theorem map_weight [DecidableEq β] (P : StdSimplex ℝ α) (f : α → β) (y : β) :
    (P.map f).weights y = ∑ x, if f x = y then P.weights x else 0 := by
  simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply, Finsupp.single_apply]
  exact Finsupp.sum_fintype _ _ (fun x => by split_ifs <;> rfl)

theorem expect_map (P : StdSimplex ℝ α) (f : α → β) (g : β → ℝ) :
    ∑ y, (P.map f).weights y * g y = ∑ x, P.weights x * g (f x) := by
  classical
  simp_rw [map_weight, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem entropy_nonneg (P : StdSimplex ℝ α) : 0 ≤ entropy P :=
  Finset.sum_nonneg fun x _ => Real.negMulLog_nonneg (P.weights_nonneg x) (P.weights_apply_le_one x)

theorem entropy_map_injective (P : StdSimplex ℝ α) (f : α → β) (hf : Function.Injective f) :
    entropy (P.map f) = entropy P := by
  classical
  unfold entropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
    simp [Finsupp.mapDomain_apply_of_injective hf]
  · intro y _ h
    have hout : y ∉ Set.range f := by simpa using h
    simp [Finsupp.mapDomain_of_notMem_range _ _ hout]

theorem firstMarginal_eq_map (P : StdSimplex ℝ (α × β)) :
    firstMarginal P = P.map Prod.fst := by
  classical
  ext x
  rw [map_weight]
  simp only [firstMarginal, lawOfWeights_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  simp

theorem entropy_map_le (P : StdSimplex ℝ α) (f : α → β) : entropy (P.map f) ≤ entropy P := by
  let L := P.map fun x => (f x,x)
  have he : entropy L = entropy P := entropy_map_injective P _ (fun x y h => congrArg Prod.snd h)
  have hf : firstMarginal L = P.map f := by
    rw [firstMarginal_eq_map, ← StdSimplex.map_comp]
    rfl
  have H := entropy_chain L
  rw [hf, he] at H
  have pos := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    mul_nonneg ((P.map f).weights_nonneg i) (entropy_nonneg (conditioned L i)))
  linarith

omit [Fintype Ω] in
/-- Two descriptions of an observation give equal entropy when each recovers the other. -/
theorem entropy_map_eq_of_factors (P : StdSimplex ℝ Ω) {f : Ω → α} {g : Ω → β}
    (a : β → α) (b : α → β) (ha : a ∘ g = f) (hb : b ∘ f = g) :
    entropy (P.map f) = entropy (P.map g) := by
  apply le_antisymm
  · rw [← ha, StdSimplex.map_comp]
    exact entropy_map_le _ _
  · rw [← hb, StdSimplex.map_comp]
    exact entropy_map_le _ _

theorem leftPair (L : StdSimplex ℝ (α × (β × γ))) :
    L.map (fun p => (p.1, p.2.1)) =
      joint (firstMarginal L) (fun i => firstMarginal (conditioned L i)) := by
  classical
  ext ⟨a,b⟩
  rw [map_weight]
  change _ = (firstMarginal L).weights a * ∑ c, (conditioned L a).weights (b,c)
  simp_rw [Finset.mul_sum, disintegrate_weight]
  simp [Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_ite_irrel, ite_and]
  rw [Finset.sum_comm]
  simp

theorem rightPair (L : StdSimplex ℝ (α × (β × γ))) :
    L.map (fun p => (p.1, p.2.2)) =
      joint (firstMarginal L) (fun i => secondMarginal (conditioned L i)) := by
  classical
  ext ⟨a,c⟩
  rw [map_weight]
  change _ = (firstMarginal L).weights a * ∑ b, (conditioned L a).weights (b,c)
  simp_rw [Finset.mul_sum, disintegrate_weight]
  simp [Fintype.sum_prod_type, Prod.mk.injEq, Finset.sum_ite_irrel, ite_and]

omit [Fintype Ω] in
/-- Submodularity for an arbitrary common deterministic observation. -/
theorem entropy_common_function (P : StdSimplex ℝ Ω) (f : Ω → β) (g : Ω → γ)
    (a : β → α) (b : γ → α) (h : ∀ x, a (f x) = b (g x)) :
    entropy (P.map (fun x => (f x,g x))) + entropy (P.map (a ∘ f)) ≤
      entropy (P.map f) + entropy (P.map g) := by
  let L := P.map (fun x => (a (f x), (f x, g x)))
  have S := entropy_submodular (firstMarginal L) (conditioned L)
  rw [joint_conditioned, ← leftPair, ← rightPair] at S
  have hL : entropy L = entropy (P.map (fun x => (f x,g x))) := by
    exact entropy_map_eq_of_factors P (f := fun x => (a (f x), (f x,g x)))
      (g := fun x => (f x,g x)) (fun z => (a z.1,z)) Prod.snd rfl rfl
  have hfirst : firstMarginal L = P.map (a ∘ f) := by
    rw [firstMarginal_eq_map, ← StdSimplex.map_comp]
    rfl
  rw [hL, hfirst] at S
  change _ ≤ entropy ((P.map _).map _) + entropy ((P.map _).map _) at S
  rw [← StdSimplex.map_comp, ← StdSimplex.map_comp] at S
  have hleft : entropy (P.map fun x => (a (f x), f x)) = entropy (P.map f) :=
    entropy_map_eq_of_factors P (f := fun x => (a (f x),f x)) (g := f) (fun y => (a y,y)) Prod.snd rfl rfl
  have hright : entropy (P.map fun x => (a (f x), g x)) = entropy (P.map g) :=
    entropy_map_eq_of_factors P (f := fun x => (a (f x),g x)) (g := g) (fun y => (b y,y)) Prod.snd (by funext x; simp [h]) rfl
  exact S.trans_eq (congrArg₂ (· + ·) hleft hright)

end
end MartonPFR

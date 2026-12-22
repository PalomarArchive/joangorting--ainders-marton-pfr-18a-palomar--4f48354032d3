module

public import MartonPFR.IndependentBlocks


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α β G : Type} [Fintype α] [Fintype β] [Fintype G]

theorem posteriorCost_label_equiv (e : α ≃ β) (P : StdSimplex ℝ (α × G)) (τ : StdSimplex ℝ G → ℝ) :
    posteriorCost τ (P.map (fun p => (e p.1,p.2))) = posteriorCost τ P := by
  let J := P.map (e.prodCongr (Equiv.refl G))
  have eqw (i : α) (x : G) : J.weights (e i,x) = P.weights (i,x) := by
    change (P.map (e.prodCongr (Equiv.refl G))).weights ((e.prodCongr (Equiv.refl G)) (i,x)) = _
    exact Finsupp.mapDomain_apply_of_injective (e.prodCongr (Equiv.refl G)).injective _ (i,x)
  have he (i : α) : (firstMarginal J).weights (e i) = (firstMarginal P).weights i := by
    simp only [firstMarginal,lawOfWeights_apply,eqw]
  change posteriorCost τ J = posteriorCost τ P
  unfold posteriorCost
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  rw [he]
  rcases ((firstMarginal P).weights_nonneg i).eq_or_lt with hz | hp
  · simp [← hz]
  · have hc : conditioned J (e i) = conditioned P i := by
      ext x
      apply mul_left_cancel₀ hp.ne'
      calc
        _ = J.weights (e i,x) := by rw [← he,disintegrate_weight]
        _ = _ := (eqw i x).trans (disintegrate_weight P i x).symm
    rw [hc]

namespace BinaryRows

variable [AddCommGroup G] [Module (ZMod 2) G]

omit [Module (ZMod 2) G] in
theorem flagCost_selected {k n : ℕ} (f : Fin k ↪ Fin n) (P : Fin n → StdSimplex ℝ G)
    (τ : StdSimplex ℝ G → ℝ) (w z : Array Nat) (sz : w.size = z.size) {v u : Nat}
    (hy : ∀ j : Fin w.size, ∀ i : Fin k, w[j].testBit (f i) = z[j.cast sz].testBit i)
    (hn : ∀ j : Fin w.size, ∀ i : Fin n, w[j].testBit i = true → i ∈ Set.range f)
    (hvy : ∀ j : Fin k,v.testBit (f j) = u.testBit j) (hvn : ∀ i : Fin n,v.testBit i = true → i ∈ Set.range f) :
    flagCost τ (independentInputs P) w v = flagCost τ (independentInputs (fun j => P (f j))) z u := by
  let e : (Fin w.size → G) ≃ (Fin z.size → G) := relabelInputs (finCongr sz)
  have he (x : Fin n → G) : observation z (x ∘ f) = e (observation w x) := by
    funext j
    obtain ⟨j,rfl⟩ := (finCongr sz).surjective j
    exact (scalar_selected f _ _ (hy j) (hn j) x).symm
  have H := posteriorCost_label_equiv e (flagTable (independentInputs P) w v) τ
  have eqp : (flagTable (independentInputs P) w v).map (fun p => (e p.1,p.2)) =
      flagTable (independentInputs (fun j => P (f j))) z u := by
    rw [← selectedInputs f P]
    unfold flagTable
    rw [← StdSimplex.map_comp,← StdSimplex.map_comp]
    congr 1
    funext x
    exact Prod.ext (he x).symm (scalar_selected f _ _ hvy hvn x)
  rw [eqp] at H
  exact H.symm

/-- Two descriptions of a flag agree when their bases span the same space and
the two output masks differ by a known observation. -/
theorem flagCost_basis {w z : Array Nat} {v u : Nat} {forward backward : Array (List Nat)}
    {s t : List Nat} (hf : reconstructs w z forward) (hb : reconstructs z w backward)
    (hs : combine w s = v ^^^ u) (ht : combine z t = u ^^^ v)
    {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) :
    flagCost (potential τ) P w v = flagCost (potential τ) P z u := by
  have A := (conditional_rows (v := v) hf hs P h).1
  have B := (conditional_rows (v := u) hb ht P h).1
  simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at A B
  exact le_antisymm (sub_nonneg.mp A) (sub_nonneg.mp B)

theorem flagCost_kl_basis {w z : Array Nat} {v u : Nat} {forward backward : Array (List Nat)}
    {s t : List Nat} (hf : reconstructs w z forward) (hb : reconstructs z w backward)
    (hs : combine w s = v ^^^ u) (ht : combine z t = u ^^^ v)
    {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (R : StdSimplex ℝ G) :
    flagCost (klProjection R) P w v = flagCost (klProjection R) P z u := by
  let W : ConditioningWitness := ⟨w,z,v,v ^^^ u,forward,s⟩
  let Z : ConditioningWitness := ⟨z,w,u,u ^^^ v,backward,t⟩
  have A := (W.kl ⟨hf,hs⟩ P R).1
  have B := (Z.kl ⟨hb,ht⟩ P R).1
  simp only [W,Z,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at A B
  exact le_antisymm (sub_nonneg.mp B) (sub_nonneg.mp A)

end BinaryRows
end
end MartonPFR

module

public import MartonPFR.Exchangeable
public import MartonPFR.CodeEquivalence


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

def sharedCopies (n : ℕ) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) : StdSimplex ℝ (G × (Fin n → G)) :=
  joint w (fun c => powerLaw n (F c))

def flipCopies {n : ℕ} (b : Fin n → Bool) (x : G × (Fin n → G)) : G × (Fin n → G) :=
  (x.1,fun j => if b j then x.2 j + x.1 else x.2 j)

omit [Fintype G] in
theorem flipCopies_involutive {n : ℕ} (b : Fin n → Bool) : Function.Involutive (flipCopies (G := G) b) := by
  rintro ⟨c,x⟩
  apply Prod.ext
  · rfl
  funext j
  cases e : b j <;> simp [flipCopies,e,add_assoc,ZModModule.add_self]

def flipCopiesEquiv {n : ℕ} (b : Fin n → Bool) : (G × (Fin n → G)) ≃ (G × (Fin n → G)) :=
  (flipCopies_involutive b).toPerm _

/-- Under the symmetrized posterior an arbitrary subset of the conditional copies
can be shifted by the shared label, without changing their joint distribution. -/
theorem sharedCopies_flip {n : ℕ} (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G)
    (s : ∀ c, translate (F c) c = F c) (b : Fin n → Bool) :
    (sharedCopies n w F).map (flipCopies b) = sharedCopies n w F := by
  ext ⟨c,x⟩
  change ((sharedCopies n w F).map (flipCopiesEquiv b)).weights (c,x) = _
  rw [reindex_map_equiv]
  change w.weights c * (∏ j, (F c).weights (if b j then x j+c else x j)) =
    w.weights c * ∏ j,(F c).weights (x j)
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  cases e : b j with
  | false => rfl
  | true =>
    have H := congrArg (fun P : StdSimplex ℝ G => P.weights (x j)) (s c)
    simpa [translate_weight,ZModModule.sub_eq_add] using H

theorem sharedCopies_observation_flip {n : ℕ} (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G)
    (s : ∀ c, translate (F c) c = F c) (b : Fin n → Bool) {α : Type} (f : G × (Fin n → G) → α) :
    (sharedCopies n w F).map (f ∘ flipCopies b) = (sharedCopies n w F).map f := by
  rw [StdSimplex.map_comp,sharedCopies_flip w F s]

omit [Module (ZMod 2) G] [AddCommGroup G] in
/-- Selection of any ordered subfamily of the conditionally independent copies
preserves the label and the product form of the posterior. -/
theorem sharedCopies_select {k n : ℕ} (f : Fin k ↪ Fin n) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) :
    (sharedCopies n w F).map (fun p => (p.1,p.2 ∘ f)) = sharedCopies k w F := by
  ext ⟨c,x⟩
  rw [map_weight,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Prod.mk.injEq,ite_and]
  have drop (a : Fin n → G) :
      (∑ i, if i = c then (if a ∘ f = x then (sharedCopies n w F).weights (i,a) else 0) else 0) =
        if a ∘ f = x then (sharedCopies n w F).weights (c,a) else 0 := by simp
  simp_rw [drop]
  have H := congrArg (fun Q : StdSimplex ℝ (Fin k → G) => Q.weights x)
    (selectedInputs f (fun _ => F c))
  change ((powerLaw n (F c)).map (fun a => a ∘ f)).weights x = (powerLaw k (F c)).weights x at H
  rw [map_weight] at H
  change (∑ a, if a ∘ f = x then w.weights c * (powerLaw n (F c)).weights a else 0) =
    w.weights c * (powerLaw k (F c)).weights x
  rw [← H,Finset.mul_sum]
  simp only [mul_ite,mul_zero]

end
end MartonPFR

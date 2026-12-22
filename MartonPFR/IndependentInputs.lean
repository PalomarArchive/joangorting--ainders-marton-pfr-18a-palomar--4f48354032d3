module

public import MartonPFR.Powers
public import MartonPFR.BinaryRows


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [Fintype G]

def relabelInputs (e : ι ≃ κ) : (ι → G) ≃ (κ → G) where
  toFun x j := x (e.symm j)
  invFun x i := x (e i)
  left_inv x := by ext i; simp
  right_inv x := by ext j; simp

theorem independentInputs_relabel (e : ι ≃ κ) (P : ι → StdSimplex ℝ G) :
    (independentInputs P).map (relabelInputs e) = independentInputs (fun j => P (e.symm j)) := by
  ext x
  rw [reindex_map_equiv]
  change (∏ i, (P i).weights (x (e i))) = ∏ j, (P (e.symm j)).weights (x j)
  simpa only [Equiv.symm_apply_apply] using Equiv.prod_comp e (fun j => (P (e.symm j)).weights (x j))

theorem independentInputs_product (P : ι → StdSimplex ℝ G) (Q : κ → StdSimplex ℝ G) :
    (independentInputs (Sum.elim P Q)).map (Equiv.sumArrowEquivProdArrow ι κ G) =
      independent (independentInputs P) (independentInputs Q) := by
  ext ⟨x,y⟩
  rw [reindex_map_equiv]
  change (∏ j : ι ⊕ κ, (Sum.elim P Q j).weights (Sum.elim x y j)) = _
  rw [Fintype.prod_sum_type]
  rfl

theorem selectedInputs (f : κ ↪ ι) (P : ι → StdSimplex ℝ G) :
    (independentInputs P).map (fun x => x ∘ f) = independentInputs (fun j => P (f j)) := by
  classical
  ext y
  let C (i : ι) (v : G) : Prop := ∀ j : κ, f j = i → v = y j
  let q (i : ι) (v : G) : ℝ := if C i v then (P i).weights v else 0
  have E (x : ι → G) : (if x ∘ f = y then (independentInputs P).weights x else 0) = ∏ i, q i (x i) := by
    by_cases h : x ∘ f = y
    · have hC (i : ι) : C i (x i) := by
        intro j hj
        subst i
        exact congrFun h j
      simp only [ite_eq_left h, q, hC, ite_true]
      rfl
    · have hx : ∃ j, x (f j) ≠ y j := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨j,hj⟩ := hx
      have hC : ¬ C (f j) (x (f j)) := fun hh => hj (hh j rfl)
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (Finset.mem_univ (f j)) (by simp [q,hC])).symm
  have hhit (j : κ) : (∑ v, q (f j) v) = (P (f j)).weights (y j) := by
    have H (v : G) : C (f j) v ↔ v = y j := by
      exact ⟨fun h => h j rfl, fun h k hk => f.injective hk ▸ h⟩
    simp [q,H]
  have hmiss (i : ι) (h : i ∉ Finset.univ.image f) : (∑ v, q i v) = 1 := by
    have H (v : G) : C i v := fun j e => (h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)).elim
    simp [q,H]
  rw [map_weight]
  simp_rw [E]
  rw [← Fintype.prod_sum]
  change _ = ∏ j, (P (f j)).weights (y j)
  calc
    _ = ∏ i ∈ Finset.univ.image f, ∑ v, q i v := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => hmiss i hi)
    _ = _ := by rw [Finset.prod_image (fun _ _ _ _ h => f.injective h)]; simp only [hhit]

theorem map_independent (A : StdSimplex ℝ ι) (B : StdSimplex ℝ κ) {ν μ : Type*} [Fintype ν] [Fintype μ]
    (f : ι → ν) (g : κ → μ) :
    (independent A B).map (fun p => (f p.1,g p.2)) = independent (A.map f) (B.map g) := by
  ext ⟨x,y⟩
  rw [map_weight]
  simp only [Fintype.sum_prod_type, independent, lawOfWeights_apply]
  rw [map_weight, map_weight, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hf : f i = x <;> by_cases hg : g j = y <;> simp [hf,hg]

namespace BinaryRows

variable [AddCommGroup G] [Module (ZMod 2) G]

omit [Fintype G] [Module (ZMod 2) G] in
/-- Changing coordinate names in a row changes neither the observation nor its law
when the input laws move with the coordinates. -/
theorem scalar_relabel {n : ℕ} (e : Fin n ≃ Fin n) (a b : Nat)
    (h : ∀ i : Fin n, b.testBit i = a.testBit (e.symm i)) (x : Fin n → G) :
    scalar b (relabelInputs e x) = scalar a x := by
  unfold scalar
  simp_rw [h]
  exact Equiv.sum_comp e.symm (fun i : Fin n => if a.testBit i then x i else 0)

omit [Module (ZMod 2) G] in
theorem entropyOf_relabel {n : ℕ} (e : Fin n ≃ Fin n) (P : Fin n → StdSimplex ℝ G)
    {w z : Array Nat} (sz : w.size = z.size)
    (h : ∀ j : Fin w.size, ∀ i : Fin n, z[j.cast sz].testBit i = w[j].testBit (e.symm i)) :
    entropyOf (independentInputs P) w =
      entropyOf (independentInputs (fun i => P (e.symm i))) z := by
  let d : (Fin w.size → G) ≃ (Fin z.size → G) := relabelInputs (finCongr sz)
  have he : observation z ∘ (relabelInputs (G := G) e) = d ∘ observation w := by
    funext x j
    obtain ⟨k,rfl⟩ := (finCongr sz).surjective j
    exact scalar_relabel e _ _ (h k) x
  unfold entropyOf
  rw [← independentInputs_relabel e P, ← StdSimplex.map_comp, he, StdSimplex.map_comp,
    entropy_map_injective _ _ d.injective]

end BinaryRows
end
end MartonPFR

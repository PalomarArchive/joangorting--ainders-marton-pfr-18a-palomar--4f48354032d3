module

public import MartonPFR.IndependentInputs
public import MartonPFR.ConditionalRows


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows

noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] [Module (ZMod 2) G]

omit [Module (ZMod 2) G] [Fintype G] in
theorem scalar_selected {k n : ℕ} (f : Fin k ↪ Fin n) (a b : Nat)
    (hy : ∀ j : Fin k, a.testBit (f j) = b.testBit j)
    (hn : ∀ i : Fin n, a.testBit i = true → i ∈ Set.range f) (x : Fin n → G) :
    scalar a x = scalar b (x ∘ f) := by
  classical
  unfold scalar
  let S := Finset.univ.image f
  calc
    _ = ∑ i ∈ S, if a.testBit i then x i else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have h : a.testBit i = false := by
        cases e : a.testBit i with
        | false => rfl
        | true =>
          obtain ⟨j,rfl⟩ := hn i e
          exact (hi (Finset.mem_image_of_mem f (Finset.mem_univ j))).elim
      simp [h]
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ h => f.injective h)]
      simp only [hy, Function.comp_apply]

omit [Module (ZMod 2) G] in
theorem entropyOf_selected {k n : ℕ} (f : Fin k ↪ Fin n) (P : Fin n → StdSimplex ℝ G)
    (w z : Array Nat) (sz : w.size = z.size)
    (hy : ∀ j : Fin w.size, ∀ i : Fin k, w[j].testBit (f i) = z[j.cast sz].testBit i)
    (hn : ∀ j : Fin w.size, ∀ i : Fin n, w[j].testBit i = true → i ∈ Set.range f) :
    entropyOf (independentInputs P) w = entropyOf (independentInputs (fun j => P (f j))) z := by
  let e : (Fin w.size → G) ≃ (Fin z.size → G) := relabelInputs (finCongr sz)
  have he : observation z ∘ (fun (x : Fin n → G) => x ∘ f) = e ∘ observation w := by
    funext x j
    obtain ⟨j,rfl⟩ := (finCongr sz).surjective j
    exact (scalar_selected f _ _ (hy j) (hn j) x).symm
  unfold entropyOf
  rw [← selectedInputs f P, ← StdSimplex.map_comp, he, StdSimplex.map_comp, entropy_map_injective _ _ e.injective]

theorem entropyOf_basis {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) {w z : Array Nat}
    {forward backward : Array (List Nat)} (hf : reconstructs w z forward) (hb : reconstructs z w backward) :
    entropyOf P w = entropyOf P z :=
  entropy_map_eq_of_factors P (reconstruct backward) (reconstruct forward) (funext (realizes hb)) (funext (realizes hf))

/-- The selected coordinates give a compact presentation of the same experiment.
The two reconstruction lists certify the basis change in both directions. -/
structure CodeWitness where
  width : Nat
  raw : Array Nat
  positions : Array Nat
  compact : Array Nat
  canonical : Array Nat
  forward : Array (List Nat)
  backward : Array (List Nat)

def CodeWitness.valid (r : CodeWitness) : Prop :=
  (∀ i : Fin r.positions.size, r.positions[i] < r.width) ∧
  (∀ i j : Fin r.positions.size, r.positions[i] = r.positions[j] → i = j) ∧
  (r.raw.size = r.compact.size) ∧
  (∀ j : Fin r.raw.size, ∀ i : Fin r.positions.size,
    r.raw[j].testBit r.positions[i] = (r.compact[j.val]?.getD 0).testBit i) ∧
  (∀ j : Fin r.raw.size, ∀ i : Fin r.width, r.raw[j].testBit i = true →
    ∃ a : Fin r.positions.size, r.positions[a] = i.val) ∧
  reconstructs r.compact r.canonical r.forward ∧ reconstructs r.canonical r.compact r.backward

instance (r : CodeWitness) : Decidable r.valid := by unfold CodeWitness.valid; infer_instance

def CodeWitness.embedding (r : CodeWitness) (h : r.valid) : Fin r.positions.size ↪ Fin r.width where
  toFun i := ⟨r.positions[i], h.1 i⟩
  inj' := fun i j he => h.2.1 i j (congrArg Fin.val he)

theorem CodeWitness.sound (r : CodeWitness) (h : r.valid) (P : Fin r.width → StdSimplex ℝ G) :
    entropyOf (independentInputs P) r.raw =
      entropyOf (independentInputs (fun j => P (r.embedding h j))) r.canonical := by
  have H := h.2.2.2
  obtain ⟨hy,hn,hf,hb⟩ := H
  refine (entropyOf_selected (r.embedding h) P r.raw r.compact h.2.2.1 ?_ ?_).trans (entropyOf_basis _ hf hb)
  · intro j i
    have hj : j.val < r.compact.size := h.2.2.1 ▸ j.isLt
    simpa [CodeWitness.embedding, hj] using hy j i
  · intro j i hi
    obtain ⟨a,ha⟩ := hn j i hi
    exact ⟨a,Fin.ext ha⟩

end
end MartonPFR.BinaryRows

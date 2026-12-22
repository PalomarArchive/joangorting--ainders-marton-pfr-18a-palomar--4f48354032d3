module

public import MartonPFR.IndependentBlocks


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section

variable {ι β δ G : Type} [Fintype ι] [Fintype β] [Fintype δ] [Fintype G] [AddCommGroup G]

/-- Two functions depending on complementary coordinates of a product are independent. -/
theorem disjoint_block_map (P : ι → StdSimplex ℝ G) (s : Finset ι)
    (f : (ι → G) → β) (g : (ι → G) → δ)
    (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i ∉ s, x i = y i) → g x = g y) :
    (independentInputs P).map (fun x => (f x,g x)) =
      independent ((independentInputs P).map f) ((independentInputs P).map g) := by
  let a : {i // i ∈ s} ↪ ι := Function.Embedding.subtype _
  let b : {i // i ∉ s} ↪ ι := Function.Embedding.subtype _
  let left := fun (y : {i // i ∈ s} → G) => f (fun i => if h : i ∈ s then y ⟨i,h⟩ else 0)
  let right := fun (y : {i // i ∉ s} → G) => g (fun i => if h : i ∉ s then y ⟨i,h⟩ else 0)
  have hl (x : ι → G) : left (x ∘ a) = f x := hf _ _ (by intro i hi; simp [hi,a])
  have hr (x : ι → G) : right (x ∘ b) = g x := hg _ _ (by intro i hi; simp [hi,b])
  have H := disjoint_observations a b (fun i j (he : i.val = j.val) => j.property (he ▸ i.property)) P left right
  rw [← selectedInputs a P, ← selectedInputs b P, ← StdSimplex.map_comp, ← StdSimplex.map_comp] at H
  change (independentInputs P).map (fun x => (left (x ∘ a),right (x ∘ b))) =
    independent ((independentInputs P).map (fun x => left (x ∘ a)))
      ((independentInputs P).map (fun x => right (x ∘ b))) at H
  simpa only [hl,hr] using H

namespace BinaryRows

variable {n : Nat}

def insideMask (m : Nat) (w : Array Nat) : Bool := w.toList.all (fun r => r &&& m == r)
def outsideMask (m : Nat) (w : Array Nat) : Bool := w.toList.all (fun r => r &&& m == 0)

omit [Fintype G] in
theorem bits_agree {r : Nat} {x y : Fin n → G}
    (h : ∀ i : Fin n, r.testBit i = true → x i = y i) : scalar r x = scalar r y := by
  unfold scalar
  apply Finset.sum_congr rfl
  intro i _
  cases he : r.testBit i <;> simp [h i,he]

theorem mask_inside {r m : Nat} (h : r &&& m = r) (i : Nat) (hi : r.testBit i = true) :
    m.testBit i = true := by
  simpa [Nat.testBit_and,hi] using congrArg (fun z : Nat => z.testBit i) h

theorem mask_outside {r m : Nat} (h : r &&& m = 0) (i : Nat) (hi : r.testBit i = true) :
    m.testBit i = false := by
  simpa [Nat.testBit_and,hi] using congrArg (fun z : Nat => z.testBit i) h

theorem independent_observation_blocks (m : Nat) (w z : Array Nat)
    (hw : insideMask m w = true) (hz : outsideMask m z = true) (P : Fin n → StdSimplex ℝ G) :
    (independentInputs P).map (fun x => (observation w x,observation z x)) =
      independent ((independentInputs P).map (observation w)) ((independentInputs P).map (observation z)) := by
  let s := Finset.univ.filter (fun i : Fin n => m.testBit i = true)
  apply disjoint_block_map P s
  · intro x y he
    funext j
    apply bits_agree
    intro i hi
    have H := List.all_eq_true.mp hw w[j] (by simp)
    exact he i (by simpa [s] using mask_inside (beq_iff_eq.mp H) i hi)
  · intro x y he
    funext j
    apply bits_agree
    intro i hi
    have H := List.all_eq_true.mp hz z[j] (by simp)
    exact he i (by simp [s,mask_outside (beq_iff_eq.mp H) i hi])

/-- The three reconstruction maps identify a joint observation up to a change of basis. -/
structure PairBasis where
  left : Array Nat
  right : Array Nat
  top : Array Nat
  toLeft : Array (List Nat)
  toRight : Array (List Nat)
  fromLeft : Array (List Nat)
  fromRight : Array (List Nat)

def PairBasis.valid (b : PairBasis) : Prop :=
  reconstructs b.top b.left b.toLeft ∧ reconstructs b.top b.right b.toRight ∧
    joins b.left b.right b.top b.fromLeft b.fromRight

instance PairBasis.decidableValid (b : PairBasis) : Decidable b.valid := by unfold PairBasis.valid; infer_instance

variable [Module (ZMod 2) G]

theorem PairBasis.lawEntropy (b : PairBasis) (h : b.valid) (P : StdSimplex ℝ (Fin n → G)) :
    entropyOf P b.top = entropy (P.map (fun x => (observation b.left x, observation b.right x))) := by
  let f := fun (y : (Fin b.left.size → G) × (Fin b.right.size → G)) (j : Fin b.top.size) =>
    combineValue y.1 (b.fromLeft[j.val]?.getD []) + combineValue y.2 (b.fromRight[j.val]?.getD [])
  let g := fun y : Fin b.top.size → G =>
    (reconstruct (d := b.left) b.toLeft y,reconstruct (d := b.right) b.toRight y)
  apply entropy_map_eq_of_factors P (f := observation b.top) f g
  · funext x j
    change combineValue _ _ + combineValue _ _ = _
    rw [← combination_sound, ← combination_sound, ← scalar_xor, h.2.2 j]
    rfl
  · funext x
    exact Prod.ext (realizes h.1 x) (realizes h.2.1 x)

theorem PairBasis.disjointEntropy (b : PairBasis) (hb : b.valid) (m : Nat)
    (hl : insideMask m b.left = true) (hr : outsideMask m b.right = true)
    (P : Fin n → StdSimplex ℝ G) :
    entropyOf (independentInputs P) b.top =
      entropyOf (independentInputs P) b.left + entropyOf (independentInputs P) b.right := by
  rw [b.lawEntropy hb, independent_observation_blocks m _ _ hl hr, entropy_independent]
  rfl

end BinaryRows
end
end MartonPFR

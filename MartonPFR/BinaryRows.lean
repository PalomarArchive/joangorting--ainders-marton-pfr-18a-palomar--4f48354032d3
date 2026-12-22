module

public import MartonPFR.Observations
public import Mathlib.Data.ZMod.Basic


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

/-- Bit `i` selects input coordinate `i` for the group sum. -/
def scalar {n : ℕ} (a : Nat) (x : Fin n → G) : G :=
  ∑ i : Fin n, if a.testBit i then x i else 0

def observation {n : ℕ} (w : Array Nat) (x : Fin n → G) (j : Fin w.size) : G :=
  scalar w[j] x

theorem scalar_xor {n : ℕ} (a b : Nat) (x : Fin n → G) :
    scalar (a ^^^ b) x = scalar a x + scalar b x := by
  unfold scalar
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [ZModModule.add_self]

def combine (w : Array Nat) (js : List Nat) : Nat :=
  js.foldr (fun j rest => w[j]?.getD 0 ^^^ rest) 0

def combineValue {m : Nat} (y : Fin m → G) (js : List Nat) : G :=
  js.foldr (fun j rest => (if h : j < m then y ⟨j,h⟩ else 0) + rest) 0

theorem combination_sound {n : ℕ} (w : Array Nat) (js : List Nat) (x : Fin n → G) :
    scalar (combine w js) x = combineValue (observation w x) js := by
  induction js with
  | nil => simp [combine, combineValue, scalar]
  | cons j js ih =>
    change scalar (w[j]?.getD 0 ^^^ combine w js) x =
      (if h : j < w.size then observation w x ⟨j,h⟩ else 0) + combineValue (observation w x) js
    rw [scalar_xor, ih]
    by_cases h : j < w.size
    · simp [h, observation]
    · simp [h, scalar]

/-- A change-of-coordinates witness reconstructs each output mask. -/
def reconstructs (source dest : Array Nat) (proofs : Array (List Nat)) : Prop :=
  ∀ j : Fin dest.size, combine source (proofs[j.val]?.getD []) = dest[j]

instance (source dest : Array Nat) (proofs : Array (List Nat)) :
    Decidable (reconstructs source dest proofs) := by unfold reconstructs; infer_instance

def reconstruct {w d : Array Nat} (js : Array (List Nat)) (y : Fin w.size → G) :
    Fin d.size → G := fun j => combineValue y (js[j.val]?.getD [])

theorem realizes {w d : Array Nat} {n : ℕ} {js : Array (List Nat)} (h : reconstructs w d js) (x : Fin n → G) :
    reconstruct (d := d) js (observation w x) = observation d x := by
  funext j
  unfold reconstruct
  rw [← combination_sound, h]
  rfl

variable [Fintype G]

noncomputable def entropyOf {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (w : Array Nat) : ℝ :=
  entropy (P.map (observation w))

/-- The two joined sources can reconstruct the upper tuple using a separate list of
coefficients from each source. -/
def joins (w z u : Array Nat) (left right : Array (List Nat)) : Prop :=
  ∀ j : Fin u.size, combine w (left[j.val]?.getD []) ^^^ combine z (right[j.val]?.getD []) = u[j]

instance (w z u : Array Nat) (left right : Array (List Nat)) :
    Decidable (joins w z u left right) := by unfold joins; infer_instance

theorem submodular {w z i u : Array Nat} {wi zi wl zr : Array (List Nat)}
    (hw : reconstructs w i wi) (hz : reconstructs z i zi) (hu : joins w z u wl zr)
    (hr : u.size + i.size = w.size + z.size)
    {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (t : ℝ) :
    (entropyOf P u - u.size * t) + (entropyOf P i - i.size * t) ≤
      (entropyOf P w - w.size * t) + (entropyOf P z - z.size * t) := by
  let pair := fun x : Fin n → G => (observation w x, observation z x)
  let f := fun y : (Fin w.size → G) × (Fin z.size → G) =>
    fun j : Fin u.size => combineValue y.1 (wl[j.val]?.getD []) + combineValue y.2 (zr[j.val]?.getD [])
  have hf : f ∘ pair = observation u := by
    funext x j
    change combineValue (observation w x) _ + combineValue (observation z x) _ = _
    rw [← combination_sound, ← combination_sound, ← scalar_xor, hu j]
    rfl
  have hc : ∀ x : Fin n → G,
      reconstruct (d := i) wi (observation w x) = reconstruct zi (observation z x) :=
    fun x => (realizes hw x).trans (realizes hz x).symm
  have H := entropy_common_function P (observation w) (observation z)
    (reconstruct (d := i) wi) (reconstruct (d := i) zi) hc
  have hi : reconstruct (d := i) wi ∘ observation w = (observation i : (Fin n → G) → _) :=
    funext (realizes hw)
  rw [hi] at H
  have hp := entropy_map_le (P.map pair) f
  rw [← StdSimplex.map_comp, hf] at hp
  have hcard : (u.size : ℝ) + i.size = w.size + z.size := by exact_mod_cast hr
  have hs := congrArg (· * t) hcard
  change _ ≤ entropy (P.map pair) at hp
  change entropy (P.map pair) + _ ≤ _ at H
  unfold entropyOf
  linarith

structure RowWitness where
  w : Array Nat
  z : Array Nat
  i : Array Nat
  u : Array Nat
  wi : Array (List Nat)
  zi : Array (List Nat)
  wl : Array (List Nat)
  zr : Array (List Nat)

def RowWitness.valid (r : RowWitness) : Prop :=
  reconstructs r.w r.i r.wi ∧ reconstructs r.z r.i r.zi ∧
    joins r.w r.z r.u r.wl r.zr ∧ r.u.size + r.i.size = r.w.size + r.z.size

instance (r : RowWitness) : Decidable r.valid := by unfold RowWitness.valid; infer_instance

theorem RowWitness.sound (r : RowWitness) (h : r.valid) {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (t : ℝ) :
    (entropyOf P r.u - r.u.size*t) + (entropyOf P r.i - r.i.size*t) ≤
      (entropyOf P r.w - r.w.size*t) + (entropyOf P r.z - r.z.size*t) :=
  submodular h.1 h.2.1 h.2.2.1 h.2.2.2 P t


end MartonPFR.BinaryRows

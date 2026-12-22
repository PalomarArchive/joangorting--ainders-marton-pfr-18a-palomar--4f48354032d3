module

public import MartonPFR.Coarsening


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α G : Type} [Fintype α] [Fintype G] [AddCommGroup G]

def shiftJoint (J : StdSimplex ℝ (α × G)) (t : α → G) : StdSimplex ℝ (α × G) :=
  J.map (fun p => (p.1, p.2+t p.1))

theorem shiftJoint_weight (J : StdSimplex ℝ (α × G)) (t : α → G) (a : α) (x : G) :
    (shiftJoint J t).weights (a,x) = J.weights (a,x-t a) := by
  rw [shiftJoint, map_weight, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Prod.mk.injEq, ite_and]
  have helper (y : G) : ∑ i, (if i = a then if y+t i=x then J.weights (i,y) else 0 else 0) =
      if y+t a=x then J.weights (a,y) else 0 := by simp
  simp_rw [helper]
  simp [← eq_sub_iff_add_eq]

theorem shiftJoint_first (J : StdSimplex ℝ (α × G)) (t : α → G) :
    firstMarginal (shiftJoint J t) = firstMarginal J := by
  rw [firstMarginal_eq_map, firstMarginal_eq_map, shiftJoint, ← StdSimplex.map_comp]
  rfl

theorem posteriorCost_shift (J : StdSimplex ℝ (α × G)) (t : α → G)
    (a : StdSimplex ℝ G → ℝ) (ha : ∀ F t, a (translate F t) = a F) :
    posteriorCost a (shiftJoint J t) = posteriorCost a J := by
  unfold posteriorCost
  rw [shiftJoint_first]
  apply Finset.sum_congr rfl
  intro i _
  rcases ((firstMarginal J).weights_nonneg i).eq_or_lt with hz | hi
  · simp [← hz]
  · have eqn : conditioned (shiftJoint J t) i = translate (conditioned J i) (t i) := by
      ext x
      apply mul_left_cancel₀ hi.ne'
      calc
        _ = (shiftJoint J t).weights (i,x) := by rw [← shiftJoint_first J t, disintegrate_weight]
        _ = J.weights (i, x-t i) := shiftJoint_weight _ _ _ _
        _ = _ := (disintegrate_weight J i (x-t i)).symm
    rw [eqn,ha]

namespace BinaryRows

variable [Module (ZMod 2) G]

def flagTable {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (w : Array Nat) (v : Nat) :
    StdSimplex ℝ ((Fin w.size → G) × G) :=
  P.map (fun x => (observation w x, scalar v x))

def flagCost {n : ℕ} (a : StdSimplex ℝ G → ℝ) (P : StdSimplex ℝ (Fin n → G))
    (w : Array Nat) (v : Nat) : ℝ := posteriorCost a (flagTable P w v)

theorem conditional_rows {w z : Array Nat} {v shift : Nat} {wz : Array (List Nat)} {ws : List Nat}
    (hsub : reconstructs w z wz) (hshift : combine w ws = shift)
    {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) :
    0 ≤ flagCost (potential τ) P z (v ^^^ shift) - flagCost (potential τ) P w v ∧
    flagCost (potential τ) P z (v ^^^ shift) - flagCost (potential τ) P w v ≤
      2 * (flagCost entropy P z (v ^^^ shift) - flagCost entropy P w v) := by
  let L := flagTable P w v
  let t := fun y : Fin w.size → G => combineValue y ws
  let J := shiftJoint L t
  let f := reconstruct (w := w) (d := z) wz (G := G)
  have he : J.map (fun p => (f p.1,p.2)) = flagTable P z (v ^^^ shift) := by
    change ((P.map (fun x => (observation w x, scalar v x))).map _).map _ = _
    rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
    unfold flagTable
    congr 1
    funext x
    change (reconstruct wz (observation w x), scalar v x + combineValue (observation w x) ws) =
      (observation z x, scalar (v ^^^ shift) x)
    rw [realizes hsub, scalar_xor, ← hshift, combination_sound]
  have HP : posteriorCost (potential τ) J = flagCost (potential τ) P w v :=
    posteriorCost_shift _ _ _ (fun F a => by simp [potential, h.shift])
  have HH : posteriorCost entropy J = flagCost entropy P w v :=
    posteriorCost_shift _ _ _ entropy_translate
  have H := h.coarsening_rows J f
  dsimp only at H
  rw [he,HP,HH] at H
  exact H

structure ConditioningWitness where
  w : Array Nat
  z : Array Nat
  v : Nat
  shift : Nat
  toCoarse : Array (List Nat)
  toShift : List Nat

def ConditioningWitness.valid (r : ConditioningWitness) : Prop :=
  reconstructs r.w r.z r.toCoarse ∧ combine r.w r.toShift = r.shift

instance (r : ConditioningWitness) : Decidable r.valid := by
  unfold ConditioningWitness.valid
  infer_instance

theorem ConditioningWitness.sound (r : ConditioningWitness) (hr : r.valid)
    {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) :
    0 ≤ flagCost (potential τ) P r.z (r.v ^^^ r.shift) - flagCost (potential τ) P r.w r.v ∧
    flagCost (potential τ) P r.z (r.v ^^^ r.shift) - flagCost (potential τ) P r.w r.v ≤
      2 * (flagCost entropy P r.z (r.v ^^^ r.shift) - flagCost entropy P r.w r.v) :=
  conditional_rows hr.1 hr.2 P h

omit [Module (ZMod 2) G] in
theorem kl_flag_potential (R : StdSimplex ℝ G) {n : ℕ} (P : StdSimplex ℝ (Fin n → G))
    (w : Array Nat) (v : Nat) :
    flagCost (potential (klPenalty R)) P w v =
      2 * flagCost (klProjection R) P w v + 2 * flagCost entropy P w v - entropy R := by
  unfold flagCost posteriorCost
  let L := flagTable P w v
  have E (F : StdSimplex ℝ G) :
      potential (klPenalty R) F = 2 * klProjection R F + 2 * entropy F - entropy R := by
    unfold potential klPenalty
    ring
  simp_rw [E, mul_sub, mul_add, mul_left_comm _ (2:ℝ), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

theorem ConditioningWitness.kl (r : ConditioningWitness) (hr : r.valid)
    {n : ℕ} (P : StdSimplex ℝ (Fin n → G)) (R : StdSimplex ℝ G) :
    0 ≤ flagCost (klProjection R) P r.w r.v - flagCost (klProjection R) P r.z (r.v ^^^ r.shift) ∧
    flagCost (klProjection R) P r.w r.v - flagCost (klProjection R) P r.z (r.v ^^^ r.shift) ≤
      flagCost entropy P r.z (r.v ^^^ r.shift) - flagCost entropy P r.w r.v := by
  obtain ⟨hl,hu⟩ := r.sound hr P (admissible_klPenalty R)
  simp_rw [kl_flag_potential] at hl hu
  constructor <;> linarith


end BinaryRows
end
end MartonPFR

module

public import MartonPFR.KLSymmetrization
public import MartonPFR.ConditionalRows

open Convexity
open scoped Classical

@[expose] public section

namespace MartonPFR

inductive KLCoordinate where
  | objective
  | distance
  | centered (width : Nat) (rows : Array Nat)
  | projection (width : Nat) (base : Array Nat) (output : Nat)
  deriving DecidableEq

noncomputable def KLCoordinate.value {G : Type} [Fintype G] [AddCommGroup G]
    (P : StdSimplex ℝ G) : KLCoordinate → ℝ
  | .objective => optimum P
  | .distance => ruzsaDistance P P
  | .centered n w => BinaryRows.entropyOf (powerLaw n P) w - w.size * entropy P
  | .projection n w v => BinaryRows.flagCost (klProjection P) (powerLaw n P) w v

def KLCoordinateCenter (k : KLCoordinate) : Option (Nat × Array Nat) :=
  match k with
  | .distance => some (2, #[3])
  | .centered n w => some (n, w)
  | _ => none

theorem centered_pair {G : Type} [Fintype G] [AddCommGroup G] (P : StdSimplex ℝ G) :
    BinaryRows.entropyOf (powerLaw 2 P) #[3] - entropy P = ruzsaDistance P P := by
  let e : (Fin 2 → G) ≃ G × G := finTwoArrowEquiv G
  have he : (powerLaw 2 P).map e = independent P P := by
    ext ⟨x, y⟩
    rw [reindex_map_equiv]
    change (∏ i : Fin 2, P.weights (e.symm (x, y) i)) = P.weights x * P.weights y
    rw [Fin.prod_univ_two]
    rfl
  have hadd : (independent P P).map (fun p => p.1 + p.2) = convolve P P := by
    ext z
    rw [map_weight]
    simp only [Fintype.sum_prod_type, independent, lawOfWeights_apply, convolve]
    apply Finset.sum_congr rfl
    intro x _
    have eqn (y : G) : x + y = z ↔ y = z - x := by rw [add_comm, eq_sub_iff_add_eq]
    simp_rw [eqn]
    simp
  let v : (Fin (#[3] : Array Nat).size → G) → G := fun z => z 0
  have hinj : Function.Injective v := by
    intro x y heq
    funext j
    have H : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst H
    exact heq
  have H := entropy_map_injective ((powerLaw 2 P).map (BinaryRows.observation #[3])) _ hinj
  rw [← StdSimplex.map_comp] at H
  have obs : v ∘ (BinaryRows.observation #[3] : (Fin 2 → G) → _) = (fun p : G × G => p.1 + p.2) ∘ e := by
    funext x
    change BinaryRows.scalar 3 x = x 0 + x 1
    rw [BinaryRows.scalar, Fin.sum_univ_two]
    rfl
  rw [obs, StdSimplex.map_comp, he, hadd] at H
  unfold BinaryRows.entropyOf ruzsaDistance
  linarith

theorem coordinateCenter_value {G : Type} [Fintype G] [AddCommGroup G]
    {k : KLCoordinate} {n : Nat} {w : Array Nat}
    (h : KLCoordinateCenter k = some (n, w)) (P : StdSimplex ℝ G) :
    k.value P = BinaryRows.entropyOf (powerLaw n P) w - w.size * entropy P := by
  cases k <;> simp only [KLCoordinateCenter, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    simpa [KLCoordinate.value] using (centered_pair P).symm
  · obtain ⟨rfl, rfl⟩ := h
    rfl

end MartonPFR

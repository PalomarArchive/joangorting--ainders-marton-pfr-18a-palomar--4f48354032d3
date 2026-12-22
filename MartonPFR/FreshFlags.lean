module

public import MartonPFR.ObservedFlags


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section

variable {α G : Type} [Fintype α] [Fintype G] [AddCommGroup G]

omit [AddCommGroup G] in
theorem posteriorCost_independent (τ : StdSimplex ℝ G → ℝ) (L : StdSimplex ℝ α)
    (P : StdSimplex ℝ G) : posteriorCost τ (independent L P) = τ P := by
  let J := independent L P
  have hm : firstMarginal J = L := by
    ext a
    simp [J,firstMarginal,independent,← Finset.mul_sum]
  have term (a : α) : (firstMarginal J).weights a * τ (conditioned J a) = L.weights a * τ P := by
    rw [hm]
    rcases (L.weights_nonneg a).eq_or_lt with hz | hp
    · simp [← hz]
    · have h : conditioned J a = P := by
        ext t
        apply mul_left_cancel₀ hp.ne'
        rw [← hm,disintegrate_weight,hm]
        rfl
      rw [h]
  unfold posteriorCost
  change (∑ a, (firstMarginal J).weights a * τ (conditioned J a)) = _
  simp only [term,← Finset.sum_mul,StdSimplex.total_of_fintype,one_mul]

namespace BinaryRows

variable {n : Nat}

omit [Fintype G] in
theorem scalar_unit (k : Fin n) (x : Fin n → G) : scalar (2^k.val) x = x k := by
  have E (i : Fin n) : k.val = i.val ↔ k = i := Fin.val_inj
  simp [scalar,Nat.testBit_two_pow,E]

omit [AddCommGroup G] in
theorem input_coordinate (P : Fin n → StdSimplex ℝ G) (k : Fin n) :
    (independentInputs P).map (fun x => x k) = P k := by
  let e : Fin 1 ↪ Fin n := ⟨fun _ => k,fun _ _ _ => Subsingleton.elim _ _⟩
  let u := Equiv.funUnique (Fin 1) G
  have H := congrArg (StdSimplex.map (R := ℝ) u) (selectedInputs e P)
  rw [← StdSimplex.map_comp] at H
  refine H.trans ?_
  ext x
  rw [reindex_map_equiv]
  change (∏ i : Fin 1, (P (e i)).weights (u.symm x i)) = _
  rw [Fin.prod_univ_one]
  rfl

theorem flagCost_fresh_unit (P : Fin n → StdSimplex ℝ G) (w : Array Nat)
    (τ : StdSimplex ℝ G → ℝ) (k : Fin n) (hw : outsideMask (2^k.val) w = true) :
    flagCost τ (independentInputs P) w (2^k.val) = τ (P k) := by
  have hf (x y : Fin n → G) (h : ∀ i ∈ ({k}ᶜ : Finset (Fin n)), x i = y i) :
      observation w x = observation w y := by
    funext j
    unfold observation scalar
    apply Finset.sum_congr rfl
    intro i _
    by_cases H : w[j.val].testBit i = true
    · have hv : w[j.val] &&& 2^k.val = 0 := beq_iff_eq.mp (List.all_eq_true.mp hw w[j] (by simp))
      have ne : i ≠ k := by
        rintro rfl
        have := congrArg (fun z : Nat => z.testBit i.val) hv
        simp [Nat.testBit_and,H] at this
      simp [H,h i (by simpa using ne)]
    · simp [H]
  have H := disjoint_block_map P ({k}ᶜ) (observation w) (fun x => x k) hf
    (fun x y h => h k (by simp))
  unfold flagCost flagTable
  simp_rw [scalar_unit,H,input_coordinate,posteriorCost_independent]

/-- At the finer label the distinguished input is still independent of every
observation. Forgetting observations and a label-dependent shift can only lower KL. -/
theorem fresh_projection [Module (ZMod 2) G] (P : StdSimplex ℝ G) (w : ConditioningWitness)
    (hw : w.valid) (k : Fin n) (hv : w.v = 2^k.val) (hd : outsideMask (2^k.val) w.w = true) :
    flagCost (klProjection P) (powerLaw n P) w.z (w.v ^^^ w.shift) = 0 := by
  have H := (w.kl hw (powerLaw n P) P).1
  have F : flagCost (klProjection P) (powerLaw n P) w.w w.v = 0 := by
    rw [hv, powerLaw,flagCost_fresh_unit _ _ _ k hd,klProjection_self]
  have N : 0 ≤ flagCost (klProjection P) (powerLaw n P) w.z (w.v ^^^ w.shift) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (StdSimplex.weights_nonneg _) (klProjection_nonneg _ _)
  linarith

end BinaryRows
end
end MartonPFR

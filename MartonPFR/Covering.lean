module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic


@[expose] public section

open scoped Pointwise

namespace MartonPFR

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Points of a subgroup as a finite set. -/
noncomputable def points (H : AddSubgroup G) : Finset G := by
  classical
  exact (H : Set G).toFinset

@[simp] theorem mem_points {x : G} {H : AddSubgroup G} : x ∈ points H ↔ x ∈ H := by
  classical
  simp [points]

@[simp] theorem card_points (H : AddSubgroup G) : (points H).card = Nat.card H := by
  classical
  simp [points, Nat.card_eq_fintype_card]

variable [DecidableEq G]

/-- The nonempty slice is contained in one coset and in the original set. -/
theorem cover_by_slice (A B : Finset G) (V : AddSubgroup G) (t : G)
    (hB : B.Nonempty) (hBA : B ⊆ A) (ht : ∀ b ∈ B, b - t ∈ V) :
    ∃ T : Finset G, A ⊆ T + points V ∧
      (T.card : ℝ) ≤ (A + A).card / (B.card : ℝ) := by
  have hm : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hsum : (A + B).card ≤ (A + A).card :=
    Finset.card_le_card (Finset.add_subset_add_left hBA)
  obtain ⟨T, _, hT, hcover⟩ := Finset.ruzsa_covering_add (A := A) hB
    (K := ((A + A).card : ℝ) / B.card) (by
      rw [div_mul_cancel₀ _ hm.ne']
      exact_mod_cast hsum)
  refine ⟨T, hcover.trans (Finset.add_subset_add_left ?_), hT⟩
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
  simpa using V.sub_mem (ht a ha) (ht b hb)

theorem shrink_cover (H : AddSubgroup G) {H' : AddSubgroup G} (h : H' ≤ H) :
    ∃ S : Finset G, points H ⊆ S + points H' ∧
      (S.card : ℝ) ≤ (Nat.card H : ℝ) / (Nat.card H' : ℝ) := by
  have hp : (points H').Nonempty := ⟨0, mem_points.mpr H'.zero_mem⟩
  have hp' : (0 : ℝ) < Nat.card H' := by exact_mod_cast Nat.card_pos
  have hs : points H + points H' ⊆ points H := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact mem_points.mpr (H.add_mem (mem_points.mp ha) (h (mem_points.mp hb)))
  obtain ⟨S, _, hS, hcover⟩ := Finset.ruzsa_covering_add (A := points H) hp
    (K := (Nat.card H : ℝ) / Nat.card H') (by
      rw [card_points, div_mul_cancel₀ _ hp'.ne']
      exact_mod_cast (Finset.card_le_card hs).trans_eq (card_points H))
  refine ⟨S, hcover.trans (Finset.add_subset_add_left ?_), hS⟩
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
  exact mem_points.mpr (H'.sub_mem (mem_points.mp ha) (mem_points.mp hb))

/-- The factor two pays for rounding the size of the subgroup down to a power of two. -/
theorem covering_of_dense_slice [Module (ZMod 2) G]
    (A B : Finset G) (V : AddSubgroup G) (t : G) (c : ℝ)
    (hB : B.Nonempty) (hBA : B ⊆ A) (ht : ∀ b ∈ B, b - t ∈ V)
    (hslice : (A.card : ℝ) * Nat.card V ≤
      (((A + A).card : ℝ) / A.card) ^ c * B.card ^ (2 : ℕ)) :
    ∃ (H : AddSubgroup G) (T : Finset G), Nat.card H ≤ A.card ∧
      A ⊆ T + points H ∧ (T.card : ℝ) ≤
        2 * (((A + A).card : ℝ) / A.card) ^ (c + 1) := by
  classical
  set K : ℝ := ((A + A).card : ℝ) / A.card
  have ha : (0 : ℝ) < A.card := by exact_mod_cast (hB.mono hBA).card_pos
  have hm : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hK : 0 < K := div_pos (by exact_mod_cast ((hB.mono hBA).add (hB.mono hBA)).card_pos) ha
  have hKA : K * A.card = (A + A).card := div_mul_cancel₀ _ ha.ne'
  have hmA : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hBA
  have hmV : (B.card : ℝ) ≤ Nat.card V := by
    have him : B.image (· - t) ⊆ points V := by simpa [Finset.image_subset_iff] using ht
    have hcard := Finset.card_le_card him
    rw [Finset.card_image_of_injective _ (sub_left_injective (b := t)), card_points] at hcard
    exact_mod_cast hcard
  obtain ⟨T, hcover, hT⟩ := cover_by_slice A B V t hB hBA ht
  change (A.card : ℝ) * Nat.card V ≤ K ^ c * B.card ^ (2 : ℕ) at hslice
  rw [← hKA] at hT
  rw [Real.rpow_add_one hK.ne']
  by_cases hVA : Nat.card V ≤ A.card
  · refine ⟨V, T, hVA, hcover, ?_⟩
    have hd : (A.card : ℝ) ≤ K ^ c * B.card := by
      apply (mul_le_mul_iff_left₀ hm).mp
      calc
        _ = (A.card : ℝ) * B.card := by ring
        _ ≤ (A.card : ℝ) * Nat.card V := by gcongr
        _ ≤ _ := hslice
        _ = _ := by ring
    apply hT.trans
    rw [div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left hd hK.le, Real.rpow_pos_of_pos hK c]
  · let W := AddSubgroup.toZModSubmodule 2 V
    obtain ⟨W', hs, hl, hle⟩ := ZModModule.exists_submodule_subset_card_le Nat.prime_two W
      (k := A.card) (le_of_not_ge hVA) (by exact_mod_cast ha.ne')
    let H := W'.toAddSubgroup
    obtain ⟨S, hHS, hS⟩ := shrink_cover V (H' := H) hle
    refine ⟨H, T + S, hs, ?_, ?_⟩
    · rw [add_assoc]
      exact hcover.trans (Finset.add_subset_add_left hHS)
    have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
    have hl' : (A.card : ℝ) ≤ 2 * Nat.card H := by exact_mod_cast hl.le
    have hv : (Nat.card V : ℝ) ≤ K ^ c * B.card := by
      apply (mul_le_mul_iff_left₀ hm).mp
      calc
        _ ≤ (A.card : ℝ) * Nat.card V := by
          nlinarith [mul_le_mul_of_nonneg_right hmA (Nat.cast_nonneg (Nat.card V) : (0 : ℝ) ≤ _)]
        _ ≤ _ := hslice
        _ = _ := by ring
    have hround : (A.card : ℝ) / Nat.card H ≤ 2 := (div_le_iff₀ hH).mpr hl'
    have hcost : (Nat.card V : ℝ) / B.card ≤ K ^ c := (div_le_iff₀ hm).mpr hv
    calc
      ((T + S).card : ℝ) ≤ T.card * (S.card : ℝ) := by exact_mod_cast Finset.card_add_le
      _ ≤ (K * A.card / B.card) * (Nat.card V / (Nat.card H : ℝ)) :=
        mul_le_mul hT hS (by positivity) (by positivity)
      _ = K * ((A.card : ℝ) / Nat.card H) * (Nat.card V / (B.card : ℝ)) := by ring
      _ ≤ K * 2 * K ^ c := by gcongr
      _ = _ := by ring

end MartonPFR

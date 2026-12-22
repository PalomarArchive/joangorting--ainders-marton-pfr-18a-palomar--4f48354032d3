/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MartonPFR.StageBootstrap
public import MartonPFR.Covering
public import MartonPFR.Seeds
public import MartonPFR.FastStage

open Convexity
open scoped Classical Pointwise

@[expose] public section

namespace MartonPFR

open Certificate

/-- Pure-KL diagram licenses without any common-bootstrap dependency:
supplies `pair` unconditionally at `general = 16` via `Admissible.initial_pair`. -/
theorem special_licenses_pure {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (points : Array KLCurvePoint) {β base scale z : ℝ} (hcap : UniversalKL β) (hβ : 0 ≤ β)
    (hs : 1 ≤ scale) (hz : 1 ≤ z) (lecap : β ≤ (scale * z) * base)
    (input : SpecialFamily points scale z) (P : StdSimplex ℝ G) :
    DiagramLicenses (ScaledPenalty P (scale * z)) base 16 points := by
  let k := scale * z
  have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le hs hz
  have pos : 0 < k := by linarith
  have eqn : ScaledPenalty P k = (fun F => klPenalty P F / k) := by
    funext F
    simp [ScaledPenalty, div_eq_inv_mul]
  have adm : Admissible (ScaledPenalty P k) := eqn ▸ (admissible_klPenalty P).scaled hk
  have minEq : minimumCost (ScaledPenalty P k) = k⁻¹ * optimum P := by
    change minimumCost (fun F => k⁻¹ * klPenalty P F) = _
    rw [minimumCost_smul _ (inv_nonneg.mpr pos.le), minimumCost_klPenalty]
  constructor
  · intro I _ w F
    have K := ensemble_kl_transfer P w F hβ
      (fun m n => (klBound_iff_optimum _).1 (hcap (Fin n → Fin m → G)))
    have fee : 2 * meanCost (klPenalty P) w F =
        2 * meanCost (klProjection P) w F + meanCost entropy w F - entropy P := by
      have E (Q : StdSimplex ℝ G) : 2 * klPenalty P Q = 2 * klProjection P Q + entropy Q - entropy P := by
        unfold klPenalty
        ring
      unfold meanCost
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm (2 : ℝ), E, mul_sub, mul_add, mul_left_comm _ (2 : ℝ),
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        StdSimplex.total_of_fintype, one_mul]
    have nonneg : 0 ≤ ensembleDistance w F := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (StdSimplex.weights_nonneg _) (ruzsaDistance_nonneg _ _)
    have L := mul_le_mul_of_nonneg_right lecap nonneg
    change minimumCost (ScaledPenalty P k) ≤ _
    rw [minEq, show meanCost (ScaledPenalty P (scale * z)) w F = k⁻¹ * meanCost (klPenalty P) w F from
      meanCost_smul _ _ _ _]
    apply (mul_le_mul_iff_right₀ pos).mp
    simp only [mul_add, mul_left_comm k (2 : ℝ), ← mul_assoc k k⁻¹, mul_inv_cancel₀ pos.ne', one_mul]
    dsimp only [k]
    linarith
  · intro X Y
    obtain ⟨H, hH⟩ := adm.initial_pair X Y
    exact (minimumCost_le _ H).trans hH
  · intro j w F
    have H := input G P j w F
    change minimumCost (ScaledPenalty P k) ≤ _
    rw [minEq, show meanCost (ScaledPenalty P (scale * z)) w F = k⁻¹ * meanCost (klPenalty P) w F from
      meanCost_smul _ _ _ _]
    apply (mul_le_mul_iff_right₀ pos).mp
    simp only [mul_add, mul_left_comm k (2 : ℝ), ← mul_assoc k k⁻¹, mul_inv_cancel₀ pos.ne', one_mul]
    unfold KLCurvePoint.charge at H
    dsimp only [k]
    linarith only [H]

theorem special_cyclic_step_pure (ps : Array KLCurvePoint)
    {β base s z ρ : ℝ} (hcap : UniversalKL β) (hβ : 0 ≤ β) (hs : 1 ≤ s) (hz : 1 ≤ z) (hr : 0 ≤ ρ)
    (lecap : β ≤ (s * z) * base) (prior : SpecialFamily ps s z)
    (rows : SymmetricRows ps base 16 ρ) :
    SpecialFamily ps s (z * ρ) := by
  intro T _ _ _ P j w F
  let p := ps[j]
  let a := p.a / (p.den : ℝ)
  let b := p.b / (p.den : ℝ)
  let k := s * z
  have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le hs hz
  have pos : 0 < k := by linarith
  have result := kl_cyclic_symmetrization P w F (a := (k * ρ) * a) (b := (k * ρ) * b)
      (by dsimp [a]; positivity) (by dsimp [b]; positivity) (fun n W K inv => by
        let R := powerLaw n P
        let φ := ScaledPenalty R k
        have had : Admissible φ := by
          have E : φ = (fun Q => klPenalty R Q / k) := by
            funext Q; simp [φ, ScaledPenalty, div_eq_inv_mul]
          exact E ▸ (admissible_klPenalty R).scaled hk
        have H := rows _ φ had (special_licenses_pure ps hcap hβ hs hz lecap prior R) j W K inv
        have B := undo_scale (klPenalty R) W K _ pos H
        rw [minimumCost_klPenalty] at B
        dsimp only [a, b, p, KLCurvePoint.charge] at B ⊢
        linarith only [B])
  dsimp only [a, b, p, k, KLCurvePoint.charge] at result ⊢
  linarith only [result]

/-- Close the cyclic KL curve directly from pure-KL inner rows, with zero common bootstrap! -/
theorem close_pure_kl_curve (ps : Array KLCurvePoint) {base ρ : ℝ}
    (hbase : 0 < base) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ha : ∀ j : Fin ps.size, (1 : ℝ) ≤ ps[j].a / (ps[j].den : ℝ))
    (hb : ∀ j : Fin ps.size, (1 : ℝ) ≤ ps[j].b / (ps[j].den : ℝ))
    (rows : SymmetricRows ps base 16 ρ) :
    ∀ {β : ℝ}, UniversalKL β →
      ∀ (G : Type) [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] (P : StdSimplex ℝ G)
        (j : Fin ps.size),
        KLCyclicLicense P (max 1 (β / base) * (ps[j].a / (ps[j].den : ℝ)))
          (max 1 (β / base) * (ps[j].b / (ps[j].den : ℝ))) := by
  intro β hcap G _ _ _ P j w F
  let s := max 1 (β / base)
  have hs : 1 ≤ s := le_max_left _ _
  have bx : β ≤ s * base := (div_le_iff₀ hbase).1 (le_max_right _ _)
  have K : SpecialFamily ps s 1 := by
    apply special_bootstrap ps hs hρ0 hρ1 (special_initial ps hs ha hb)
    intro z hz prior
    have M : max β 0 ≤ (s * z) * base := by
      have hsb := le_mul_of_one_le_right (by linarith : 0 ≤ s) hz
      exact max_le (bx.trans (mul_le_mul_of_nonneg_right hsb hbase.le)) (by positivity)
    exact special_cyclic_step_pure ps (hcap.mono (le_max_left _ _)) (le_max_right _ _)
      hs hz hρ0 M prior rows
  have R := K G P j w F
  dsimp only [s, mul_one, KLCurvePoint.charge] at R
  linarith only [R]

theorem elementary_universal_kl : UniversalKL 16 := by
  intro G _ _ _
  exact initial_kl

/-- Final bridge from `UniversalKL c` to the exact `Submodule (ZMod 2)` statement of `Challenge.lean`. -/
theorem covering_subspace_of_universal_kl {c : ℝ} (hc : 0 ≤ c) (hkl : UniversalKL c)
    (n : ℕ) (A : Finset (Fin n → ZMod 2)) (hA : A.Nonempty)
    (K : ℝ) (hK : ((A + A).card : ℝ) ≤ K * A.card) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (T : Finset (Fin n → ZMod 2)),
      Nat.card H ≤ A.card ∧
      A ⊆ T + (H : Set (Fin n → ZMod 2)).toFinset ∧
      (T.card : ℝ) ≤ 2 * K ^ (c + 1) := by
  obtain ⟨H0, T, hH0, hcov, hT⟩ := covering_of_kl_subgroup_bound hc (hkl (Fin n → ZMod 2)) A hA
  let H : Submodule (ZMod 2) (Fin n → ZMod 2) := AddSubgroup.toZModSubmodule 2 H0
  have hcard : Nat.card H = Nat.card H0 := rfl
  have hpts : (H : Set (Fin n → ZMod 2)).toFinset = points H0 := rfl
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hAA_ge : (A.card : ℝ) ≤ (A + A).card := by
    obtain ⟨a0, ha0⟩ := hA
    have hinj : A.image (· + a0) ⊆ A + A := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.add_mem_add ha ha0
    have hle := Finset.card_le_card hinj
    rw [Finset.card_image_of_injective _ (add_left_injective a0)] at hle
    exact_mod_cast hle
  have hratio_le : ((A + A).card : ℝ) / A.card ≤ K := (div_le_iff₀ hApos).mpr hK
  have hratio_pos : (0 : ℝ) < ((A + A).card : ℝ) / A.card :=
    div_pos (lt_of_lt_of_le hApos hAA_ge) hApos
  have hpow : (((A + A).card : ℝ) / A.card) ^ (c + 1) ≤ K ^ (c + 1) :=
    Real.rpow_le_rpow hratio_pos.le hratio_le (by linarith)
  refine ⟨H, T, hcard.symm ▸ hH0, hpts.symm ▸ hcov, ?_⟩
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)]

end MartonPFR

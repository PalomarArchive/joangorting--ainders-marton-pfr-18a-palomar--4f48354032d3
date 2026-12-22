module

public import MartonPFR.CommonBootstrap
public import MartonPFR.KLStageLicenses


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section
open Certificate

variable {G : Type} [Fintype G] [AddCommGroup G]

structure DiagramLicenses (σ : StdSimplex ℝ G → ℝ) (diag general : ℝ) (points : Array KLCurvePoint) : Prop where
  ensemble {I : Type} [Fintype I] (w : StdSimplex ℝ I) (F : I → StdSimplex ℝ G) :
    minimumCost σ ≤ 2*meanCost σ w F + diag*ensembleDistance w F
  pair (P Q : StdSimplex ℝ G) : minimumCost σ ≤ σ P + σ Q + general*ruzsaDistance P Q
  cyclic (j : Fin points.size) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) :
    minimumCost σ ≤ 2*meanCost σ w F + (points[j].a/(points[j].den:ℝ))*cyclicX w F +
      (points[j].b/(points[j].den:ℝ))*cyclicS w F

theorem CommonFamily.licenses {t : CommonTargets} {s : ℝ} (hs : 1 ≤ s) (h : CommonFamily t s 1)
    [Module (ZMod 2) G] (σ : StdSimplex ℝ G → ℝ) (hσ : Admissible (fun P => s*σ P)) :
    DiagramLicenses σ t.diagonal.value t.general.value t.points := by
  have pos : 0 < s := by linarith
  have C := h G σ hσ
  have H : CommonFamily t 1 s := by simpa using (commonFamily_scale t pos 1).1 h
  constructor
  · intro I _ w F
    have nonneg : 0 ≤ t.diagonal.value := by unfold KLCap.value; positivity
    have B := admissible_ensemble_transfer hσ w F (b := s*t.diagonal.value) (mul_nonneg pos.le nonneg)
      (fun n τ hτ P => by
        have D := (H (Fin n → G) τ (by simpa using hτ)).diagonal P
        simpa only [mul_assoc] using D)
    rw [minimumCost_smul _ pos.le,meanCost_smul] at B
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [B]
  · intro P Q
    simpa only [one_mul] using C.general P Q
  · intro j w F
    have B := C.cyclic j w F
    simpa only [KLCurvePoint.charge,one_mul,add_assoc] using B

def ScaledPenalty (P : StdSimplex ℝ G) (s : ℝ) (F : StdSimplex ℝ G) := s⁻¹ * klPenalty P F

def SpecialFamily (points : Array KLCurvePoint) (scale z : ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] [AddCommGroup T] [Module (ZMod 2) T] (P : StdSimplex ℝ T)
    (j : Fin points.size) (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T),
    optimum P ≤ 2*meanCost (klPenalty P) w F + scale*z*(points[j].charge (cyclicX w F) (cyclicS w F))

theorem specialFamily_mono {points : Array KLCurvePoint} {s a b : ℝ} (hs : 0 ≤ s)
    (hab : a ≤ b) (h : SpecialFamily points s a) : SpecialFamily points s b := by
  intro T _ _ _ P j w F
  apply (h T P j w F).trans
  gcongr
  exact (points[j]).charge_nonneg (cyclicX_nonneg _ _) (cyclicS_nonneg _ _)

theorem special_initial (points : Array KLCurvePoint) {s : ℝ} (hs : 1 ≤ s)
    (ha : ∀ j : Fin points.size, (1:ℝ) ≤ points[j].a/(points[j].den:ℝ))
    (hb : ∀ j : Fin points.size, (1:ℝ) ≤ points[j].b/(points[j].den:ℝ)) :
    SpecialFamily points s 16 := by
  intro T _ _ _ P j w F
  have H := (admissible_klPenalty P).initial_cyclic w F
  rw [minimumCost_klPenalty] at H
  have A := mul_le_mul_of_nonneg_right (ha j) (cyclicX_nonneg w F)
  have B := mul_le_mul_of_nonneg_right (hb j) (cyclicS_nonneg w F)
  have S := mul_le_mul_of_nonneg_right hs ((points[j]).charge_nonneg (cyclicX_nonneg w F) (cyclicS_nonneg w F))
  unfold KLCurvePoint.charge at *
  linarith

theorem special_bootstrap (points : Array KLCurvePoint) {s ρ : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (init : SpecialFamily points s 16)
    (step : ∀ z, 1 ≤ z → SpecialFamily points s z → SpecialFamily points s (z*ρ)) :
    SpecialFamily points s 1 := by
  apply bootstrap_scale (licensed := SpecialFamily points s) (s := 16) (by norm_num) hr hr' init
  intro z hz h
  exact specialFamily_mono (by linarith) (le_max_right _ _) (step z hz h)

theorem special_licenses {T : CommonTargets} (common : CommonFamily T 1 1)
    (points : Array KLCurvePoint) {β base scale z : ℝ} (hcap : UniversalKL β) (hβ : 0 ≤ β)
    (hs : 1 ≤ scale) (hz : 1 ≤ z) (lecap : β ≤ (scale*z)*base)
    (input : SpecialFamily points scale z) [Module (ZMod 2) G] (P : StdSimplex ℝ G) :
    DiagramLicenses (ScaledPenalty P (scale*z)) base T.general.value points := by
  let k := scale*z
  have hk : 1 ≤ k := one_le_mul_of_one_le_of_one_le hs hz
  have pos : 0 < k := by linarith
  have eqn : ScaledPenalty P k = (fun F => klPenalty P F / k) := by
    funext F
    simp [ScaledPenalty,div_eq_inv_mul]
  have adm : Admissible (ScaledPenalty P k) := eqn ▸ (admissible_klPenalty P).scaled hk
  have minEq : minimumCost (ScaledPenalty P k) = k⁻¹*optimum P := by
    change minimumCost (fun F => k⁻¹*klPenalty P F) = _
    rw [minimumCost_smul _ (inv_nonneg.mpr pos.le),minimumCost_klPenalty]
  constructor
  · intro I _ w F
    have K := ensemble_kl_transfer P w F hβ
      (fun m n => (klBound_iff_optimum _).1 (hcap (Fin n → Fin m → G)))
    have fee : 2*meanCost (klPenalty P) w F =
        2*meanCost (klProjection P) w F + meanCost entropy w F - entropy P := by
      have E (Q : StdSimplex ℝ G) : 2*klPenalty P Q = 2*klProjection P Q + entropy Q - entropy P := by
        unfold klPenalty
        ring
      unfold meanCost
      rw [Finset.mul_sum]
      simp_rw [mul_left_comm (2:ℝ),E,mul_sub,mul_add,mul_left_comm _ (2:ℝ),
        Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
        StdSimplex.total_of_fintype,one_mul]
    have nonneg : 0 ≤ ensembleDistance w F := Finset.sum_nonneg fun _ _ =>
      mul_nonneg (StdSimplex.weights_nonneg _) (ruzsaDistance_nonneg _ _)
    have L := mul_le_mul_of_nonneg_right lecap nonneg
    change minimumCost (ScaledPenalty P k) ≤ _
    rw [minEq,show meanCost (ScaledPenalty P (scale*z)) w F = k⁻¹*meanCost (klPenalty P) w F from meanCost_smul _ _ _ _]
    apply (mul_le_mul_iff_right₀ pos).mp
    simp only [mul_add,mul_left_comm k (2:ℝ),← mul_assoc k k⁻¹,mul_inv_cancel₀ pos.ne',one_mul]
    dsimp only [k]
    linarith
  · intro X Y
    simpa only [one_mul] using (common G _ (by simpa using adm)).general X Y
  · intro j w F
    have H := input G P j w F
    change minimumCost (ScaledPenalty P k) ≤ _
    rw [minEq,show meanCost (ScaledPenalty P (scale*z)) w F = k⁻¹*meanCost (klPenalty P) w F from meanCost_smul _ _ _ _]
    apply (mul_le_mul_iff_right₀ pos).mp
    simp only [mul_add,mul_left_comm k (2:ℝ),← mul_assoc k k⁻¹,mul_inv_cancel₀ pos.ne',one_mul]
    unfold KLCurvePoint.charge at H
    dsimp only [k]
    linarith only [H]

end
end MartonPFR

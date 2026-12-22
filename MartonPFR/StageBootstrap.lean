module

public import MartonPFR.FiniteLicenses
public import MartonPFR.KLSymmetrization


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
open Certificate
noncomputable section

def SymmetricRows (ps : Array KLCurvePoint) (diag gen ρ : ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] [AddCommGroup T] [Module (ZMod 2) T] (τ : StdSimplex ℝ T → ℝ),
    Admissible τ → DiagramLicenses τ diag gen ps → ∀ (j : Fin ps.size) (w : StdSimplex ℝ T) (F : T → StdSimplex ℝ T),
      (∀ c, translate (F c) c=F c) →
      minimumCost τ ≤ 2*meanCost τ w F + ρ * ps[j].charge (cyclicX w F) (cyclicS w F)

variable {G : Type} [Fintype G] [AddCommGroup G]
theorem admissible_unscale {s : ℝ} (hs : 1≤s) {τ : StdSimplex ℝ G → ℝ} (h : Admissible (fun P => s*τ P)) :
    Admissible τ := by
  have pos : 0<s := by linarith
  simpa only [mul_div_cancel_left₀ _ pos.ne'] using h.scaled hs

theorem undo_scale (φ : StdSimplex ℝ G → ℝ) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) (c : ℝ)
    {k : ℝ} (pos : 0<k)
    (h : minimumCost (fun P => k⁻¹*φ P) ≤ 2*meanCost (fun P => k⁻¹*φ P) w F + c) :
    minimumCost φ ≤ 2*meanCost φ w F + k*c := by
  rw [minimumCost_smul _ (inv_nonneg.mpr pos.le),meanCost_smul] at h
  have H := mul_le_mul_of_nonneg_left h pos.le
  rwa [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul,mul_add,mul_left_comm k,
    ← mul_assoc k k⁻¹,mul_inv_cancel₀ pos.ne',one_mul] at H

variable [Module (ZMod 2) G]

theorem common_cyclic_step {t : CommonTargets} {s ρ : ℝ} (hs : 1≤s) (hr : 0≤ρ)
    (prior : CommonFamily t s 1) (rows : SymmetricRows t.points t.diagonal.value t.general.value ρ)
    (τ : StdSimplex ℝ G → ℝ) (had : Admissible (fun P => s*τ P)) (j : Fin t.points.size)
    (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) :
    minimumCost τ ≤ 2*meanCost τ w F + ρ * t.points[j].charge (cyclicX w F) (cyclicS w F) := by
  let φ := fun P => s*τ P
  let p := t.points[j]
  let a := p.a/(p.den:ℝ)
  let b := p.b/(p.den:ℝ)
  have pos : 0<s := by linarith
  have data := admissible_cyclic_symmetrization had w F (a := (s*ρ)*a) (b := (s*ρ)*b)
      (by dsimp [a]; positivity) (by dsimp [b]; positivity) (fun n W K hinv => by
        let ψ := chainPower φ n
        let σ := fun P => s⁻¹*ψ P
        have E : (fun P => s*σ P)=ψ := by funext P; simp [σ,pos.ne']
        have scaled : Admissible (fun P => s*σ P) := E ▸ admissible_chainPower had n
        have D := rows _ σ (admissible_unscale hs scaled) (prior.licenses hs σ scaled) j W K hinv
        have B := undo_scale ψ W K _ pos D
        change minimumCost ψ ≤ 2*meanCost ψ W K + _ + _
        dsimp only [p,a,b,KLCurvePoint.charge] at B ⊢
        linarith only [B])
  rw [minimumCost_smul τ pos.le,meanCost_smul] at data
  apply (mul_le_mul_iff_right₀ pos).mp
  dsimp only [a,b,p,KLCurvePoint.charge] at data ⊢
  linarith only [data]

theorem special_cyclic_step {t : CommonTargets} (common : CommonFamily t 1 1) (ps : Array KLCurvePoint)
    {β base s z ρ : ℝ} (hcap : UniversalKL β) (hβ : 0≤β) (hs : 1≤s) (hz : 1≤z) (hr : 0≤ρ)
    (lecap : β≤(s*z)*base) (prior : SpecialFamily ps s z) (rows : SymmetricRows ps base t.general.value ρ) :
    SpecialFamily ps s (z*ρ) := by
  intro T _ _ _ P j w F
  let p := ps[j]
  let a := p.a/(p.den:ℝ)
  let b := p.b/(p.den:ℝ)
  let k := s*z
  have hk : 1≤k := one_le_mul_of_one_le_of_one_le hs hz
  have pos : 0<k := by linarith
  have result := kl_cyclic_symmetrization P w F (a := (k*ρ)*a) (b := (k*ρ)*b)
      (by dsimp [a]; positivity) (by dsimp [b]; positivity) (fun n W K inv => by
        let R := powerLaw n P
        let φ := ScaledPenalty R k
        have had : Admissible φ := by
          have E : φ=(fun Q => klPenalty R Q/k) := by funext Q; simp [φ,ScaledPenalty,div_eq_inv_mul]
          exact E ▸ (admissible_klPenalty R).scaled hk
        have H := rows _ φ had (special_licenses common ps hcap hβ hs hz lecap prior R) j W K inv
        have B := undo_scale (klPenalty R) W K _ pos H
        rw [minimumCost_klPenalty] at B
        dsimp only [a,b,p,KLCurvePoint.charge] at B ⊢
        linarith only [B])
  dsimp only [a,b,p,k,KLCurvePoint.charge] at result ⊢
  linarith only [result]

end
end MartonPFR

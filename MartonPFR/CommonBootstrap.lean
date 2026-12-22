module

public import MartonPFR.KLCatalog
public import MartonPFR.Sharper


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section
open Certificate

structure CommonTargets where
  diagonal : KLCap
  general : KLCap
  points : Array KLCurvePoint

def Certificate.KLCurvePoint.charge (q : KLCurvePoint) (x s : ℝ) : ℝ :=
  (q.a/(q.den:ℝ))*x + (q.b/(q.den:ℝ))*s

theorem Certificate.KLCurvePoint.charge_nonneg (q : KLCurvePoint) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    0 ≤ q.charge x s := by unfold charge; positivity

variable {G : Type} [Fintype G] [AddCommGroup G]

structure CommonHolds (t : CommonTargets) (τ : StdSimplex ℝ G → ℝ) (z : ℝ) : Prop where
  diagonal (P : StdSimplex ℝ G) :
    minimumCost τ ≤ 2*τ P + z*(t.diagonal.value * ruzsaDistance P P)
  general (P Q : StdSimplex ℝ G) :
    minimumCost τ ≤ τ P + τ Q + z*(t.general.value * ruzsaDistance P Q)
  cyclic (j : Fin t.points.size) (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G) :
    minimumCost τ ≤ 2*meanCost τ w F + z*(t.points[j].charge (cyclicX w F) (cyclicS w F))

theorem minimumCost_smul (τ : StdSimplex ℝ G → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    minimumCost (fun P => a * τ P) = a * minimumCost τ := by
  obtain ⟨V,hV⟩ := minimumCost_attained τ
  obtain ⟨W,hW⟩ := minimumCost_attained (fun P => a*τ P)
  apply le_antisymm
  · have H := minimumCost_le (fun P => a*τ P) V
    rw [← hV]
    linarith
  · rw [← hW]
    have H := mul_le_mul_of_nonneg_left (minimumCost_le τ W) ha
    linarith

omit [Fintype G] [AddCommGroup G] in
theorem meanCost_smul {ι : Type} [Fintype ι] (τ : StdSimplex ℝ G → ℝ) (a : ℝ)
    (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) :
    meanCost (fun P => a*τ P) w F = a*meanCost τ w F := by
  simp only [meanCost,Finset.mul_sum,mul_left_comm]

theorem CommonHolds.scale_iff (t : CommonTargets) (τ : StdSimplex ℝ G → ℝ) (z : ℝ) {a : ℝ}
    (ha : 0 < a) : CommonHolds t (fun P => a*τ P) (a*z) ↔ CommonHolds t τ z := by
  have cmp (fee baseline charge : ℝ) : a*fee ≤ a*baseline+(a*z)*charge ↔ fee ≤ baseline+z*charge := by
    rw [mul_assoc, ← mul_add, mul_le_mul_iff_right₀ ha]
  constructor <;> intro H <;> constructor
  · intro P
    apply (cmp _ (2*τ P) _).1
    have B := H.diagonal P
    rw [minimumCost_smul τ ha.le] at B
    linarith only [B]
  · intro P Q
    apply (cmp _ (τ P+τ Q) _).1
    have B := H.general P Q
    rw [minimumCost_smul τ ha.le] at B
    linarith only [B]
  · intro j w F
    apply (cmp _ (2*meanCost τ w F) _).1
    have B := H.cyclic j w F
    rw [minimumCost_smul τ ha.le,meanCost_smul] at B
    linarith only [B]
  · intro P
    have B := (cmp _ _ _).2 (H.diagonal P)
    rw [minimumCost_smul τ ha.le]
    linarith only [B]
  · intro P Q
    have B := (cmp _ _ _).2 (H.general P Q)
    rw [minimumCost_smul τ ha.le]
    linarith only [B]
  · intro j w F
    have B := (cmp _ _ _).2 (H.cyclic j w F)
    rw [minimumCost_smul τ ha.le,meanCost_smul]
    linarith only [B]

theorem CommonHolds.mono {t : CommonTargets} {τ : StdSimplex ℝ G → ℝ} {a b : ℝ}
    (H : CommonHolds t τ a) (hab : a ≤ b) : CommonHolds t τ b := by
  have nonneg (c : KLCap) : 0 ≤ c.value := by unfold KLCap.value; positivity
  constructor
  · intro P
    exact (H.diagonal P).trans (by gcongr; exact mul_nonneg (nonneg _) (ruzsaDistance_nonneg _ _))
  · intro P Q
    exact (H.general P Q).trans (by gcongr; exact mul_nonneg (nonneg _) (ruzsaDistance_nonneg _ _))
  · intro j w F
    exact (H.cyclic j w F).trans (by gcongr; exact (t.points[j]).charge_nonneg (cyclicX_nonneg _ _) (cyclicS_nonneg _ _))

def CommonFamily (t : CommonTargets) (s z : ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] [AddCommGroup T] [Module (ZMod 2) T] (τ : StdSimplex ℝ T → ℝ),
    Admissible (fun P => s*τ P) → CommonHolds t τ z

theorem commonFamily_scale (t : CommonTargets) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    CommonFamily t s z ↔ CommonFamily t 1 (s*z) := by
  constructor
  · intro H T _ _ _ τ h
    let σ := fun P => s⁻¹*τ P
    have E : (fun P => s*σ P) = τ := by funext P; simp [σ,hs.ne']
    have A : Admissible (fun P => s*σ P) := E ▸ (by simpa using h)
    have H' := (CommonHolds.scale_iff t σ z hs).2 (H T σ A)
    rw [E] at H'
    exact H'
  · intro H T _ _ _ τ h
    exact (CommonHolds.scale_iff t τ z hs).1 (H T _ (by simpa using h))

theorem CommonTargets.initial (t : CommonTargets) (hd : 1 ≤ t.diagonal.value)
    (hg : 1 ≤ t.general.value) (hx : ∀ j : Fin t.points.size, (1:ℝ) ≤ t.points[j].a/(t.points[j].den:ℝ))
    (hs : ∀ j : Fin t.points.size, (1:ℝ) ≤ t.points[j].b/(t.points[j].den:ℝ)) :
    CommonFamily t 1 16 := by
  intro T _ _ _ τ ht
  have h : Admissible τ := by simpa using ht
  constructor
  · intro P
    have B := h.initial_diagonal P
    have M := mul_le_mul_of_nonneg_right hd (ruzsaDistance_nonneg P P)
    linarith
  · intro P Q
    obtain ⟨V,hV⟩ := h.initial_pair P Q
    have M := mul_le_mul_of_nonneg_right hg (ruzsaDistance_nonneg P Q)
    linarith [minimumCost_le τ V]
  · intro j w F
    have M := mul_le_mul_of_nonneg_right (hx j) (cyclicX_nonneg w F)
    have N := mul_le_mul_of_nonneg_right (hs j) (cyclicS_nonneg w F)
    unfold KLCurvePoint.charge
    linarith [h.initial_cyclic w F]

/-- Every diagonal, general and cyclic comparison is tightened at the same scale. -/
theorem common_simultaneous_bootstrap (t : CommonTargets) {ρ : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < 1)
    (initial : CommonFamily t 1 16)
    (tighten : ∀ s, 1 ≤ s → CommonFamily t s 1 → CommonFamily t s ρ) :
    CommonFamily t 1 1 := by
  apply bootstrap_scale (licensed := fun z => CommonFamily t 1 z) (s := 16) (by norm_num) hρ hlt initial
  intro s hs H
  have pos : 0 < s := by linarith
  have H' : CommonFamily t s 1 := (commonFamily_scale t pos 1).2 (by simpa using H)
  have reduced := (commonFamily_scale t pos ρ).1 (tighten s hs H')
  intro T _ _ _ τ h
  exact (reduced T τ h).mono (le_max_right _ _)

end
end MartonPFR

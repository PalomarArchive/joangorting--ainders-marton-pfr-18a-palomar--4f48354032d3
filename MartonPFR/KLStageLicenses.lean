module

public import MartonPFR.KLStage
public import MartonPFR.CommonBootstrap


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section
open Certificate

theorem UniversalKL.mono {a b : ℝ} (h : UniversalKL a) (hle : a ≤ b) : UniversalKL b := by
  intro T _ _ _
  apply (klBound_iff_optimum _).2
  intro P
  exact ((klBound_iff_optimum _).1 (h T) P).trans (mul_le_mul_of_nonneg_right hle (ruzsaDistance_nonneg _ _))

namespace Certificate

def KLCap.rat (c : KLCap) : ℚ := c.num/(c.den:ℚ)

theorem KLCap.mono {a b : KLCap} (h : a.rat ≤ b.rat) : a.value ≤ b.value := by
  change (a.num:ℝ) / a.den ≤ b.num / b.den
  have H : (a.rat:ℝ) ≤ (b.rat:ℝ) := by exact_mod_cast h
  simpa [rat] using H

structure Curves where
  common : Array KLCurvePoint
  special : Array KLCurvePoint
  base : KLCap

structure Curves.Licensed (v : Curves) : Prop where
  common {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) : CurveLicensed P v.common
  special (b : ℝ) (hb : UniversalKL b) {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) (j : Fin v.special.size) :
    KLCyclicLicense P (max 1 (b/v.base.value) * (v.special[j].a/(v.special[j].den:ℝ)))
      (max 1 (b/v.base.value) * (v.special[j].b/(v.special[j].den:ℝ)))

inductive CurveOrigin where
  | common (j : Nat)
  | special (j : Nat)
  deriving Inhabited

def KLCurvePoint.matches (p q : KLCurvePoint) (scale : ℚ) : Prop :=
  p.a/(p.den:ℚ) = scale*(q.a/(q.den:ℚ)) ∧ p.b/(p.den:ℚ) = scale*(q.b/(q.den:ℚ))

instance KLCurvePoint.decMatches (p q : KLCurvePoint) (s : ℚ) : Decidable (p.matches q s) := by
  unfold KLCurvePoint.matches
  infer_instance

def CurveOrigin.check (curves : Curves) (cap : KLCap) (target : KLCurvePoint) : CurveOrigin → Bool
  | .common j => (curves.common[j]?).any (fun q => decide (target.matches q 1))
  | .special j => (curves.special[j]?).any (fun q => decide (target.matches q (max 1 (cap.rat/curves.base.rat))))

theorem CurveOrigin.sound (v : Curves) (licensed : v.Licensed) (cap : KLCap)
    (bound : UniversalKL cap.value) (p : KLCurvePoint) (s : CurveOrigin) (hs : s.check v cap p = true)
    {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] (P : StdSimplex ℝ G) :
    KLCyclicLicense P (p.a/(p.den:ℝ)) (p.b/(p.den:ℝ)) := by
  cases s with
  | common j =>
    cases he : v.common[j]? with
    | none => simp [check,he] at hs
    | some q =>
      obtain ⟨hj,eqn⟩ := Array.getElem?_eq_some_iff.mp he
      subst q
      simp only [check,he,Option.any_some,decide_eq_true_eq,KLCurvePoint.matches,one_mul] at hs
      have ha : (p.a:ℝ)/p.den = v.common[j].a/v.common[j].den := by simpa using congrArg (fun z : ℚ => (z:ℝ)) hs.1
      have hb : (p.b:ℝ)/p.den = v.common[j].b/v.common[j].den := by simpa using congrArg (fun z : ℚ => (z:ℝ)) hs.2
      rw [ha,hb]
      exact licensed.common P ⟨j,hj⟩
  | special j =>
    cases he : v.special[j]? with
    | none => simp [check,he] at hs
    | some q =>
      obtain ⟨hj,eqn⟩ := Array.getElem?_eq_some_iff.mp he
      subst q
      simp only [check,he,Option.any_some] at hs
      have hn := of_decide_eq_true hs
      unfold KLCurvePoint.matches KLCap.rat at hn
      have ha : (p.a:ℝ)/p.den = max 1 (cap.value/v.base.value)*(v.special[j].a/(v.special[j].den:ℝ)) := by
        unfold KLCap.value
        simpa using congrArg (fun z : ℚ => (z:ℝ)) hn.1
      have hb : (p.b:ℝ)/p.den = max 1 (cap.value/v.base.value)*(v.special[j].b/(v.special[j].den:ℝ)) := by
        unfold KLCap.value
        simpa using congrArg (fun z : ℚ => (z:ℝ)) hn.2
      rw [ha,hb]
      exact licensed.special _ bound P ⟨j,hj⟩

theorem KLStage.curvesLicensed (s : KLStage) (v : Curves) (origins : Array CurveOrigin)
    (h : ∀ j : Fin s.points.size, (origins[j.val]?.getD default).check v s.cap s.points[j] = true)
    (licensed : v.Licensed) (bound : UniversalKL s.cap.value)
    {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] (P : StdSimplex ℝ G) : CurveLicensed P s.points :=
  fun j => (origins[j.val]?.getD default).sound v licensed s.cap bound s.points[j] (h j) P

end Certificate
end
end MartonPFR

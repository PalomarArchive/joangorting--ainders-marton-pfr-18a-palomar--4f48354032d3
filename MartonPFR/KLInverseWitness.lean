module

public import MartonPFR.KLDistanceViews
public import MartonPFR.KLLabelTransfer


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

structure KLFeeView where
  entropyView : FlagEntropyView
  projection : ProjectionView

def KLFeeView.key (f : KLFeeView) : FlagKey :=
  ⟨f.entropyView.base.width,f.entropyView.base.raw,f.entropyView.output⟩

def KLFeeView.check (f : KLFeeView) (t : Array KLCoordinate) : Bool :=
  f.entropyView.check t && f.projection.check t && decide
    (f.projection.width = f.key.width ∧ f.projection.base = f.key.rows ∧ f.projection.output = f.key.output)

def KLFeeView.terms (f : KLFeeView) : SparseRow := scaledRow 2 f.projection.terms ++ f.entropyView.terms

noncomputable def KLFeeView.cost {G : Type} [Fintype G] [AddCommGroup G]
    (k : FlagKey) (P : StdSimplex ℝ G) : ℝ :=
  2*posteriorCost (klProjection P) (k.law P) + posteriorCost entropy (k.law P) - entropy P

variable {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem KLFeeView.sound (f : KLFeeView) (t : Array KLCoordinate) (h : f.check t = true)
    (P : StdSimplex ℝ G) : sparseValue f.terms (EntropyView.meaning t P) = cost f.key P := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hj⟩,hw,hb,ho⟩ := h
  rw [terms,sparseValue_append,sparseValue_scale,f.projection.sound t hj,f.entropyView.sound t he,
    hw,hb,ho]
  unfold cost FlagKey.law key flagCost
  push_cast
  ring

structure KLInverseWitness where
  numerator : Nat
  denominator : Nat
  p : Nat
  q : Nat
  first : KLFeeView
  second : KLFeeView
  ff : DistanceView
  fg : DistanceView
  gg : DistanceView

namespace KLInverseWitness

def check (w : KLInverseWitness) (t : Array KLCoordinate) : Bool :=
  w.first.check t && w.second.check t && w.ff.check t && w.fg.check t && w.gg.check t && decide
    (0 < w.denominator ∧ 0 < w.p+w.q ∧ t[0]? = some .objective ∧
     w.ff.left = w.first.key ∧ w.ff.right = w.first.key ∧
     w.fg.left = w.first.key ∧ w.fg.right = w.second.key ∧
     w.gg.left = w.second.key ∧ w.gg.right = w.second.key)

def terms (w : KLInverseWitness) : SparseRow :=
  let n := w.p+w.q
  scaledRow w.numerator (scaledRow (w.p^2 : Nat) w.ff.terms ++
    scaledRow (2*w.p*w.q : Nat) w.fg.terms ++ scaledRow (w.q^2 : Nat) w.gg.terms) ++
  scaledRow (2*w.denominator*n : Nat) (scaledRow w.p w.first.terms ++ scaledRow w.q w.second.terms ++ [(0,-(n:Int))])

theorem clear_weights {a d p q x f g ff fg gg : ℝ} (hd : 0 < d) (hs : 0 < p+q)
    (h : x ≤ a/d * ((p/(p+q))^2*ff + 2*(p/(p+q))*(q/(p+q))*fg + (q/(p+q))^2*gg) +
      (p/(p+q))*f + (q/(p+q))*g) :
    0 ≤ a * (p^2*(2*ff) + 2*p*q*(2*fg) + q^2*(2*gg)) + 2*d*(p+q)*(p*f+q*g+(-(p+q))*x) := by
  have K := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*d*(p+q)^2 by positivity)
  have E : 2*d*(p+q)^2*(a/d * ((p/(p+q))^2*ff + 2*(p/(p+q))*(q/(p+q))*fg + (q/(p+q))^2*gg) +
      (p/(p+q))*f + (q/(p+q))*g) = a*(p^2*(2*ff)+2*p*q*(2*fg)+q^2*(2*gg))+2*d*(p+q)*(p*f+q*g) := by
    field_simp
    ring
  rw [E] at K
  linarith only [K]

theorem sound (w : KLInverseWitness) (table : Array KLCoordinate) (hw : w.check table = true)
    (P : StdSimplex ℝ G) (license : UniversalKL (w.numerator/(w.denominator : ℝ))) :
    0 ≤ sparseValue w.terms (EntropyView.meaning table P) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨hef,heg⟩,hff⟩,hfg⟩,hgg⟩,hd,hs,ho,ff₁,ff₂,fg₁,fg₂,gg₁,gg₂⟩ := hw
  have hD : 0 < (w.denominator:ℝ) := by exact_mod_cast hd
  have hS : 0 < (w.p:ℝ)+w.q := by exact_mod_cast hs
  have sumOne : w.p / ((w.p:ℝ)+w.q) + w.q / ((w.p:ℝ)+w.q) = 1 := by rw [← add_div,div_self hS.ne']
  have H := license.twoLabels (by positivity) P (w.first.key.law P) (w.second.key.law P)
    (p := w.p/((w.p:ℝ)+w.q)) (q := w.q/((w.p:ℝ)+w.q)) (by positivity) (by positivity) sumOne
  have K := clear_weights hD hS H
  have one : sparseValue [(0,-((w.p+w.q:Nat):Int))] (EntropyView.meaning table P) =
      -((w.p:ℝ)+w.q)*optimum P := by simp [sparseValue,EntropyView.meaning,ho,KLCoordinate.value]
  simp only [terms,sparseValue_append,sparseValue_scale,w.first.sound table hef,w.second.sound table heg,
    w.ff.sound table hff,w.fg.sound table hfg,w.gg.sound table hgg,KLFeeView.cost]
  rw [one,ff₁,ff₂,fg₁,fg₂,gg₁,gg₂]
  push_cast
  exact K

end KLInverseWitness
end MartonPFR.Certificate

module

public import MartonPFR.OrdinaryDistances


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section
open Certificate

variable {α β G : Type} [Fintype α] [Fintype β] [Fintype G] [AddCommGroup G]

theorem DiagramLicenses.labelPair {τ : StdSimplex ℝ G → ℝ} {a b : ℝ} {c : Array KLCurvePoint}
    (h : DiagramLicenses τ a b c) (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G)) :
    minimumCost τ ≤ posteriorCost τ L + posteriorCost τ R + b*crossDistance L R := by
  let w := independent (firstMarginal L) (firstMarginal R)
  have H := average_mono w (fun z : α × β => h.pair (conditioned L z.1) (conditioned R z.2))
  rw [average_const,average_add,average_mul] at H
  have K := independent_mean (firstMarginal L) (firstMarginal R)
    (fun i => τ (conditioned L i)) (fun j => τ (conditioned R j))
  rw [crossDistance_sum]
  change minimumCost τ ≤ _ + b * ∑ z : α × β, w.weights z * _ at H
  unfold average at H
  rw [K] at H
  exact H

theorem DiagramLicenses.labelMix {τ : StdSimplex ℝ G → ℝ} {a b : ℝ} {c : Array KLCurvePoint}
    (h : DiagramLicenses τ a b c) (L : StdSimplex ℝ (α × G)) (R : StdSimplex ℝ (β × G))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) :
    minimumCost τ ≤ a*(p^2*crossDistance L L+2*p*q*crossDistance L R+q^2*crossDistance R R) +
      p*(2*posteriorCost τ L)+q*(2*posteriorCost τ R) := by
  let J := mixedLabels L R hp hq hs
  have H := h.ensemble (firstMarginal J) (conditioned J)
  have D : crossDistance J J = p^2*crossDistance L L+2*p*q*crossDistance L R+q^2*crossDistance R R := by
    rw [crossDistance_mixed L R J hp hq hs,crossDistance_comm L J,crossDistance_comm R J,
      crossDistance_mixed L R L hp hq hs,crossDistance_mixed L R R hp hq hs,crossDistance_comm R L]
    ring
  have E : ensembleDistance (firstMarginal J) (conditioned J) = crossDistance J J := (crossDistance_sum J J).symm
  change minimumCost τ ≤ 2*posteriorCost τ J + a*_ at H
  rw [E,D,mixedLabels_cost] at H
  linarith

namespace Certificate

def ColoredFlag.eqFast (a b : ColoredFlag) : Bool :=
  a.width == b.width && a.colors == b.colors && BinaryRows.arrEq a.rows b.rows && a.output == b.output

theorem ColoredFlag.eqFast_sound {a b : ColoredFlag} (h : a.eqFast b = true) : a = b := by
  cases a; cases b
  simp only [eqFast, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hw, hc⟩, hr⟩, ho⟩ := h
  rw [hw, hc, BinaryRows.arrEq_sound hr, ho]

inductive OrdinaryInverse where
  | general (first second : OrdinaryFee) (dist : OrdinaryDistance)
  | mix (p q : Nat) (first second : OrdinaryFee) (ff fg gg : OrdinaryDistance)

namespace OrdinaryInverse

def check (w : OrdinaryInverse) (t : Array OrdinaryColumn) : Bool :=
  match w with
  | .general l r d => l.check t && r.check t && d.check t && d.left.key.eqFast l.key && d.right.key.eqFast r.key
  | .mix p q l r ff fg gg => l.check t && r.check t && ff.check t && fg.check t && gg.check t &&
      decide (0 < p + q) && ff.left.key.eqFast l.key && ff.right.key.eqFast l.key &&
      fg.left.key.eqFast l.key && fg.right.key.eqFast r.key && gg.left.key.eqFast r.key && gg.right.key.eqFast r.key

def terms (w : OrdinaryInverse) (diag gen : KLCap) : SparseRow :=
  match w with
  | .general l r d => scaledRow gen.num d.terms ++ scaledRow gen.den (l.terms ++ r.terms ++ [(0,-2)])
  | .mix p q l r ff fg gg =>
    let n := p+q
    scaledRow diag.num (scaledRow (p^2 : Nat) ff.terms ++
      scaledRow (2*p*q : Nat) fg.terms ++ scaledRow (q^2 : Nat) gg.terms) ++
    scaledRow (2*diag.den*n : Nat) (scaledRow p l.terms ++ scaledRow q r.terms ++ [(0,-(n:Int))])

theorem sound {I : Type} [Fintype I] [Module (ZMod 2) G]
    (w : OrdinaryInverse) {table : Array OrdinaryColumn} {x : Nat → ℝ} (hw : w.check table = true)
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ) (val : OrdinaryValues s τ table x)
    (obj : x 0 = minimumCost τ - 2*s.baseline τ) (diag gen : KLCap) (hd : 0 < diag.den) (hg : 0 < gen.den)
    {points : Array KLCurvePoint} (lic : DiagramLicenses τ diag.value gen.value points) :
    0 ≤ sparseValue (w.terms diag gen) x := by
  cases w with
  | general f g d =>
    simp only [check,Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨hf,hg'⟩,hd'⟩,lf⟩,rf⟩ := hw
    have l := ColoredFlag.eqFast_sound lf; have r := ColoredFlag.eqFast_sound rf
    have H := average_mono s.worlds (fun i => lic.labelPair (f.key.law s i) (g.key.law s i))
    simp only [average_const,average_add,average_mul] at H
    have pos : 0 < (gen.den:ℝ) := by exact_mod_cast hg
    have K := mul_le_mul_of_nonneg_left H pos.le
    have clear (v : ℝ) : (gen.den:ℝ)*(gen.value*v) = gen.num*v := by unfold KLCap.value; field_simp
    simp only [mul_add,clear] at K
    have O : sparseValue [(0,-2)] x = -2*(minimumCost τ - 2*s.baseline τ) := by simp [sparseValue,obj]
    simp only [terms,sparseValue_append,sparseValue_scale,f.sound hf s τ ha val,g.sound hg' s τ ha val,
      d.sound hd' s τ val,Int.cast_natCast,O]
    rw [l,r]
    linarith only [K]
  | mix p q f g ff fg gg =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf,hg'⟩,hff⟩,hfg⟩,hgg⟩,hs⟩,ff1f⟩,ff2f⟩,fg1f⟩,fg2f⟩,gg1f⟩,gg2f⟩ := hw
    have ff₁ := ColoredFlag.eqFast_sound ff1f; have ff₂ := ColoredFlag.eqFast_sound ff2f
    have fg₁ := ColoredFlag.eqFast_sound fg1f; have fg₂ := ColoredFlag.eqFast_sound fg2f
    have gg₁ := ColoredFlag.eqFast_sound gg1f; have gg₂ := ColoredFlag.eqFast_sound gg2f
    have hD : 0 < (diag.den:ℝ) := by exact_mod_cast hd
    have hS : 0 < (p:ℝ)+q := by exact_mod_cast hs
    have sumOne : p/((p:ℝ)+q) + q/((p:ℝ)+q) = 1 := by rw [← add_div,div_self hS.ne']
    have H := average_mono s.worlds (fun i => lic.labelMix (f.key.law s i) (g.key.law s i)
      (p := p/((p:ℝ)+q)) (q := q/((p:ℝ)+q)) (by positivity) (by positivity) sumOne)
    simp only [average_const,average_add,average_mul] at H
    have pos : 0 ≤ 2*(diag.den:ℝ)*((p:ℝ)+q)^2 := by positivity
    have M := mul_le_mul_of_nonneg_left H pos
    have clear (ff fg gg f g : ℝ) :
        2*(diag.den:ℝ)*((p:ℝ)+q)^2*(diag.value*((p/((p:ℝ)+q))^2*ff+2*(p/((p:ℝ)+q))*(q/((p:ℝ)+q))*fg+(q/((p:ℝ)+q))^2*gg) +
          (p/((p:ℝ)+q))*(2*f)+(q/((p:ℝ)+q))*(2*g)) =
        diag.num*(p^2*(2*ff)+2*p*q*(2*fg)+q^2*(2*gg)) + 2*diag.den*((p:ℝ)+q)*(p*(2*f)+q*(2*g)) := by
      unfold KLCap.value
      field_simp
      ring
    rw [clear] at M
    have O : sparseValue [(0,-((p+q:Nat):Int))] x = -((p:ℝ)+q)*(minimumCost τ-2*s.baseline τ) := by
      simp [sparseValue,obj]
    simp only [terms,sparseValue_append,sparseValue_scale,f.sound hf s τ ha val,g.sound hg' s τ ha val,
      ff.sound hff s τ val,fg.sound hfg s τ val,gg.sound hgg s τ val]
    rw [O,ff₁,ff₂,fg₁,fg₂,gg₁,gg₂]
    push_cast
    linarith only [M]

end OrdinaryInverse
end Certificate
end
end MartonPFR

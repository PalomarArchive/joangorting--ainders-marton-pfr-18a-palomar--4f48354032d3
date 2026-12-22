module

public import MartonPFR.OrdinaryCoordinates


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

structure ObservationSyntax (E F V : Type) where
  basis : E → Array Nat
  eTerms : E → SparseRow
  eCheck : E → Bool
  fBase : F → Array Nat
  fOut : F → Nat
  fTerms : F → SparseRow
  fCheck : F → Bool
  vBase : V → Array Nat
  vOut : V → Nat
  vTerms : V → SparseRow
  vCheck : V → Bool

structure ObservationSyntax.Models {E F V I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]
    (o : ObservationSyntax E F V) {n : Nat} (e : DiagramSample I G n) (τ : StdSimplex ℝ G → ℝ)
    (x : Nat → ℝ) : Prop where
  entropy (v : E) : o.eCheck v = true → sparseValue (o.eTerms v) x = e.center (o.basis v)
  conditional (v : F) : o.fCheck v = true → sparseValue (o.fTerms v) x = e.ent (o.fBase v) (o.fOut v)
  potential (v : V) : o.vCheck v = true → sparseValue (o.vTerms v) x = e.pot τ (o.vBase v) (o.vOut v)

def ordinarySyntax (t : Array OrdinaryColumn) (n c : Nat) :
    ObservationSyntax OrdinaryEntropy OrdinaryFlagEntropy OrdinaryPotential where
  basis := OrdinaryEntropy.raw
  eTerms := OrdinaryEntropy.terms
  eCheck := OrdinaryEntropy.check t n c
  fBase := fun f => f.base.raw
  fOut := OrdinaryFlagEntropy.output
  fTerms := OrdinaryFlagEntropy.terms
  fCheck := fun f => f.check t n c
  vBase := OrdinaryPotential.base
  vOut := OrdinaryPotential.output
  vTerms := OrdinaryPotential.terms
  vCheck := OrdinaryPotential.check t n c

theorem ordinaryModels {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    {t : Array OrdinaryColumn} {x : Nat → ℝ} (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ)
    (ha : Admissible τ) (val : OrdinaryValues s τ t x) (n c : Nat) :
    (ordinarySyntax t n c).Models (s.sample τ n c) τ x :=
  ⟨fun v h => v.sound h s τ val,fun v h => v.sound h s τ val,fun v h => v.sound h s τ ha val⟩

inductive AdmissibleRowWitness (E F V : Type) where
  | sub (b : BinaryRows.RowWitness) (l r i u : E)
  | cond (w : ConditioningWitness) (f c : V)
  | revcond (w : ConditioningWitness) (f c : V) (hf hc : F)
  | bridge (b : BridgeWitness) (l r : V) (left common : F)
  | cyclic (first second axis fine : F) (fee : V) (forward backward : Array (List Nat))
  | add (l r : AdmissibleRowWitness E F V)

namespace AdmissibleRowWitness
variable {E F V : Type}

def terms (o : ObservationSyntax E F V) (p : KLCurvePoint) : AdmissibleRowWitness E F V → SparseRow
  | .sub _ l r i u => o.eTerms l ++ o.eTerms r ++ scaledRow (-1) (o.eTerms i) ++ scaledRow (-1) (o.eTerms u)
  | .cond _ f c => o.vTerms c ++ scaledRow (-1) (o.vTerms f)
  | .revcond _ f c hf hc => scaledRow 2 (o.fTerms hc ++ scaledRow (-1) (o.fTerms hf)) ++
      o.vTerms f ++ scaledRow (-1) (o.vTerms c)
  | .bridge _ l r h u => o.vTerms r ++ scaledRow (-1) (o.vTerms l) ++
      scaledRow 2 (o.fTerms h ++ scaledRow (-1) (o.fTerms u))
  | .cyclic a b c u fee .. =>
      let sides := o.fTerms a ++ o.fTerms b
      scaledRow p.a (sides ++ scaledRow (-1) (o.fTerms c) ++ scaledRow (-1) (o.fTerms u)) ++
      scaledRow p.b (sides ++ scaledRow (-2) (o.fTerms u)) ++
      scaledRow p.den (o.vTerms fee ++ scaledRow (-1) (o.fTerms u) ++ [(0,-1)])
  | .add l r => l.terms o p ++ r.terms o p

def check (o : ObservationSyntax E F V) : AdmissibleRowWitness E F V → Bool
  | .sub b l r i u => o.eCheck l && o.eCheck r && o.eCheck i && o.eCheck u && b.checkFast &&
      arrEq b.w (o.basis l) && arrEq b.z (o.basis r) && arrEq b.i (o.basis i) && arrEq b.u (o.basis u)
  | .cond w f c => o.vCheck f && o.vCheck c && w.checkFast &&
      arrEq w.w (o.vBase f) && arrEq w.z (o.vBase c) && (w.v == o.vOut f) && ((w.v ^^^ w.shift) == o.vOut c)
  | .revcond w f c h k => o.vCheck f && o.vCheck c && o.fCheck h && o.fCheck k && w.checkFast &&
      arrEq w.w (o.vBase f) && arrEq w.z (o.vBase c) && (w.v == o.vOut f) && ((w.v ^^^ w.shift) == o.vOut c) &&
      arrEq (o.fBase h) (o.vBase f) && (o.fOut h == o.vOut f) && arrEq (o.fBase k) (o.vBase c) && (o.fOut k == o.vOut c)
  | .bridge w l r h u => o.vCheck l && o.vCheck r && o.fCheck h && o.fCheck u && w.checkFast &&
      arrEq w.left (o.vBase l) && arrEq w.right (o.vBase r) && (w.v == o.vOut l) && (w.u == o.vOut r) &&
      arrEq (o.fBase h) (o.vBase l) && (o.fOut h == o.vOut l) && arrEq (o.fBase u) w.common && (o.fOut u == o.vOut r)
  | .cyclic a b c u fee fw bw => o.fCheck a && o.fCheck b && o.fCheck c && o.fCheck u && o.vCheck fee &&
      arrEq (o.fBase b) (o.fBase a) && arrEq (o.fBase c) (o.fBase a) && (o.fOut b == (o.fOut c ^^^ o.fOut a)) &&
      (o.fOut u == o.fOut a) && arrEq (o.vBase fee) (o.fBase u) && (o.vOut fee == o.fOut a) &&
      reconstructsFast ((o.fBase a).push (o.fOut c)) (o.fBase u) fw &&
      reconstructsFast (o.fBase u) ((o.fBase a).push (o.fOut c)) bw
  | .add l r => l.check o && r.check o

theorem sound {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    {n : Nat} (e : DiagramSample I G n) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    (o : ObservationSyntax E F V) (x : Nat → ℝ) (sem : o.Models e τ x)
    (p : KLCurvePoint) (hp : 0 < p.den) (obj : x 0 = minimumCost τ-e.penaltyBase)
    (lic : ∀ w F, minimumCost τ ≤ 2*meanCost τ w F + (p.a/(p.den:ℝ))*cyclicX w F +
      (p.b/(p.den:ℝ))*cyclicS w F)
    (w : AdmissibleRowWitness E F V) (hw : w.check o = true) : 0 ≤ sparseValue (w.terms o p) x := by
  induction w with
  | sub b l r i u =>
    simp only [check,Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hl,hr⟩,hi⟩,hu⟩,hbf⟩,wlf⟩,wrf⟩,wif⟩,wuf⟩ := hw
    have hb := b.checkFast_sound hbf
    have wl := arrEq_sound wlf; have wr := arrEq_sound wrf; have wi := arrEq_sound wif; have wu := arrEq_sound wuf
    have H := e.sub b hb
    rw [wl,wr,wi,wu] at H
    simp only [terms,sparseValue_append,sparseValue_scale,sem.entropy _ hl,sem.entropy _ hr,
      sem.entropy _ hi,sem.entropy _ hu,Int.cast_neg,Int.cast_one]
    linarith
  | cond w f c =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨hf,hc⟩,hvf⟩,eff⟩,ecf⟩,ev⟩,eo⟩ := hw
    have hv := w.checkFast_sound hvf
    have ef := arrEq_sound eff; have ec := arrEq_sound ecf
    have H := (e.coarsen τ ha w hv).1
    rw [ef,ec,eo,ev] at H
    simp only [terms,sparseValue_append,sparseValue_scale,sem.potential _ hf,sem.potential _ hc,Int.cast_neg,Int.cast_one]
    linarith
  | revcond w f c h k =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf,hc⟩,hh⟩,hk⟩,hvf⟩,eff⟩,ecf⟩,ev⟩,eo⟩,fhf⟩,oh⟩,fkf⟩,ok⟩ := hw
    have hv := w.checkFast_sound hvf
    have ef := arrEq_sound eff; have ec := arrEq_sound ecf; have fh := arrEq_sound fhf; have fk := arrEq_sound fkf
    have H := (e.coarsen τ ha w hv).2
    rw [ef,ec,eo,ev] at H
    simp only [terms,sparseValue_append,sparseValue_scale,sem.potential _ hf,sem.potential _ hc,
      sem.conditional _ hh,sem.conditional _ hk,Int.cast_neg,Int.cast_one,Int.cast_ofNat,fh,oh,fk,ok]
    linarith
  | bridge w l r h u =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hr⟩,hh⟩,hu⟩,hvf⟩,wlf⟩,wrf⟩,wv⟩,wo⟩,hl'f⟩,ho⟩,urf⟩,uo⟩ := hw
    have hv := w.checkFast_sound hvf
    have wl := arrEq_sound wlf; have wr := arrEq_sound wrf; have hl' := arrEq_sound hl'f; have ur := arrEq_sound urf
    have H := e.bridge τ ha w hv
    rw [wl,wr,wv,wo] at H
    simp only [terms,sparseValue_append,sparseValue_scale,sem.potential _ hl,sem.potential _ hr,
      sem.conditional _ hh,sem.conditional _ hu,Int.cast_neg,Int.cast_one,Int.cast_ofNat,hl',ho,ur,uo]
    linarith
  | cyclic a b c u fee fw bw =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA,hB⟩,hC⟩,hU⟩,hP⟩,bAf⟩,cAf⟩,oB⟩,oU⟩,bPf⟩,oP⟩,hff⟩,hbf⟩ := hw
    have bA := arrEq_sound bAf; have cA := arrEq_sound cAf; have bP := arrEq_sound bPf
    have hf := reconstructsFast_sound hff
    have hb := reconstructsFast_sound hbf
    let k := o.fBase a
    let s := o.fOut c
    let v := o.fOut a
    have entEq : e.ent (k.push s) v = e.ent (o.fBase u) v := by
      unfold DiagramSample.ent
      exact congrArg (fun z => average e.weight z-e.entropyBase) (funext fun i =>
        flag_entropy_same_base (e.law i) (k.push s) (o.fBase u) v hf hb)
    have potEq : e.pot τ (k.push s) v = e.pot τ (o.fBase u) v := by
      unfold DiagramSample.pot
      have H (i : I) := flagCost_basis (v := v) (u := v) (s := []) (t := []) hf hb
        (by simp [combine]) (by simp [combine]) (e.law i) ha
      exact congrArg (fun z => average e.weight z-(e.penaltyBase+e.entropyBase)) (funext H)
    have H := e.cyclic τ _ _ _ lic k s v
    dsimp only at H
    rw [entEq,potEq] at H
    have H' := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) p.den)
    have pos : 0 < (p.den:ℝ) := by exact_mod_cast hp
    have clear (q y : ℝ) : (p.den:ℝ)*(q/p.den*y)=q*y := by field_simp
    simp only [mul_add,clear] at H'
    have one : sparseValue [(0,-1)] x = -(minimumCost τ-e.penaltyBase) := by simp [sparseValue,obj]
    simp only [terms,sparseValue_append,sparseValue_scale,sem.potential _ hP,sem.conditional _ hA,
      sem.conditional _ hB,sem.conditional _ hC,sem.conditional _ hU,Int.cast_neg,Int.cast_one,
      Int.cast_ofNat,Int.cast_natCast,one,bA,cA,oB,oU,bP,oP]
    dsimp only [k,s,v] at H'
    linarith only [H']
  | add l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hw
    rw [terms,sparseValue_append]
    exact add_nonneg (il hl) (ir hr)

end AdmissibleRowWitness
end MartonPFR.Certificate

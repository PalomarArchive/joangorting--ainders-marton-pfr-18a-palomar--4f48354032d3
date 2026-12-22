module

public import MartonPFR.AdmissibleExperiments


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR
noncomputable section
open BinaryRows

structure SourceFamily (I G : Type) [Fintype I] [Fintype G] where
  weights : StdSimplex ℝ I
  first : I → StdSimplex ℝ G
  second : I → StdSimplex ℝ G

namespace SourceFamily

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def worlds (s : SourceFamily I G) := independent s.weights fairBit

def input (s : SourceFamily I G) (c : Nat) (i : I × Bool) (k : Nat) : StdSimplex ℝ G :=
  if c.testBit k ^^ i.2 then s.second i.1 else s.first i.1

def baseline (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) :=
  average s.worlds (fun i => τ (s.input 0 i 0))

def sample (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (n c : Nat) : DiagramSample (I × Bool) G n where
  weight := s.worlds
  law i := independentInputs (fun k => s.input c i k)
  entropyBase := s.baseline entropy
  penaltyBase := 2*s.baseline τ

omit [AddCommGroup G] in
theorem average_flip (s : SourceFamily I G) (f : I × Bool → ℝ) (flip : Bool) :
    average s.worlds (fun p => f (p.1,flip ^^ p.2)) = average s.worlds f := by
  cases flip
  · simp
  · simp only [average,worlds,independent,lawOfWeights_apply,Fintype.sum_prod_type,
      Fintype.sum_bool,fairBit,Bool.true_xor,Bool.not_true,Bool.not_false]
    apply Finset.sum_congr rfl
    intro i _
    ring

omit [AddCommGroup G] in
theorem input_average (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (c k : Nat) :
    average s.worlds (fun i => τ (s.input c i k)) = s.baseline τ := by
  have H := s.average_flip (fun i => τ (s.input 0 i 0)) (c.testBit k)
  simpa only [input,Nat.zero_testBit,Bool.false_xor,baseline] using H

def preservesTypes (src dst : Nat) (flip : Bool) (positions : Array Nat) : Prop :=
  ∀ i : Fin positions.size, src.testBit positions[i] = (dst.testBit i ^^ flip)

instance (src dst : Nat) (flip : Bool) (ps : Array Nat) : Decidable (preservesTypes src dst flip ps) := by
  unfold preservesTypes
  infer_instance

def preservesTypesAux (src dst : Nat) (flip : Bool) : List Nat → Nat → Bool
  | [], _ => true
  | p :: ps, idx => (src.testBit p == (dst.testBit idx ^^ flip)) && preservesTypesAux src dst flip ps (idx + 1)

def preservesTypesFast (src dst : Nat) (flip : Bool) (positions : Array Nat) : Bool :=
  if src == 0 && dst == 0 && !flip then true
  else preservesTypesAux src dst flip positions.toList 0

theorem preservesTypesAux_sound (src dst : Nat) (flip : Bool) :
    ∀ (ps : List Nat) (k : Nat), preservesTypesAux src dst flip ps k = true →
      ∀ (j : Nat) (hj : j < ps.length), src.testBit ps[j] = (dst.testBit (k + j) ^^ flip) := by
  intro ps
  induction ps with
  | nil => intro k _ j hj; simp at hj
  | cons p ps ih =>
    intro k h j hj
    simp only [preservesTypesAux, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have hj' : j' < ps.length := by simp at hj; exact hj
      have hr := ih (k + 1) h.2 j' hj'
      have hadd : k + (j' + 1) = k + 1 + j' := by omega
      simpa [hadd] using hr

theorem preservesTypesFast_sound {src dst : Nat} {flip : Bool} {positions : Array Nat}
    (h : preservesTypesFast src dst flip positions = true) :
    preservesTypes src dst flip positions := by
  unfold preservesTypesFast at h
  by_cases hz : src == 0 && dst == 0 && !flip
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
    obtain ⟨⟨hs, hd⟩, hf⟩ := hz
    subst hs; subst hd; subst hf
    intro i
    simp
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    intro i
    have hr := preservesTypesAux_sound src dst flip positions.toList 0 h i.val (by simp)
    simpa using hr

omit [AddCommGroup G] in
theorem input_at (s : SourceFamily I G) (w : CodeWitness) (hv : w.valid) {src dst : Nat} {b : Bool}
    (h : preservesTypes src dst b w.positions) (i : I × Bool) (j : Fin w.positions.size) :
    s.input src i (w.embedding hv j) = s.input dst (i.1,b ^^ i.2) j := by
  change s.input src i w.positions[j] = _
  simp only [input,h j,Bool.xor_assoc]

variable [Module (ZMod 2) G]

theorem code_center (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (w : CodeWitness) (hw : w.valid)
    {src dst : Nat} {b : Bool} (h : preservesTypes src dst b w.positions) (sz : w.raw.size = w.canonical.size) :
    (s.sample τ w.width src).center w.raw = (s.sample τ w.positions.size dst).center w.canonical := by
  have HE (i : I × Bool) := w.sound hw (fun j => s.input src i j)
  simp_rw [s.input_at w hw h] at HE
  simp only [DiagramSample.center,sample,HE,sz]
  exact congrArg (fun z => z - (w.canonical.size:ℝ)*s.baseline entropy)
    (s.average_flip (fun i => entropyOf (independentInputs (fun j : Fin w.positions.size => s.input dst i j)) w.canonical) b)

theorem code_potential (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    (w : FlagWitness) (hw : w.valid) {src dst : Nat} {b : Bool}
    (h : preservesTypes src dst b w.positions) :
    (s.sample τ w.width src).pot τ w.raw w.sourceOutput =
      (s.sample τ w.positions.size dst).pot τ w.canonical w.output := by
  have codeOK := hw.1
  let f := w.toCodeWitness.embedding codeOK
  obtain ⟨hg,hy',hn',hs,ht⟩ := hw
  obtain ⟨_,_,sz,hy,hn,hf,hb⟩ := hg
  have E (i : I × Bool) :
      flagCost (potential τ) (independentInputs (fun j : Fin w.width => s.input src i j)) w.raw w.sourceOutput =
      flagCost (potential τ) (independentInputs (fun j : Fin w.positions.size => s.input dst (i.1,b ^^ i.2) j)) w.canonical w.output := by
    have B := flagCost_basis hf hb hs ht
      (independentInputs (fun j : Fin w.positions.size => s.input dst (i.1,b ^^ i.2) j)) ha
    refine Eq.trans ?_ B
    have C := @flagCost_selected G _ _ w.positions.size w.width f (fun j => s.input src i j) (potential τ)
      w.raw w.compact sz w.sourceOutput w.compactOutput
    have D := C (fun j k => by
        have hj : j.val < w.compact.size := sz ▸ j.isLt
        simpa [f,CodeWitness.embedding,hj] using hy j k)
      (fun j k hk => by obtain ⟨a,ha⟩ := hn j k hk; exact ⟨a,Fin.ext ha⟩) hy'
      (fun k hk => by obtain ⟨a,ha⟩ := hn' k hk; exact ⟨a,Fin.ext ha⟩)
    simpa only [f,s.input_at w.toCodeWitness codeOK h] using D
  simp only [DiagramSample.pot,sample,E]
  exact congrArg (fun z => z - (2*s.baseline τ+s.baseline entropy))
    (s.average_flip (fun i => flagCost (potential τ) (independentInputs
      (fun j : Fin w.positions.size => s.input dst i j)) w.canonical w.output) b)

end SourceFamily
end
end MartonPFR

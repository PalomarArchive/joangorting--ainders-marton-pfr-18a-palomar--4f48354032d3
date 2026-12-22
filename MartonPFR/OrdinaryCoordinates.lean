module

public import MartonPFR.ColoredSamples
public import MartonPFR.RowAlgebra
public import MartonPFR.FastCodeCheck


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate
open BinaryRows

inductive OrdinaryColumn where
  | entropy (width colors : Nat) (basis : Array Nat)
  | potential (width colors : Nat) (basis : Array Nat) (output : Nat)
  | other
  deriving DecidableEq, Inhabited

structure OrdinaryValues {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (table : Array OrdinaryColumn) (x : Nat → ℝ) : Prop where
  entropy {j n c w} : table[j]? = some (.entropy n c w) → x j = (s.sample τ n c).center w
  potential {j n c w v} : table[j]? = some (.potential n c w v) → x j = (s.sample τ n c).pot τ w v

def strictDecBound (bound : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => decide (k < bound) && strictDecBound k ks

theorem strictDecBound_lt : ∀ (bound : Nat) (ks : List Nat),
    strictDecBound bound ks = true → ∀ x ∈ ks, x < bound := by
  intro bound ks
  induction ks generalizing bound with
  | nil => intro _ x hx; simp at hx
  | cons k ks ih =>
    intro h x hx
    simp only [strictDecBound, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans (ih k h.2 x hmem) h.1

theorem pow2_and_pow2_eq_zero {j k : Nat} (hne : j ≠ k) : (2 ^ j) &&& (2 ^ k) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro m
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases h1 : j = m
  · subst h1
    have h2 : ¬ (k = j) := fun h => hne h.symm
    simp [h2]
  · simp [h1]

theorem center_singletons {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (n c : Nat) :
    ∀ (bound : Nat) (ks : List Nat), bound ≤ n → strictDecBound bound ks = true →
      (s.sample τ n c).center (ks.map (2 ^ ·)).toArray = 0 := by
  intro bound ks
  induction ks generalizing bound with
  | nil =>
    intro _ _
    simp [DiagramSample.center, empty_observation, average_const]
  | cons k ks ih =>
    intro hbn hdec
    simp only [strictDecBound, Bool.and_eq_true, decide_eq_true_eq] at hdec
    have hkn : k < n := Nat.lt_of_lt_of_le hdec.1 hbn
    have ih0 := ih k (Nat.le_of_lt hkn) hdec.2
    let left : Array Nat := #[2 ^ k]
    let right : Array Nat := (ks.map (2 ^ ·)).toArray
    let top : Array Nat := ((k :: ks).map (2 ^ ·)).toArray
    have hls : left.size = 1 := rfl
    have hrs : right.size = ks.length := by simp [right]
    have hts : top.size = ks.length + 1 := by simp [top]
    have hl : insideMask (2 ^ k) left = true := by
      simp [insideMask, left]
    have hr : outsideMask (2 ^ k) right = true := by
      simp only [outsideMask, right, List.all_eq_true, List.mem_map, beq_iff_eq]
      rintro _ ⟨j, hj, rfl⟩
      have hjk : j < k := strictDecBound_lt k ks hdec.2 j hj
      exact pow2_and_pow2_eq_zero (Nat.ne_of_lt hjk)
    have hsplit (i : I × Bool) :
        entropyOf ((s.sample τ n c).law i) top =
          entropyOf ((s.sample τ n c).law i) left + entropyOf ((s.sample τ n c).law i) right := by
      have hlaw : entropyOf ((s.sample τ n c).law i) top =
          entropy (((s.sample τ n c).law i).map (fun x => (observation left x, observation right x))) := by
        let f : ((Fin left.size → G) × (Fin right.size → G)) → (Fin top.size → G) :=
          fun y j => if hj : j.val = 0 then y.1 ⟨0, by omega⟩
            else y.2 ⟨j.val - 1, by have := j.isLt; omega⟩
        let g : (Fin top.size → G) → ((Fin left.size → G) × (Fin right.size → G)) :=
          fun y => (fun _ => y ⟨0, by omega⟩, fun j => y ⟨j.val + 1, by have := j.isLt; omega⟩)
        apply entropy_map_eq_of_factors ((s.sample τ n c).law i) (f := observation top) f g
        · funext x j
          rcases j with ⟨jv, hjv⟩
          cases jv with
          | zero => rfl
          | succ m => rfl
        · funext x
          apply Prod.ext
          · funext j
            rcases j with ⟨jv, hjv⟩
            have h0 : jv = 0 := by omega
            subst h0; rfl
          · funext j
            rfl
      rw [hlaw]
      change entropy ((independentInputs (fun j : Fin n => s.input c i j)).map
          (fun x => (observation left x, observation right x))) =
        entropyOf (independentInputs (fun j : Fin n => s.input c i j)) left +
        entropyOf (independentInputs (fun j : Fin n => s.input c i j)) right
      rw [independent_observation_blocks (2 ^ k) left right hl hr, entropy_independent]
      rfl
    have hsing (i : I × Bool) : entropyOf ((s.sample τ n c).law i) left = entropy (s.input c i k) := by
      rw [singleton_entropy]
      have E : (scalar (2 ^ k) : (Fin n → G) → G) = (fun x => x ⟨k, hkn⟩) := funext (scalar_unit ⟨k, hkn⟩)
      change entropy ((independentInputs _).map _) = _
      rw [E, input_coordinate]
    have hsz : (top.size : ℝ) = 1 + (right.size : ℝ) := by
      have : top.size = 1 + right.size := by omega
      exact_mod_cast this
    change (s.sample τ n c).center top = 0
    simp only [DiagramSample.center, hsplit, hsing, average_add, hsz] at ih0 ⊢
    have havg : average s.worlds (fun i => entropy (s.input c i k)) = s.baseline entropy :=
      s.input_average entropy c k
    change average s.worlds (fun i => entropy (s.input c i k)) +
        average s.worlds (fun i => entropyOf ((s.sample τ n c).law i) right) -
        (1 + (right.size : ℝ)) * s.baseline entropy = 0
    have ih' : average s.worlds (fun i => entropyOf ((s.sample τ n c).law i) right) -
        (right.size : ℝ) * s.baseline entropy = 0 := ih0
    rw [havg]
    linarith

def matchOrdEntropy (t : Array OrdinaryColumn) (j n c : Nat) (b : Array Nat) : Bool :=
  match t[j]? with
  | some (.entropy n' c' b') => n' == n && c' == c && arrEq b' b
  | _ => false

theorem matchOrdEntropy_sound {t : Array OrdinaryColumn} {j n c : Nat} {b : Array Nat}
    (h : matchOrdEntropy t j n c b = true) : t[j]? = some (.entropy n c b) := by
  unfold matchOrdEntropy at h
  cases hj : t[j]? with
  | none => simp [hj] at h
  | some col =>
    cases col with
    | entropy n' c' b' =>
      simp only [hj, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hn, hc⟩, hb⟩ := h
      rw [hn, hc, arrEq_sound hb]
    | potential _ _ _ _ => simp [hj] at h
    | other => simp [hj] at h

def matchOrdPotential (t : Array OrdinaryColumn) (j n c : Nat) (b : Array Nat) (v : Nat) : Bool :=
  match t[j]? with
  | some (.potential n' c' b' v') => n' == n && c' == c && arrEq b' b && v' == v
  | _ => false

theorem matchOrdPotential_sound {t : Array OrdinaryColumn} {j n c : Nat} {b : Array Nat} {v : Nat}
    (h : matchOrdPotential t j n c b v = true) : t[j]? = some (.potential n c b v) := by
  unfold matchOrdPotential at h
  cases hj : t[j]? with
  | none => simp [hj] at h
  | some col =>
    cases col with
    | entropy _ _ _ => simp [hj] at h
    | potential n' c' b' v' =>
      simp only [hj, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hn, hc⟩, hb⟩, hv⟩ := h
      rw [hn, hc, arrEq_sound hb, hv]
    | other => simp [hj] at h

inductive OrdinaryEntropy where
  | empty
  | singleton (axis : Nat)
  | singletons (axes : Array Nat)
  | column (index colors : Nat) (flip : Bool) (code : CodeWitness)
  | split (basis : PairBasis) (mask : Nat) (left right : OrdinaryEntropy)

namespace OrdinaryEntropy

def raw : OrdinaryEntropy → Array Nat
  | .empty => #[]
  | .singleton i => #[2^i]
  | .singletons ks => Array.mk (ks.toList.map (2^·))
  | .column _ _ _ w => w.raw
  | .split b _ _ _ => b.top

def terms : OrdinaryEntropy → SparseRow
  | .empty | .singleton _ | .singletons _ => []
  | .column j .. => [(j,1)]
  | .split _ _ l r => l.terms ++ r.terms

def check (table : Array OrdinaryColumn) (n src : Nat) : OrdinaryEntropy → Bool
  | .empty => true
  | .singleton k => decide (k<n)
  | .singletons ks => strictDecBound n ks.toList
  | .column j c b w => w.checkFast && SourceFamily.preservesTypesFast src c b w.positions &&
      matchOrdEntropy table j w.positions.size c w.canonical &&
      (w.width == n) && (w.raw.size == w.canonical.size)
  | .split b m l r => l.check table n src && r.check table n src && insideMask m b.left && outsideMask m b.right && b.checkFast &&
      arrEq b.left l.raw && arrEq b.right r.raw && (b.top.size == b.left.size + b.right.size)

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem sound (v : OrdinaryEntropy) {table : Array OrdinaryColumn} {n c : Nat} (hv : v.check table n c = true)
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) {x : Nat → ℝ} (val : OrdinaryValues s τ table x) :
    sparseValue v.terms x = (s.sample τ n c).center v.raw := by
  induction v with
  | empty => simp [terms,sparseValue,raw,DiagramSample.center,empty_observation,average_const]
  | singleton k =>
    have hk : k < n := of_decide_eq_true hv
    have H (i : I × Bool) : entropyOf ((s.sample τ n c).law i) #[2^k] = entropy (s.input c i k) := by
      rw [singleton_entropy]
      have E : (scalar (2^k) : (Fin n → G) → G) = (fun x => x ⟨k,hk⟩) := funext (scalar_unit ⟨k,hk⟩)
      change entropy ((independentInputs _).map _) = _
      rw [E,input_coordinate]
    simp only [terms,sparseValue,List.map_nil,List.sum_nil,DiagramSample.center,raw,H]
    simp [SourceFamily.sample,s.input_average]
  | singletons ks =>
    simp only [terms, sparseValue, List.map_nil, List.sum_nil, raw]
    exact (center_singletons s τ n c n ks.toList (Nat.le_refl n) hv).symm
  | column j dst b w =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨hwf,htf⟩,hef⟩,wn⟩,sz⟩ := hv
    have hw := w.checkFast_sound hwf
    have ht := SourceFamily.preservesTypesFast_sound htf
    have he := matchOrdEntropy_sound hef
    subst n
    simpa [terms,sparseValue,raw,val.entropy he] using (s.code_center τ w hw ht sz).symm
  | split b mask l r il ir =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨hl,hr⟩,im⟩,om⟩,hbf⟩,wlf⟩,wrf⟩,sz⟩ := hv
    have hb := b.checkFast_sound hbf
    have wl := arrEq_sound wlf
    have wr := arrEq_sound wrf
    rw [terms,sparseValue_append,il hl,ir hr]
    change _ = (s.sample τ n c).center b.top
    have H (i : I × Bool) : entropyOf ((s.sample τ n c).law i) b.top =
        entropyOf ((s.sample τ n c).law i) b.left + entropyOf ((s.sample τ n c).law i) b.right :=
      b.disjointEntropy hb mask im om _
    simp only [DiagramSample.center,H,average_add,sz,Nat.cast_add,wl,wr]
    ring

end OrdinaryEntropy

structure OrdinaryFlagEntropy where
  base : OrdinaryEntropy
  top : OrdinaryEntropy
  output : Nat
  forward : Array (List Nat)
  backward : Array (List Nat)

def OrdinaryFlagEntropy.terms (w : OrdinaryFlagEntropy) := w.top.terms ++ scaledRow (-1) w.base.terms

def OrdinaryFlagEntropy.check (w : OrdinaryFlagEntropy) (t : Array OrdinaryColumn) (n c : Nat) : Bool :=
  w.base.check t n c && w.top.check t n c &&
  reconstructsFast (w.base.raw.push w.output) w.top.raw w.forward &&
  reconstructsFast w.top.raw (w.base.raw.push w.output) w.backward &&
  decide (w.top.raw.size = w.base.raw.size+1)

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]

theorem OrdinaryFlagEntropy.sound (w : OrdinaryFlagEntropy) {table : Array OrdinaryColumn} {n c : Nat}
    (hw : w.check table n c = true) (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ)
    {x : Nat → ℝ} (val : OrdinaryValues s τ table x) :
    sparseValue w.terms x = (s.sample τ n c).ent w.base.raw w.output := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hb,ht⟩,fwf⟩,bwf⟩,sz⟩ := hw
  have fw := reconstructsFast_sound fwf
  have bw := reconstructsFast_sound bwf
  rw [terms,sparseValue_append,sparseValue_scale,w.base.sound hb s τ val,w.top.sound ht s τ val,
    DiagramSample.flag_center _ fw bw sz]
  push_cast
  ring

inductive OrdinaryPotential where
  | singleton (axis : Nat)
  | column (index colors : Nat) (flip : Bool) (code : FlagWitness)
  | trim (whole kept : OrdinaryFlagEntropy) (geo : ConditioningWitness) (child : OrdinaryPotential)

namespace OrdinaryPotential

def base : OrdinaryPotential → Array Nat
  | .singleton _ => #[]
  | .column _ _ _ w => w.raw
  | .trim f .. => f.base.raw

def output : OrdinaryPotential → Nat
  | .singleton k => 2^k
  | .column _ _ _ w => w.sourceOutput
  | .trim f .. => f.output

def terms : OrdinaryPotential → SparseRow
  | .singleton _ => []
  | .column j .. => [(j,1)]
  | .trim _ _ _ child => child.terms

def check (table : Array OrdinaryColumn) (n src : Nat) : OrdinaryPotential → Bool
  | .singleton k => decide (k<n)
  | .column j c b w => w.checkFast && SourceFamily.preservesTypesFast src c b w.positions &&
      matchOrdPotential table j w.positions.size c w.canonical w.output && (w.width == n)
  | .trim whole kept w child => whole.check table n src && kept.check table n src && child.check table n src &&
      sameRow whole.terms kept.terms && w.checkFast &&
      arrEq w.w whole.base.raw && arrEq w.z kept.base.raw && arrEq child.base kept.base.raw &&
      (w.v == whole.output) && ((w.v ^^^ w.shift) == kept.output) && (child.output == kept.output)

theorem sound (v : OrdinaryPotential) {table : Array OrdinaryColumn} {n c : Nat} (hv : v.check table n c = true)
    (s : SourceFamily I G) (τ : StdSimplex ℝ G → ℝ) (ha : Admissible τ)
    {x : Nat → ℝ} (val : OrdinaryValues s τ table x) :
    sparseValue v.terms x = (s.sample τ n c).pot τ v.base v.output := by
  induction v with
  | singleton k =>
    have hk : k<n := of_decide_eq_true hv
    have H (i : I × Bool) : flagCost (potential τ) ((s.sample τ n c).law i) #[] (2^k) =
        potential τ (s.input c i k) :=
      flagCost_fresh_unit _ _ _ (⟨k,hk⟩ : Fin n) (by simp [outsideMask])
    simp only [terms,sparseValue,List.map_nil,List.sum_nil,DiagramSample.pot,base,output,H]
    simp only [SourceFamily.sample,potential,average_add,average_mul,s.input_average]
    ring
  | column j dst b w =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hv
    obtain ⟨⟨⟨hwf,htf⟩,hef⟩,wn⟩ := hv
    have hw := w.checkFast_sound hwf
    have ht := SourceFamily.preservesTypesFast_sound htf
    have he := matchOrdPotential_sound hef
    subst n
    simpa [terms,sparseValue,base,output,val.potential he] using (s.code_potential τ ha w hw ht).symm
  | trim whole kept w child ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw,hk⟩,hc⟩,he⟩,hvf⟩,wlf⟩,wkf⟩,cbf⟩,vo⟩,ko⟩,co⟩ := hv
    have hv := w.checkFast_sound hvf
    have wl := arrEq_sound wlf
    have wk := arrEq_sound wkf
    have cb := arrEq_sound cbf
    have B := (s.sample τ n c).coarsen τ ha w hv
    rw [wl,wk,ko,vo] at B
    have E := sameRow_value he x
    rw [whole.sound hw s τ val,kept.sound hk s τ val] at E
    have C := ih hc
    rw [cb,co] at C
    change sparseValue child.terms _ = (s.sample τ n c).pot τ whole.base.raw whole.output
    linarith

end OrdinaryPotential
end MartonPFR.Certificate

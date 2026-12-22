/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MartonPFR.RowAlgebra
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MartonPFR.Certificate

/-- Pure-Nat binary-tree sparse coordinate accumulator (stores `pos - neg` per coordinate). -/
inductive AccTree where
  | empty : AccTree
  | leaf (pos neg : Nat) : AccTree
  | node (l r : AccTree) : AccTree

namespace AccTree

def addPos (d k v : Nat) : AccTree → AccTree
  | t =>
    match d with
    | 0 =>
      match t with
      | .leaf p n => .leaf (p + v) n
      | _ => .leaf v 0
    | d1 + 1 =>
      match t with
      | .node l r =>
        if k.testBit d1 then .node l (addPos d1 k v r)
        else .node (addPos d1 k v l) r
      | _ =>
        if k.testBit d1 then .node .empty (addPos d1 k v .empty)
        else .node (addPos d1 k v .empty) .empty

def addNeg (d k v : Nat) : AccTree → AccTree
  | t =>
    match d with
    | 0 =>
      match t with
      | .leaf p n => .leaf p (n + v)
      | _ => .leaf 0 v
    | d1 + 1 =>
      match t with
      | .node l r =>
        if k.testBit d1 then .node l (addNeg d1 k v r)
        else .node (addNeg d1 k v l) r
      | _ =>
        if k.testBit d1 then .node .empty (addNeg d1 k v .empty)
        else .node (addNeg d1 k v .empty) .empty

def addTerm (d w : Nat) (t : AccTree) (p : Nat × Int) : Option AccTree :=
  if p.1 < 2 ^ d then
    match p.2 with
    | Int.ofNat n => some (addPos d p.1 (w * n) t)
    | Int.negSucc n => some (addNeg d p.1 (w * (n + 1)) t)
  else none

def addRow (d w : Nat) : SparseRow → AccTree → Option AccTree
  | [], t => some t
  | p :: ps, t =>
    match addTerm d w t p with
    | some t1 => addRow d w ps t1
    | none => none

def allZero : AccTree → Bool
  | .empty => true
  | .leaf p n => p == n
  | .node l r => allZero l && allZero r

/-- Depth-indexed evaluation of an `AccTree`. -/
noncomputable def eval (x : Nat → ℝ) : Nat → Nat → AccTree → ℝ
  | _, _, .empty => 0
  | 0, base, .leaf p n => ((p : ℝ) - (n : ℝ)) * x base
  | _ + 1, _, .leaf _ _ => 0
  | 0, _, .node _ _ => 0
  | d1 + 1, base, .node l r => eval x d1 base l + eval x d1 (base + 2 ^ d1) r

theorem eval_allZero (x : Nat → ℝ) (d base : Nat) (t : AccTree) (h : t.allZero = true) :
    eval x d base t = 0 := by
  induction d generalizing base t with
  | zero =>
    cases t with
    | empty => rfl
    | leaf p n =>
      simp only [allZero, beq_iff_eq] at h
      simp [eval, h]
    | node _ _ => rfl
  | succ d1 ih =>
    cases t with
    | empty => rfl
    | leaf _ _ => rfl
    | node l r =>
      simp only [allZero, Bool.and_eq_true] at h
      simp [eval, ih _ _ h.1, ih _ _ h.2]

private theorem testBit_eq_div_mod (k d1 : Nat) (hk : k < 2 ^ (d1 + 1)) :
    (k.testBit d1 = true → 2 ^ d1 ≤ k ∧ k - 2 ^ d1 < 2 ^ d1 ∧ (k - 2 ^ d1) % 2 ^ d1 = k % 2 ^ d1) ∧
    (k.testBit d1 = false → k < 2 ^ d1) := by
  have htb : k.testBit d1 = decide (k / 2 ^ d1 % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  have hq : k / 2 ^ d1 < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d1)]
    simpa [Nat.pow_succ, Nat.mul_comm] using hk
  have hdm := Nat.div_add_mod k (2 ^ d1)
  have hps : 2 ^ (d1 + 1) = 2 * 2 ^ d1 := by rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · intro ht
    rw [htb, decide_eq_true_eq] at ht
    have hdiv : k / 2 ^ d1 = 1 := by rwa [Nat.mod_eq_of_lt hq] at ht
    have hge : 2 ^ d1 ≤ k := by
      have : 2 ^ d1 * 1 + k % 2 ^ d1 = k := hdiv ▸ hdm
      omega
    have hlt : k - 2 ^ d1 < 2 ^ d1 := by omega
    refine ⟨hge, hlt, ?_⟩
    rw [Nat.mod_eq_of_lt hlt]
    have : 2 ^ d1 * 1 + k % 2 ^ d1 = k := hdiv ▸ hdm
    omega
  · intro hf
    rw [htb, decide_eq_false_iff_not] at hf
    have hdiv : k / 2 ^ d1 = 0 := by rw [Nat.mod_eq_of_lt hq] at hf; generalize k / 2 ^ d1 = q at hq hf; omega
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos d1)).mp hdiv

private theorem addPos_eq_mod (d k v : Nat) (t : AccTree) :
    addPos d k v t = addPos d (k % 2 ^ d) v t := by
  induction d generalizing k t with
  | zero => rfl
  | succ d1 ih =>
    have htb : (k % 2 ^ (d1 + 1)).testBit d1 = k.testBit d1 := by
      rw [Nat.testBit_mod_two_pow]
      simp
    have hmod : (k % 2 ^ (d1 + 1)) % 2 ^ d1 = k % 2 ^ d1 := by
      rw [Nat.mod_mod_of_dvd]
      exact Nat.pow_dvd_pow 2 (Nat.le_succ d1)
    cases t <;> simp only [addPos, htb] <;> split <;>
      rw [ih k, ih (k % 2 ^ (d1 + 1)), hmod]

private theorem addNeg_eq_mod (d k v : Nat) (t : AccTree) :
    addNeg d k v t = addNeg d (k % 2 ^ d) v t := by
  induction d generalizing k t with
  | zero => rfl
  | succ d1 ih =>
    have htb : (k % 2 ^ (d1 + 1)).testBit d1 = k.testBit d1 := by
      rw [Nat.testBit_mod_two_pow]
      simp
    have hmod : (k % 2 ^ (d1 + 1)) % 2 ^ d1 = k % 2 ^ d1 := by
      rw [Nat.mod_mod_of_dvd]
      exact Nat.pow_dvd_pow 2 (Nat.le_succ d1)
    cases t <;> simp only [addNeg, htb] <;> split <;>
      rw [ih k, ih (k % 2 ^ (d1 + 1)), hmod]

/-- Well-formedness: leaves only at depth 0, nodes only at depth > 0. -/
def wf : Nat → AccTree → Prop
  | _, .empty => True
  | 0, .leaf _ _ => True
  | _ + 1, .leaf _ _ => False
  | 0, .node _ _ => False
  | d1 + 1, .node l r => wf d1 l ∧ wf d1 r

theorem wf_empty (d : Nat) : wf d .empty := by cases d <;> trivial

theorem wf_addPos (d k v : Nat) (t : AccTree) (hw : wf d t) : wf d (addPos d k v t) := by
  induction d generalizing t with
  | zero =>
    cases t <;> simp [addPos, wf]
  | succ d1 ih =>
    cases t with
    | empty =>
      simp only [addPos]
      split
      · exact ⟨wf_empty d1, ih _ (wf_empty d1)⟩
      · exact ⟨ih _ (wf_empty d1), wf_empty d1⟩
    | leaf _ _ => exact False.elim hw
    | node l r =>
      simp only [addPos]
      split
      · exact ⟨hw.1, ih _ hw.2⟩
      · exact ⟨ih _ hw.1, hw.2⟩

theorem wf_addNeg (d k v : Nat) (t : AccTree) (hw : wf d t) : wf d (addNeg d k v t) := by
  induction d generalizing t with
  | zero =>
    cases t <;> simp [addNeg, wf]
  | succ d1 ih =>
    cases t with
    | empty =>
      simp only [addNeg]
      split
      · exact ⟨wf_empty d1, ih _ (wf_empty d1)⟩
      · exact ⟨ih _ (wf_empty d1), wf_empty d1⟩
    | leaf _ _ => exact False.elim hw
    | node l r =>
      simp only [addNeg]
      split
      · exact ⟨hw.1, ih _ hw.2⟩
      · exact ⟨ih _ hw.1, hw.2⟩

theorem eval_addPos (x : Nat → ℝ) (d base k v : Nat) (t : AccTree)
    (hw : wf d t) (hk : k < 2 ^ d) :
    eval x d base (addPos d k v t) = eval x d base t + (v : ℝ) * x (base + k) := by
  induction d generalizing base k t with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    cases t with
    | empty => simp [addPos, eval]
    | leaf p n =>
      simp [addPos, eval]
      ring
    | node _ _ => exact False.elim hw
  | succ d1 ih =>
    obtain ⟨hT, hF⟩ := testBit_eq_div_mod k d1 hk
    cases htb : k.testBit d1 with
    | true =>
      obtain ⟨hge, hlt, hmod⟩ := hT htb
      have harg : addPos d1 k v = addPos d1 (k - 2 ^ d1) v := by
        funext u
        rw [addPos_eq_mod d1 k, addPos_eq_mod d1 (k - 2 ^ d1), hmod]
      have hidx : base + 2 ^ d1 + (k - 2 ^ d1) = base + k := by omega
      cases t with
      | empty =>
        simp only [addPos, htb, ite_true, eval, zero_add]
        rw [harg, ih (base + 2 ^ d1) (k - 2 ^ d1) .empty (wf_empty d1) hlt, hidx]
        simp [eval]
      | leaf _ _ => exact False.elim hw
      | node l r =>
        simp only [addPos, htb, ite_true, eval]
        rw [harg, ih (base + 2 ^ d1) (k - 2 ^ d1) r hw.2 hlt, hidx]
        ring
    | false =>
      have hlt : k < 2 ^ d1 := hF htb
      cases t with
      | empty =>
        simp only [addPos, htb, Bool.false_eq_true, ite_false, eval, add_zero]
        rw [ih base k .empty (wf_empty d1) hlt]
        simp [eval]
      | leaf _ _ => exact False.elim hw
      | node l r =>
        simp only [addPos, htb, Bool.false_eq_true, ite_false, eval]
        rw [ih base k l hw.1 hlt]
        ring

theorem eval_addNeg (x : Nat → ℝ) (d base k v : Nat) (t : AccTree)
    (hw : wf d t) (hk : k < 2 ^ d) :
    eval x d base (addNeg d k v t) = eval x d base t - (v : ℝ) * x (base + k) := by
  induction d generalizing base k t with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    cases t with
    | empty => simp [addNeg, eval]
    | leaf p n =>
      simp [addNeg, eval]
      ring
    | node _ _ => exact False.elim hw
  | succ d1 ih =>
    obtain ⟨hT, hF⟩ := testBit_eq_div_mod k d1 hk
    cases htb : k.testBit d1 with
    | true =>
      obtain ⟨hge, hlt, hmod⟩ := hT htb
      have harg : addNeg d1 k v = addNeg d1 (k - 2 ^ d1) v := by
        funext u
        rw [addNeg_eq_mod d1 k, addNeg_eq_mod d1 (k - 2 ^ d1), hmod]
      have hidx : base + 2 ^ d1 + (k - 2 ^ d1) = base + k := by omega
      cases t with
      | empty =>
        simp only [addNeg, htb, ite_true, eval, zero_add]
        rw [harg, ih (base + 2 ^ d1) (k - 2 ^ d1) .empty (wf_empty d1) hlt, hidx]
        simp [eval]
      | leaf _ _ => exact False.elim hw
      | node l r =>
        simp only [addNeg, htb, ite_true, eval]
        rw [harg, ih (base + 2 ^ d1) (k - 2 ^ d1) r hw.2 hlt, hidx]
        ring
    | false =>
      have hlt : k < 2 ^ d1 := hF htb
      cases t with
      | empty =>
        simp only [addNeg, htb, Bool.false_eq_true, ite_false, eval, add_zero]
        rw [ih base k .empty (wf_empty d1) hlt]
        simp [eval]
      | leaf _ _ => exact False.elim hw
      | node l r =>
        simp only [addNeg, htb, Bool.false_eq_true, ite_false, eval]
        rw [ih base k l hw.1 hlt]
        ring

theorem addTerm_sound (x : Nat → ℝ) (d w : Nat) (t t1 : AccTree) (p : Nat × Int)
    (hw : wf d t) (h : addTerm d w t p = some t1) :
    wf d t1 ∧ eval x d 0 t1 = eval x d 0 t + (w : ℝ) * ((p.2 : ℝ) * x p.1) := by
  unfold addTerm at h
  split at h
  · rename_i hlt
    cases hp : p.2 with
    | ofNat n =>
      rw [hp] at h
      simp only [Option.some.injEq] at h
      subst t1
      refine ⟨wf_addPos d p.1 (w * n) t hw, ?_⟩
      rw [eval_addPos x d 0 p.1 (w * n) t hw hlt, Nat.zero_add]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
      ring
    | negSucc n =>
      rw [hp] at h
      simp only [Option.some.injEq] at h
      subst t1
      refine ⟨wf_addNeg d p.1 (w * (n + 1)) t hw, ?_⟩
      rw [eval_addNeg x d 0 p.1 (w * (n + 1)) t hw hlt, Nat.zero_add]
      simp only [Int.cast_negSucc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  · cases h

theorem addRow_sound (x : Nat → ℝ) (d w : Nat) (r : SparseRow) (t t1 : AccTree)
    (hw : wf d t) (h : addRow d w r t = some t1) :
    wf d t1 ∧ eval x d 0 t1 = eval x d 0 t + (w : ℝ) * sparseValue r x := by
  induction r generalizing t with
  | nil =>
    simp only [addRow, Option.some.injEq] at h
    subst t1
    exact ⟨hw, by simp [sparseValue]⟩
  | cons p ps ih =>
    simp only [addRow] at h
    cases ht : addTerm d w t p with
    | none => simp [ht] at h
    | some tm =>
      rw [ht] at h
      obtain ⟨hwm, hem⟩ := addTerm_sound x d w t tm p hw ht
      obtain ⟨hw1, he1⟩ := ih tm hwm h
      refine ⟨hw1, ?_⟩
      rw [he1, hem]
      simp only [sparseValue, List.map_cons, List.sum_cons]
      ring

end AccTree

/-- O(log N) binary tree for fast kernel lookup of library items / curve points. -/
inductive LookupTree (α : Type) where
  | empty : LookupTree α
  | leaf (v : α) : LookupTree α
  | node (l r : LookupTree α) : LookupTree α

namespace LookupTree

def get? {α : Type} (d : Nat) : LookupTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i =>
    match d with
    | 0 => none
    | d1 + 1 => if i.testBit d1 then get? d1 r i else get? d1 l i

def allOk {α : Type} (p : α → Bool) : LookupTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => allOk p l && allOk p r

theorem get?_ok {α : Type} {p : α → Bool} {t : LookupTree α}
    (h : t.allOk p = true) {d i : Nat} {v : α} (hg : t.get? d i = some v) :
    p v = true := by
  induction t generalizing d with
  | empty => simp [get?] at hg
  | leaf u =>
    simp only [get?, Option.some.injEq] at hg
    subst hg
    exact h
  | node l r ihl ihr =>
    simp only [allOk, Bool.and_eq_true] at h
    cases d with
    | zero => simp [get?] at hg
    | succ d1 =>
      simp only [get?] at hg
      split at hg
      · exact ihr h.2 hg
      · exact ihl h.1 hg

def allProp {α : Type} (P : α → Prop) : LookupTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => allProp P l ∧ allProp P r

theorem get?_prop {α : Type} {P : α → Prop} {t : LookupTree α}
    (h : t.allProp P) {d i : Nat} {v : α} (hg : t.get? d i = some v) :
    P v := by
  induction t generalizing d with
  | empty => simp [get?] at hg
  | leaf u =>
    simp only [get?, Option.some.injEq] at hg
    subst hg
    exact h
  | node l r ihl ihr =>
    cases d with
    | zero => simp [get?] at hg
    | succ d1 =>
      simp only [get?] at hg
      split at hg
      · exact ihr h.2 hg
      · exact ihl h.1 hg

def ofList {α : Type} (d : Nat) : List α → LookupTree α
  | [] => .empty
  | xs =>
    match d with
    | 0 => match xs with | v :: _ => .leaf v | [] => .empty
    | d1 + 1 =>
      let half := 1 <<< d1
      .node (ofList d1 (xs.take half)) (ofList d1 (xs.drop half))

theorem allProp_ofList {α : Type} {P : α → Prop} (d : Nat) (xs : List α)
    (h : ∀ x ∈ xs, P x) : (ofList d xs).allProp P := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => trivial
    | cons v vs => exact h v (by simp)
  | succ d1 ih =>
    cases xs with
    | nil => trivial
    | cons v vs =>
      simp only [ofList, allProp]
      refine ⟨ih _ fun x hx => h x (List.mem_of_mem_take hx),
              ih _ fun x hx => h x (List.mem_of_mem_drop hx)⟩

end LookupTree

end MartonPFR.Certificate

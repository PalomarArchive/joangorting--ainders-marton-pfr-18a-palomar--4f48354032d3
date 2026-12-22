/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import MartonPFR.MarkedCodes
public import MartonPFR.ObservedBlocks
public import MartonPFR.BridgeRows
public import MartonPFR.AccTree

open scoped Classical

@[expose] public section

namespace MartonPFR.BinaryRows

open MartonPFR.Certificate

/-- Compress a list of bit positions into maximal contiguous runs `(start, len)`. -/
def toRunsAux (start len : Nat) : List Nat → List (Nat × Nat)
  | [] => [(start, len)]
  | p :: ps =>
    if p == start + len then toRunsAux start (len + 1) ps
    else (start, len) :: toRunsAux p 1 ps

def toRuns : List Nat → List (Nat × Nat)
  | [] => []
  | p :: ps => toRunsAux p 1 ps

def expandRuns : List (Nat × Nat) → List Nat
  | [] => []
  | (s, l) :: rs => (List.range l).map (s + ·) ++ expandRuns rs

private theorem range_succ_map (s l : Nat) :
    (List.range (l + 1)).map (s + ·) = (List.range l).map (s + ·) ++ [s + l] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

private theorem toRunsAux_expand : ∀ (ps : List Nat) (s l : Nat),
    expandRuns (toRunsAux s l ps) = (List.range l).map (s + ·) ++ ps := by
  intro ps
  induction ps with
  | nil => intro s l; simp [toRunsAux, expandRuns]
  | cons p ps ih =>
    intro s l
    simp only [toRunsAux]
    split
    · rename_i heq
      have hp : p = s + l := beq_iff_eq.mp heq
      rw [ih s (l + 1), range_succ_map, List.append_assoc, List.singleton_append, hp]
    · simp [expandRuns, ih p 1]

private theorem expandRuns_toRuns (ps : List Nat) : expandRuns (toRuns ps) = ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    simp [toRuns, toRunsAux_expand]

/-- Bitmask with `len` ones starting at bit `start`: `((2^len) - 1) * (2^start)`. -/
def runMask (s l : Nat) : Nat := ((2 ^ l) - 1) * (2 ^ s)

private theorem testBit_two_pow_sub_one (l b : Nat) :
    (2 ^ l - 1).testBit b = decide (b < l) := by
  have h := Nat.testBit_two_pow_sub_one (n := l) (i := b)
  exact h

private theorem runMask_testBit (s l b : Nat) :
    (runMask s l).testBit b = decide (s ≤ b ∧ b < s + l) := by
  unfold runMask
  rw [Nat.testBit_mul_two_pow]
  by_cases h : s ≤ b
  · simp only [h, true_and, decide_true, Bool.true_and]
    rw [testBit_two_pow_sub_one]
    exact decide_eq_decide.mpr (by omega)
  · simp [h]

/-- O(#runs) check that all runs lie in `[0, width)` and are pairwise disjoint. -/
def buildRunMask (width : Nat) : Nat → List (Nat × Nat) → Option Nat
  | acc, [] => some acc
  | acc, (s, l) :: rs =>
    let m := runMask s l
    if s + l ≤ width && (acc &&& m) == 0 then
      buildRunMask width (acc ||| m) rs
    else none

private theorem mem_expandRuns_iff (runs : List (Nat × Nat)) (b : Nat) :
    b ∈ expandRuns runs ↔ ∃ sl ∈ runs, sl.1 ≤ b ∧ b < sl.1 + sl.2 := by
  induction runs with
  | nil => simp [expandRuns]
  | cons sl rs ih =>
    rcases sl with ⟨s, l⟩
    simp only [expandRuns, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, ih]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨sl', hsl', h1, h2⟩)
      · exact ⟨(s, l), Or.inl rfl, by omega, by omega⟩
      · exact ⟨sl', Or.inr hsl', h1, h2⟩
    · rintro ⟨sl', rfl | hsl', h1, h2⟩
      · exact Or.inl ⟨b - s, by omega, by omega⟩
      · exact Or.inr ⟨sl', hsl', h1, h2⟩

private theorem buildRunMask_sound (width : Nat) (runs : List (Nat × Nat)) (acc res : Nat)
    (h : buildRunMask width acc runs = some res) :
    (∀ x ∈ expandRuns runs, x < width) ∧
    (∀ x ∈ expandRuns runs, acc.testBit x = false) ∧
    (expandRuns runs).Nodup ∧
    (∀ b : Nat, res.testBit b = (acc.testBit b || decide (b ∈ expandRuns runs))) := by
  induction runs generalizing acc with
  | nil =>
    simp only [buildRunMask, Option.some.injEq] at h
    subst res
    simp [expandRuns]
  | cons sl rs ih =>
    rcases sl with ⟨s, l⟩
    simp only [buildRunMask] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨hbound, hdisj⟩ := hcond
      obtain ⟨h1, h2, h3, h4⟩ := ih (acc ||| runMask s l) h
      have hor (b : Nat) : (acc ||| runMask s l).testBit b =
          (acc.testBit b || decide (s ≤ b ∧ b < s + l)) := by
        rw [Nat.testBit_or, runMask_testBit]
      have hacc_zero (b : Nat) (hsb : s ≤ b) (hbl : b < s + l) : acc.testBit b = false := by
        have ht := congrArg (fun z : Nat => z.testBit b) hdisj
        simp only [Nat.testBit_and, Nat.zero_testBit, runMask_testBit, hsb, hbl, and_self,
          decide_true, Bool.and_true] at ht
        exact ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [expandRuns, List.mem_append, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨j, hj, rfl⟩ | hxr
        · omega
        · exact h1 x hxr
      · intro x hx
        simp only [expandRuns, List.mem_append, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨j, hj, rfl⟩ | hxr
        · exact hacc_zero (s + j) (by omega) (by omega)
        · have hx' := h2 x hxr
          rw [hor] at hx'
          exact (Bool.or_eq_false_iff.mp hx').1
      · simp only [expandRuns]
        rw [List.nodup_append]
        refine ⟨?_, h3, ?_⟩
        · exact List.nodup_range.map (fun _ _ hab => by omega)
        · intro x hx y hy hxy
          subst hxy
          simp only [List.mem_map, List.mem_range] at hx
          rcases hx with ⟨j, hj, rfl⟩
          have hy' := h2 (s + j) hy
          rw [hor] at hy'
          have : s ≤ s + j ∧ s + j < s + l := ⟨by omega, by omega⟩
          simp [this] at hy'
      · intro b
        rw [h4 b, hor b]
        have hmem : decide (b ∈ expandRuns ((s, l) :: rs)) =
            (decide (s ≤ b ∧ b < s + l) || decide (b ∈ expandRuns rs)) := by
          simp only [expandRuns, List.mem_append, List.mem_map, List.mem_range, Bool.decide_or]
          congr 1
          refine decide_eq_decide.mpr ?_
          constructor
          · rintro ⟨j, hj, rfl⟩; omega
          · rintro ⟨h1, h2⟩; exact ⟨b - s, by omega, by omega⟩
        rw [hmem, Bool.or_assoc]
    · cases h

/-- Precompute `(start, len, 2^start, 2^len)` once per CodeWitness. -/
def prepRuns : List (Nat × Nat) → List (Nat × Nat × Nat × Nat)
  | [] => []
  | (s, l) :: rs => (s, l, 2 ^ s, 2 ^ l) :: prepRuns rs

/-- Unpack `comp` into `raw` by contiguous bit-runs. -/
def unpackRuns : List (Nat × Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (_, _, pS, pL) :: rs, comp =>
    ((comp % pL) * pS) ||| unpackRuns rs (comp / pL)

private theorem unpackRuns_spec (width : Nat) (runs : List (Nat × Nat)) :
    ∀ (acc res : Nat), buildRunMask width acc runs = some res →
    ∀ (comp : Nat), comp < 2 ^ (expandRuns runs).length →
    (∀ i : Fin (expandRuns runs).length,
      (unpackRuns (prepRuns runs) comp).testBit (expandRuns runs)[i.val] = comp.testBit i.val) ∧
    (∀ b : Nat, b ∉ expandRuns runs → (unpackRuns (prepRuns runs) comp).testBit b = false) := by
  induction runs with
  | nil =>
    intro acc res _ comp _
    refine ⟨fun i => by simp [expandRuns] at i; exact Fin.elim0 i, fun _ _ => by simp [prepRuns, unpackRuns]⟩
  | cons sl rs ih =>
    rcases sl with ⟨s, l⟩
    intro acc res hmask comp hcomp
    simp only [buildRunMask] at hmask
    split at hmask
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      have hlen : (expandRuns ((s, l) :: rs)).length = l + (expandRuns rs).length := by
        simp [expandRuns]
      have hcomp_div : comp / 2 ^ l < 2 ^ (expandRuns rs).length := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)]
        rw [← Nat.pow_add, Nat.add_comm]
        simpa [hlen] using hcomp
      obtain ⟨ih_in, ih_out⟩ := ih (acc ||| runMask s l) res hmask (comp / 2 ^ l) hcomp_div
      obtain ⟨_, h2, _, _⟩ := buildRunMask_sound width rs (acc ||| runMask s l) res hmask
      have hdisj_rs (x : Nat) (hx : x ∈ expandRuns rs) : ¬ (s ≤ x ∧ x < s + l) := by
        have hx' := h2 x hx
        rw [Nat.testBit_or, runMask_testBit] at hx'
        have := (Bool.or_eq_false_iff.mp hx').2
        simpa using this
      have hhead_tb (b : Nat) :
          ((comp % 2 ^ l) * 2 ^ s).testBit b =
            if s ≤ b ∧ b < s + l then comp.testBit (b - s) else false := by
        rw [Nat.testBit_mul_two_pow]
        by_cases h1 : s ≤ b
        · simp only [h1, true_and, decide_true, Bool.true_and]
          rw [Nat.testBit_mod_two_pow]
          by_cases h2 : b < s + l
          · have : b - s < l := by omega
            simp [h2, this]
          · have : ¬ (b - s < l) := by omega
            simp [h2, this]
        · simp [h1]
      have hstep (b : Nat) :
          (unpackRuns (prepRuns ((s, l) :: rs)) comp).testBit b =
            (((comp % 2 ^ l) * 2 ^ s).testBit b || (unpackRuns (prepRuns rs) (comp / 2 ^ l)).testBit b) := by
        simp only [prepRuns, unpackRuns, Nat.testBit_or]
      refine ⟨?_, ?_⟩
      · intro i
        rw [hstep, hhead_tb]
        by_cases hil : i.val < l
        · have hidx : (expandRuns ((s, l) :: rs))[i.val] = s + i.val := by
            change ((List.range l).map (s + ·) ++ expandRuns rs)[i.val] = s + i.val
            rw [List.getElem_append_left (by simp [hil])]
            simp
          rw [hidx]
          have hnotmem : s + i.val ∉ expandRuns rs := fun hm => hdisj_rs (s + i.val) hm ⟨by omega, by omega⟩
          rw [ih_out (s + i.val) hnotmem, Bool.or_false]
          have hcond_i : s ≤ s + i.val ∧ s + i.val < s + l := ⟨by omega, by omega⟩
          simp [hcond_i]
        · have hge : l ≤ i.val := by omega
          have hlt : i.val - l < (expandRuns rs).length := by
            have h1 : i.val < (expandRuns ((s, l) :: rs)).length := i.isLt
            omega
          have hidx : (expandRuns ((s, l) :: rs))[i.val] = (expandRuns rs)[i.val - l] := by
            change ((List.range l).map (s + ·) ++ expandRuns rs)[i.val] = (expandRuns rs)[i.val - l]
            rw [List.getElem_append_right (by simp [hge])]
            simp
          rw [hidx]
          have hmem : (expandRuns rs)[i.val - l] ∈ expandRuns rs := List.getElem_mem hlt
          have hnothead : ¬ (s ≤ (expandRuns rs)[i.val - l] ∧ (expandRuns rs)[i.val - l] < s + l) :=
            hdisj_rs _ hmem
          simp only [hnothead, ↓reduceIte, Bool.false_or]
          have hr := ih_in ⟨i.val - l, hlt⟩
          rw [hr, Nat.testBit_div_two_pow]
          congr 1
          dsimp only
          omega
      · intro b hb
        simp only [expandRuns, List.mem_append, List.mem_map, List.mem_range, not_or] at hb
        obtain ⟨hb1, hb2⟩ := hb
        rw [hstep, hhead_tb, ih_out b hb2, Bool.or_false]
        have hnothead : ¬ (s ≤ b ∧ b < s + l) := by
          intro ⟨h1, h2⟩
          exact hb1 ⟨b - s, by omega, by omega⟩
        simp [hnothead]
    · cases hmask

def checkUnpackRows (pruns : List (Nat × Nat × Nat × Nat)) (compBound : Nat) :
    List Nat → List Nat → Bool
  | [], [] => true
  | r :: rs, c :: cs =>
    decide (c < compBound) && (r == unpackRuns pruns c) && checkUnpackRows pruns compBound rs cs
  | _, _ => false

private theorem checkUnpackRows_sound (pruns : List (Nat × Nat × Nat × Nat)) (compBound : Nat)
    (rs cs : List Nat) (h : checkUnpackRows pruns compBound rs cs = true) :
    rs.length = cs.length ∧
    ∀ (j : Nat) (hj : j < rs.length), (cs[j]?.getD 0) < compBound ∧ rs[j] = unpackRuns pruns (cs[j]?.getD 0) := by
  induction rs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨rfl, fun _ hj => by simp at hj⟩
    | cons _ _ => simp [checkUnpackRows] at h
  | cons r rs ih =>
    cases cs with
    | nil => simp [checkUnpackRows] at h
    | cons c cs =>
      simp only [checkUnpackRows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hlt, heq⟩, hrest⟩ := h
      obtain ⟨hlen, hfn⟩ := ih cs hrest
      refine ⟨congrArg Nat.succ hlen, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using And.intro hlt heq
      | succ j' => exact hfn j' (by simpa using hj)

/-- O(N) identity fast-path check for `reconstructsFast`. -/
def checkIdReconstruct : Nat → List (List Nat) → Bool
  | _, [] => true
  | idx, [j] :: rest => (j == idx) && checkIdReconstruct (idx + 1) rest
  | _, _ => false

private theorem checkIdReconstruct_sound (idx : Nat) (ps : List (List Nat))
    (h : checkIdReconstruct idx ps = true) :
    ∀ j : Fin ps.length, ps[j] = [idx + j.val] := by
  induction ps generalizing idx with
  | nil => intro j; exact Fin.elim0 j
  | cons p ps ih =>
    cases p with
    | nil => simp [checkIdReconstruct] at h
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [checkIdReconstruct, Bool.and_eq_true, beq_iff_eq] at h
        intro j
        cases j using Fin.cases with
        | zero => simp [h.1]
        | succ j' =>
          have := ih (idx + 1) h.2 j'
          simpa [Nat.add_assoc, Nat.add_comm 1] using this
      | cons _ _ => simp [checkIdReconstruct] at h

/-- O(log N) LookupTree-based `combine` replacing Array.getD! -/
def combineTree (depth : Nat) (wt : LookupTree Nat) : List Nat → Nat
  | [] => 0
  | i :: is => (wt.get? depth i).getD 0 ^^^ combineTree depth wt is

private theorem get?_mod_eq {α : Type} : ∀ (d : Nat) (t : LookupTree α) (j : Nat),
    t.get? d (j % 2 ^ d) = t.get? d j := by
  intro d
  induction d with
  | zero => intro t j; cases t <;> rfl
  | succ m ihm =>
    intro t j
    cases t with
    | empty => rfl
    | leaf _ => rfl
    | node l r =>
      simp only [LookupTree.get?]
      have htb : (j % 2 ^ (m + 1)).testBit m = j.testBit m := by
        rw [Nat.testBit_mod_two_pow]; simp
      rw [htb]
      have hdvd : 2 ^ m ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (Nat.le_succ m)
      split
      · rw [← ihm r (j % 2 ^ (m + 1)), Nat.mod_mod_of_dvd j hdvd, ihm r j]
      · rw [← ihm l (j % 2 ^ (m + 1)), Nat.mod_mod_of_dvd j hdvd, ihm l j]

private theorem get?_ofList_eq {α : Type} : ∀ (d : Nat) (xs : List α) (j : Nat),
    j < 2 ^ d → (LookupTree.ofList d xs).get? d j = xs[j]? := by
  intro d
  induction d with
  | zero =>
    intro xs j hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases xs with
    | nil => rfl
    | cons v vs => rfl
  | succ d1 ih =>
    intro xs j hj
    cases xs with
    | nil => rfl
    | cons v vs =>
      simp only [LookupTree.ofList, LookupTree.get?]
      have hhalf : (1 <<< d1) = 2 ^ d1 := by simp [Nat.shiftLeft_eq]
      rw [hhalf]
      by_cases hbit : j.testBit d1 = true
      · simp only [hbit, ↓reduceIte]
        have hge : 2 ^ d1 ≤ j := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_iff_ne, ne_eq] at hbit
          have hq : 1 ≤ j / 2 ^ d1 := by generalize j / 2 ^ d1 = q at hbit ⊢; omega
          simpa using (Nat.le_div_iff_mul_le (Nat.two_pow_pos d1)).mp hq
        have hsub : j - 2 ^ d1 < 2 ^ d1 := by
          have : 2 ^ (d1 + 1) = 2 ^ d1 + 2 ^ d1 := by rw [Nat.pow_succ]; omega
          omega
        have hmod : j % 2 ^ d1 = j - 2 ^ d1 := by
          have : j = (j - 2 ^ d1) + 2 ^ d1 := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
        rw [← get?_mod_eq d1 _ j, hmod, ih _ (j - 2 ^ d1) hsub, List.getElem?_drop]
        congr 1; omega
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        have hlt : j < 2 ^ d1 := by
          have hbf : j.testBit d1 = false := by cases hb : j.testBit d1 <;> simp_all
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_eq_false_iff_eq] at hbf
          have hdiv : j / 2 ^ d1 < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d1)).mpr (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hj)
          have hdiv0 : j / 2 ^ d1 = 0 := by generalize j / 2 ^ d1 = q at hbf hdiv ⊢; omega
          exact (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos d1))
        rw [ih _ j hlt, List.getElem?_take_of_lt hlt]

private theorem combineTree_eq (depth : Nat) (w : Array Nat) (js : List Nat)
    (hbound : js.all (fun j => j < 2 ^ depth) = true) :
    combineTree depth (LookupTree.ofList depth w.toList) js = combine w js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbound
    simp only [combineTree, combine, List.foldr_cons]
    rw [get?_ofList_eq depth w.toList j hbound.1, ih hbound.2]
    simp [combine]

def checkReconstructList (depth : Nat) (wt : LookupTree Nat) : List (List Nat) → List Nat → Bool
  | [], [] => true
  | js :: jss, d :: ds =>
    (js.all (fun j => j < 2 ^ depth)) &&
    (combineTree depth wt js == d) &&
    checkReconstructList depth wt jss ds
  | _, _ => false

private theorem checkReconstructList_sound (depth : Nat) (w : Array Nat) (jss : List (List Nat)) (ds : List Nat)
    (h : checkReconstructList depth (LookupTree.ofList depth w.toList) jss ds = true) :
    ∀ j : Fin ds.length, combine w (jss[j.val]?.getD []) = ds[j] := by
  induction ds generalizing jss with
  | nil => intro j; exact Fin.elim0 j
  | cons d ds ih =>
    cases jss with
    | nil => simp [checkReconstructList] at h
    | cons js jss =>
      simp only [checkReconstructList, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hb, heq⟩, hrest⟩ := h
      intro j
      cases j using Fin.cases with
      | zero =>
        simpa [combineTree_eq depth w js hb] using heq
      | succ j' =>
        simpa using ih jss hrest j'

/-- O(N) List-based Array Nat equality (avoids O(N^2) kernel Array.beq / Array.decEq!). -/
def arrEq (a b : Array Nat) : Bool := a.toList == b.toList

theorem arrEq_sound {a b : Array Nat} (h : arrEq a b = true) : a = b :=
  Array.toList_inj.mp (beq_iff_eq.mp h)

def reconstructsFast (w d : Array Nat) (proofs : Array (List Nat)) : Bool :=
  if arrEq w d && proofs.size == w.size && checkIdReconstruct 0 proofs.toList then true
  else
    let depth := w.size.log2 + 1
    let wt := LookupTree.ofList depth w.toList
    checkReconstructList depth wt proofs.toList d.toList

theorem reconstructsFast_sound {w d : Array Nat} {proofs : Array (List Nat)}
    (h : reconstructsFast w d proofs = true) : reconstructs w d proofs := by
  unfold reconstructsFast at h
  by_cases hid : (arrEq w d && proofs.size == w.size && checkIdReconstruct 0 proofs.toList) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hid
    obtain ⟨⟨hwd, hsz⟩, hchk⟩ := hid
    have hwd' := arrEq_sound hwd
    subst hwd'
    intro j
    have hj : j.val < proofs.toList.length := by simp [hsz]
    have hp : proofs[j.val]?.getD [] = [j.val] := by
      have h1 := checkIdReconstruct_sound 0 proofs.toList hchk ⟨j.val, hj⟩
      have h2 : proofs.toList[j.val]? = some [j.val] := by
        rw [List.getElem?_eq_getElem hj]; simpa using h1
      have h3 : proofs[j.val]? = some [j.val] := by simpa [Array.getElem?_toList] using h2
      simp [h3]
    rw [hp]
    simp [combine, j.isLt]
  · simp only [hid, Bool.false_eq_true, ↓reduceIte] at h
    intro j
    have H := checkReconstructList_sound (w.size.log2 + 1) w proofs.toList d.toList h ⟨j.val, j.isLt⟩
    simpa [Array.getElem?_toList] using H

/-- Run-based CodeWitness checker using contiguous bit-run unpacking and LookupTree reconstruction. -/
def CodeWitness.checkFast (r : CodeWitness) : Bool :=
  let runs := toRuns r.positions.toList
  match buildRunMask r.width 0 runs with
  | none => false
  | some _ =>
    let pruns := prepRuns runs
    let compBound := 2 ^ r.positions.size
    checkUnpackRows pruns compBound r.raw.toList r.compact.toList &&
    reconstructsFast r.compact r.canonical r.forward &&
    reconstructsFast r.canonical r.compact r.backward

theorem CodeWitness.checkFast_sound (r : CodeWitness) (h : r.checkFast = true) : r.valid := by
  unfold checkFast at h
  generalize hruns : toRuns r.positions.toList = runs at h
  have hexp : expandRuns runs = r.positions.toList := by rw [← hruns, expandRuns_toRuns]
  cases hm : buildRunMask r.width 0 runs with
  | none => simp [hm] at h
  | some posMask =>
    simp only [hm, Bool.and_eq_true] at h
    obtain ⟨⟨hpack, hfw⟩, hbw⟩ := h
    obtain ⟨hlt_mem, _, hnodup, _⟩ := buildRunMask_sound r.width runs 0 posMask hm
    obtain ⟨hsz, hrows⟩ := checkUnpackRows_sound (prepRuns runs) (2 ^ r.positions.size) r.raw.toList r.compact.toList hpack
    have hpos_len : (expandRuns runs).length = r.positions.size := by rw [hexp]; simp
    refine ⟨?_, ?_, hsz, ?_, ?_, reconstructsFast_sound hfw, reconstructsFast_sound hbw⟩
    · intro i
      have hmem : r.positions[i] ∈ expandRuns runs := by
        rw [hexp]; exact List.getElem_mem (by simp)
      exact hlt_mem _ hmem
    · intro i j hij
      have hnd : r.positions.toList.Nodup := hexp ▸ hnodup
      have hfin : (⟨i.val, by simp⟩ : Fin r.positions.toList.length) = ⟨j.val, by simp⟩ :=
        List.nodup_iff_injective_getElem.mp hnd (by simpa using hij)
      exact Fin.ext (congrArg Fin.val hfin)
    · intro j i
      obtain ⟨hc_lt, hrow_eq⟩ := hrows j.val (by simp)
      have hc_lt' : (r.compact.toList[j.val]?.getD 0) < 2 ^ (expandRuns runs).length := by
        rw [hpos_len]; exact hc_lt
      have hspec := (unpackRuns_spec r.width runs 0 posMask hm _ hc_lt').1 ⟨i.val, by rw [hpos_len]; exact i.isLt⟩
      have hpos_i : (expandRuns runs)[i.val]'(by rw [hpos_len]; exact i.isLt) = r.positions[i] := by
        simp [hexp]
      have hr_j : r.raw[j] = r.raw.toList[j.val]'(by simp) := rfl
      rw [hr_j, hrow_eq, ← hpos_i]
      simpa using hspec
    · intro j k hk
      obtain ⟨hc_lt, hrow_eq⟩ := hrows j.val (by simp)
      have hc_lt' : (r.compact.toList[j.val]?.getD 0) < 2 ^ (expandRuns runs).length := by
        rw [hpos_len]; exact hc_lt
      have hmem : k.val ∈ expandRuns runs := by
        by_contra hnm
        have hfalse := (unpackRuns_spec r.width runs 0 posMask hm _ hc_lt').2 k.val hnm
        have hr_j : r.raw[j] = r.raw.toList[j.val]'(by simp) := rfl
        rw [hr_j, hrow_eq, hfalse] at hk
        cases hk
      rw [hexp] at hmem
      obtain ⟨a, ha_lt, ha_eq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨a, by simpa using ha_lt⟩, ha_eq⟩

/-- Run-based FlagWitness checker. -/
def FlagWitness.checkFast (r : FlagWitness) : Bool :=
  let runs := toRuns r.positions.toList
  match buildRunMask r.width 0 runs with
  | none => false
  | some _ =>
    let pruns := prepRuns runs
    let compBound := 2 ^ r.positions.size
    checkUnpackRows pruns compBound r.raw.toList r.compact.toList &&
    decide (r.compactOutput < compBound) &&
    (r.sourceOutput == unpackRuns pruns r.compactOutput) &&
    reconstructsFast r.compact r.canonical r.forward &&
    reconstructsFast r.canonical r.compact r.backward &&
    (combine r.compact r.known == (r.compactOutput ^^^ r.output)) &&
    (combine r.canonical r.reverseKnown == (r.output ^^^ r.compactOutput))

theorem FlagWitness.checkFast_sound (r : FlagWitness) (h : r.checkFast = true) : r.valid := by
  unfold checkFast at h
  generalize hruns : toRuns r.positions.toList = runs at h
  have hexp : expandRuns runs = r.positions.toList := by rw [← hruns, expandRuns_toRuns]
  cases hm : buildRunMask r.width 0 runs with
  | none => simp [hm] at h
  | some posMask =>
    simp only [hm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hpack, houtLt⟩, houtEq⟩, hfw⟩, hbw⟩, hkn⟩, hrkn⟩ := h
    have hcw : r.toCodeWitness.valid := by
      apply CodeWitness.checkFast_sound
      simp [CodeWitness.checkFast, hruns, hm, hpack, hfw, hbw]
    have hpos_len : (expandRuns runs).length = r.positions.size := by rw [hexp]; simp
    have houtLt' : r.compactOutput < 2 ^ (expandRuns runs).length := by rw [hpos_len]; exact houtLt
    have hspec := unpackRuns_spec r.width runs 0 posMask hm r.compactOutput houtLt'
    refine ⟨hcw, ?_, ?_, hkn, hrkn⟩
    · intro i
      have hpos_i : (expandRuns runs)[i.val]'(by rw [hpos_len]; exact i.isLt) = r.positions[i] := by
        simp [hexp]
      rw [houtEq, ← hpos_i]
      exact hspec.1 ⟨i.val, by rw [hpos_len]; exact i.isLt⟩
    · intro i hi
      have hmem : i.val ∈ expandRuns runs := by
        by_contra hnm
        have hfalse := hspec.2 i.val hnm
        rw [houtEq, hfalse] at hi
        cases hi
      rw [hexp] at hmem
      obtain ⟨a, ha_lt, ha_eq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨a, by simpa using ha_lt⟩, ha_eq⟩

def checkJoinsList (d1 d2 : Nat) (wt1 wt2 : LookupTree Nat) :
    List (List Nat) → List (List Nat) → List Nat → Bool
  | [], [], [] => true
  | l :: ls, r :: rs, u :: us =>
    (l.all (fun j => j < 2 ^ d1)) && (r.all (fun j => j < 2 ^ d2)) &&
    ((combineTree d1 wt1 l ^^^ combineTree d2 wt2 r) == u) &&
    checkJoinsList d1 d2 wt1 wt2 ls rs us
  | _, _, _ => false

private theorem checkJoinsList_sound (d1 d2 : Nat) (w z : Array Nat)
    (ls rs : List (List Nat)) (us : List Nat)
    (h : checkJoinsList d1 d2 (LookupTree.ofList d1 w.toList) (LookupTree.ofList d2 z.toList) ls rs us = true) :
    ∀ j : Fin us.length, combine w (ls[j.val]?.getD []) ^^^ combine z (rs[j.val]?.getD []) = us[j] := by
  induction us generalizing ls rs with
  | nil => intro j; exact Fin.elim0 j
  | cons u us ih =>
    cases ls with
    | nil => simp [checkJoinsList] at h
    | cons l ls =>
      cases rs with
      | nil => simp [checkJoinsList] at h
      | cons r rs =>
        simp only [checkJoinsList, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨hl, hr⟩, heq⟩, hrest⟩ := h
        intro j
        cases j using Fin.cases with
        | zero =>
          simpa [combineTree_eq d1 w l hl, combineTree_eq d2 z r hr] using heq
        | succ j' =>
          simpa using ih ls rs hrest j'

def joinsFast (w z u : Array Nat) (left right : Array (List Nat)) : Bool :=
  let d1 := w.size.log2 + 1
  let d2 := z.size.log2 + 1
  checkJoinsList d1 d2 (LookupTree.ofList d1 w.toList) (LookupTree.ofList d2 z.toList)
    left.toList right.toList u.toList

theorem joinsFast_sound {w z u : Array Nat} {left right : Array (List Nat)}
    (h : joinsFast w z u left right = true) : joins w z u left right := by
  intro j
  have H := checkJoinsList_sound (w.size.log2 + 1) (z.size.log2 + 1) w z
    left.toList right.toList u.toList h ⟨j.val, j.isLt⟩
  simpa [Array.getElem?_toList] using H

def PairBasis.checkFast (b : PairBasis) : Bool :=
  reconstructsFast b.top b.left b.toLeft &&
  reconstructsFast b.top b.right b.toRight &&
  joinsFast b.left b.right b.top b.fromLeft b.fromRight

theorem PairBasis.checkFast_sound (b : PairBasis) (h : b.checkFast = true) : b.valid := by
  simp only [checkFast, Bool.and_eq_true] at h
  exact ⟨reconstructsFast_sound h.1.1, reconstructsFast_sound h.1.2, joinsFast_sound h.2⟩

def ConditioningWitness.checkFast (r : ConditioningWitness) : Bool :=
  reconstructsFast r.w r.z r.toCoarse &&
  (combine r.w r.toShift == r.shift)

theorem ConditioningWitness.checkFast_sound (r : ConditioningWitness) (h : r.checkFast = true) : r.valid := by
  simp only [checkFast, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨reconstructsFast_sound h.1, h.2⟩

def BridgeWitness.checkFast (r : BridgeWitness) : Bool :=
  reconstructsFast r.common r.left r.toLeft &&
  reconstructsFast r.common r.right r.toRight &&
  (combine r.common r.translateLeft == (r.u ^^^ r.v))

theorem BridgeWitness.checkFast_sound (r : BridgeWitness) (h : r.checkFast = true) : r.valid := by
  simp only [checkFast, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨reconstructsFast_sound h.1.1, reconstructsFast_sound h.1.2, h.2⟩

def RowWitness.checkFast (r : RowWitness) : Bool :=
  reconstructsFast r.w r.i r.wi &&
  reconstructsFast r.z r.i r.zi &&
  joinsFast r.w r.z r.u r.wl r.zr &&
  (r.u.size + r.i.size == r.w.size + r.z.size)

theorem RowWitness.checkFast_sound (r : RowWitness) (h : r.checkFast = true) : r.valid := by
  simp only [checkFast, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨reconstructsFast_sound h.1.1.1, reconstructsFast_sound h.1.1.2, joinsFast_sound h.1.2, h.2⟩

end MartonPFR.BinaryRows

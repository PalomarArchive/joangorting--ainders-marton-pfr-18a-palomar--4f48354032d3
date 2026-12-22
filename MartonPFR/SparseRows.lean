module

public import MartonPFR.Reflection


@[expose] public section

namespace MartonPFR.Certificate

abbrev SparseRow := List (Nat × Int)

abbrev Cell := Nat × Nat × Int

def cells (k : Nat) : List SparseRow → List Cell
  | [] => []
  | r :: rs => (r.map (fun p => (k,p.1,p.2))) ++ cells (k+1) rs

def swapCell (p : Cell) : Cell := (p.2.1,p.1,p.2.2)

def cellAt (i j : Nat) (p : Cell) : Int :=
  if p.1 = i ∧ p.2.1 = j then p.2.2 else 0

theorem cells_value (k i j : Nat) (rs : List SparseRow) :
    ((cells k rs).map (cellAt i j)).sum =
      if k ≤ i then coefficient j (rs[i-k]?.getD []) else 0 := by
  induction rs generalizing k with
  | nil => simp [cells, coefficient]
  | cons r rs ih =>
    simp only [cells, List.map_append, List.sum_append, List.map_map, ih]
    by_cases h : k = i
    · subst k
      simp [cellAt, coefficient, Function.comp_def]
    · have off (p : Nat × Int) : cellAt i j (k,p.1,p.2) = 0 := by simp [cellAt,h]
      simp [Function.comp_def,off]
      by_cases hl : k < i
      · have idx : i-k = (i-(k+1))+1 := by omega
        simp [hl.le, show k+1 ≤ i by omega, idx, List.getElem?_cons_succ]
      · simp [show ¬ k ≤ i by omega, show ¬ k+1 ≤ i by omega]

def radix : Nat → List Cell → List Cell
  | 0, xs => xs
  | d+1, xs =>
    let high := fun (e : Cell) => e.1.testBit d
    radix d (xs.filter (fun e => ! high e)) ++ radix d (xs.filter high)

theorem radix_perm (d : Nat) (xs : List Cell) : (radix d xs).Perm xs := by
  induction d generalizing xs with
  | zero => exact List.Perm.refl _
  | succ d ih =>
    let lo := fun (e : Cell) => ! e.1.testBit d
    have H := List.filter_append_perm lo xs
    simpa only [radix,lo,Bool.not_not] using ((ih _).append (ih _)).trans H

/-- Compare the two sparse incidence lists in column order. Sorting preserves
multiplicity, so repeated indices and signed coefficients retain their meaning. -/
def isTranspose (cols rows : Array SparseRow) : Bool :=
  let entries := (cells 0 rows.toList).map swapCell
  cells 0 cols.toList == radix (cols.size.log2+1) entries

theorem isTranspose_coeff {cols rows : Array SparseRow} (h : isTranspose cols rows = true)
    (i : Fin rows.size) (j : Fin cols.size) : coefficient i cols[j] = coefficient j rows[i] := by
  let entries := (cells 0 rows.toList).map swapCell
  have he : cells 0 cols.toList = radix (cols.size.log2+1) entries := beq_iff_eq.mp h
  have perm : (cells 0 cols.toList).Perm entries := he ▸ radix_perm _ entries
  have hs := (perm.map (cellAt j i)).sum_eq
  have flip (p : Cell) : cellAt j i (swapCell p) = cellAt i j p := by
    simp [cellAt,swapCell,and_comm]
  change ((cells 0 cols.toList).map (cellAt j i)).sum =
    (((cells 0 rows.toList).map swapCell).map (cellAt j i)).sum at hs
  simp only [List.map_map, Function.comp_def, flip, cells_value, Nat.zero_le, ite_true,
    Nat.sub_zero, Array.getElem?_toList, Array.getElem?_eq_getElem i.isLt,
    Array.getElem?_eq_getElem j.isLt, Option.getD_some] at hs
  simpa using hs

/-- Evaluate a signed list. Repeated column indices contribute separately. -/
noncomputable def sparseValue (r : SparseRow) (x : Nat → ℝ) : ℝ :=
  (r.map (fun p => (p.2 : ℝ) * x p.1)).sum

noncomputable def padded {n : Nat} (x : Fin n → ℝ) (j : Nat) : ℝ :=
  if h : j < n then x ⟨j,h⟩ else 0

theorem sparseValue_padded (r : SparseRow) {n : Nat} (x : Fin n → ℝ) :
    sparseValue r (padded x) = ∑ j : Fin n, (coefficient j r : ℝ) * x j := by
  induction r with
  | nil => simp [sparseValue, coefficient]
  | cons p r ih =>
    obtain ⟨k,a⟩ := p
    have step (j : Fin n) : coefficient j ((k,a)::r) =
        (if k = j.val then a else 0) + coefficient j r := by simp [coefficient]
    have single : ∑ j : Fin n, (if k = j.val then (a:ℝ) else 0) * x j = a * padded x k := by
      by_cases h : k < n
      · have ht (j : Fin n) : k = j.val ↔ j = ⟨k,h⟩ := ⟨fun e => Fin.ext e.symm, fun e => (congrArg Fin.val e).symm⟩
        simp [ht,ite_mul,padded,h]
      · have ht (j : Fin n) : k ≠ j.val := fun e => h (e ▸ j.isLt)
        simp [ht,padded,h]
    change (a : ℝ) * padded x k + sparseValue r (padded x) = _
    simp only [step,Int.cast_add,Int.cast_ite,Int.cast_zero,add_mul,Finset.sum_add_distrib,single,ih]

theorem evaluate_sparse {cols rows : Array SparseRow} (h : isTranspose cols rows = true)
    (x : Fin cols.size → ℝ) (i : Fin rows.size) :
    evaluate cols x i = sparseValue rows[i] (padded x) := by
  rw [sparseValue_padded]
  unfold evaluate
  simp_rw [isTranspose_coeff h i]

end MartonPFR.Certificate

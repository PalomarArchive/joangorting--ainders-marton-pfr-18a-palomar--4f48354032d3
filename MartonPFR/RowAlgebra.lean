module

public import MartonPFR.SparseRows


@[expose] public section

namespace MartonPFR.Certificate

def scaledRow (k : Int) (r : SparseRow) : SparseRow := r.map fun p => (p.1,k*p.2)

theorem sparseValue_scale (k : Int) (r : SparseRow) (x : Nat → ℝ) :
    sparseValue (scaledRow k r) x = k * sparseValue r x := by
  induction r with
  | nil => simp [scaledRow,sparseValue]
  | cons p r ih =>
    change ((k*p.2 : Int) : ℝ) * x p.1 + sparseValue (scaledRow k r) x =
      k * (p.2 * x p.1 + sparseValue r x)
    rw [ih,Int.cast_mul,mul_add,mul_assoc]

theorem sparseValue_append (a b : SparseRow) (x : Nat → ℝ) :
    sparseValue (a++b) x = sparseValue a x + sparseValue b x := by
  simp [sparseValue]

theorem sparseValue_sum (r : SparseRow) (x : Nat → ℝ) (s : Finset Nat)
    (h : ∀ p ∈ r, p.1 ∈ s) :
    sparseValue r x = ∑ j ∈ s, (coefficient j r : ℝ)*x j := by
  induction r with
  | nil => simp [sparseValue,coefficient]
  | cons p r ih =>
    have step (j : Nat) : coefficient j (p::r) =
        (if p.1 = j then p.2 else 0) + coefficient j r := by simp [coefficient]
    have H := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    change (p.2 : ℝ) * x p.1 + sparseValue r x = _
    simp only [step,Int.cast_add,Int.cast_ite,Int.cast_zero,add_mul,Finset.sum_add_distrib,ite_mul,
      zero_mul,Finset.sum_ite_eq,h p (by simp),ite_true,H]

def sameRow (a b : SparseRow) : Bool :=
  (a ++ b).all fun p => coefficient p.1 a == coefficient p.1 b

theorem sameRow_value {a b : SparseRow} (h : sameRow a b = true) (x : Nat → ℝ) :
    sparseValue a x = sparseValue b x := by
  let s := ((a++b).map Prod.fst).toFinset
  have inside {p : Nat × Int} (hp : p ∈ a++b) : p.1 ∈ s :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hp)
  rw [sparseValue_sum a x s (fun p hp => inside (List.mem_append_left _ hp)),
    sparseValue_sum b x s (fun p hp => inside (List.mem_append_right _ hp))]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  rw [beq_iff_eq.mp (List.all_eq_true.mp h p hp)]

/-- Scaling by a positive integer clears the denominator of a primitive matrix row. -/
theorem row_nonnegative_of_match {actual raw : SparseRow} {k : Nat} (hk : 0 < k)
    (hm : sameRow (scaledRow k actual) raw = true) (x : Nat → ℝ)
    (hr : 0 ≤ sparseValue raw x) : 0 ≤ sparseValue actual x := by
  rw [← sameRow_value hm x, sparseValue_scale] at hr
  exact nonneg_of_mul_nonneg_right hr (by exact_mod_cast hk)

end MartonPFR.Certificate

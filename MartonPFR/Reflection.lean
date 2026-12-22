module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum


@[expose] public section

namespace MartonPFR.Certificate

abbrev Column := List (Nat × Int)

/-- Row zero is the negated conclusion. The remaining rows are premises. -/
def balance (w : Array Nat) (col : Column) : Int :=
  (col.map fun (i, a) => a * (w[i]?.getD 0 : Int)).sum

def coefficient (i : Nat) (col : Column) : Int :=
  (col.map fun (k, a) => if k = i then a else 0).sum

theorem balance_as_sum (w : Array Nat) (col : Column) :
    balance w col = ∑ i ∈ Finset.range w.size,
      coefficient i col * (w[i]?.getD 0 : Int) := by
  induction col with
  | nil => simp [balance, coefficient]
  | cons p xs ih =>
    obtain ⟨k, a⟩ := p
    have single : ∑ i ∈ Finset.range w.size, (if k = i then a else 0) *
        (w[i]?.getD 0 : Int) = a * (w[k]?.getD 0 : Int) := by
      by_cases hk : k < w.size
      · simp [ite_mul, Finset.sum_ite_eq, hk]
      · simp [ite_mul, Finset.sum_ite_eq, hk]
    simpa [balance, coefficient, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) single.symm ih

/-- Each column is a variable, with its coefficients in the listed inequalities. -/
noncomputable def evaluate (cols : Array Column) (x : Fin cols.size → ℝ) (i : Nat) : ℝ :=
  ∑ j : Fin cols.size, (coefficient i cols[j] : ℝ) * x j

theorem sound (w : Array Nat) (cols : Array Column)
    (checked : ∀ j : Fin cols.size, balance w cols[j] = 0)
    (wpos : 0 < w[0]?.getD 0)
    (x : Fin cols.size → ℝ)
    (premises : ∀ i, 0 < i → i < w.size → 0 ≤ evaluate cols x i) :
    evaluate cols x 0 ≤ 0 := by
  classical
  have total : ∑ i ∈ Finset.range w.size,
      (w[i]?.getD 0 : ℝ) * evaluate cols x i = 0 := by
    simp only [evaluate, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hb := congrArg (Int.cast (R := ℝ)) ((balance_as_sum w cols[j]).symm.trans (checked j))
    push_cast at hb
    calc
      _ = ∑ i ∈ Finset.range w.size,
          ((coefficient i cols[j] : ℝ) * (w[i]?.getD 0 : ℝ)) * x j := by
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl
      _ = _ := by rw [← Finset.sum_mul, hb, zero_mul]
  have hz : 0 ∈ Finset.range w.size := by
    by_contra h
    simp only [Finset.mem_range, not_lt, Nat.le_zero] at h
    have h' : w[0]? = none := Array.getElem?_eq_none (by omega)
    simp [h'] at wpos
  have hrest : 0 ≤ ∑ i ∈ (Finset.range w.size).erase 0,
      (w[i]?.getD 0 : ℝ) * evaluate cols x i := by
    apply Finset.sum_nonneg
    intro i hi
    have h := Finset.mem_erase.mp hi
    exact mul_nonneg (Nat.cast_nonneg _) (premises i (Nat.pos_of_ne_zero h.1)
      (Finset.mem_range.mp h.2))
  rw [← Finset.add_sum_erase _ _ hz] at total
  have hn : ((w[0]?.getD 0 : Nat) : ℝ) * evaluate cols x 0 ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hn (by exact_mod_cast wpos)

end MartonPFR.Certificate

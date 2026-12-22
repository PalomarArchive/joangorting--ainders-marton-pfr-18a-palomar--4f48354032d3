module

public import MartonPFR.KLCatalog


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.Certificate

structure KLStage where
  map : Array Nat
  points : Array KLCurvePoint
  cap : KLCap
  result : KLCap
  calls : Array KLCall

def KLStage.valid (s : KLStage) (lib : Array KLSource) (rows : Array SparseRow) (width : Nat) : Prop :=
  s.map.size = width ∧ 0 < rows.size ∧ 0 < s.cap.den ∧ 0 < s.result.den ∧
  (∀ j : Fin s.points.size, 0 < s.points[j].den) ∧
  ((rows[0]?.getD []).all (fun p => p.1 < width)) = true ∧
  sameRow (mappedRow s.map (rows[0]?.getD [])) [(0,s.result.den),(1,-(s.result.num:Int))] = true ∧
  ∀ i : Fin rows.size, i.val ≠ 0 →
    (s.calls[i.val]?.getD default).check lib s.points s.cap s.map rows[i] = true

instance KLStage.decidableValid (s : KLStage) (lib : Array KLSource) (rows : Array SparseRow) (width : Nat) :
    Decidable (s.valid lib rows width) := by unfold KLStage.valid; infer_instance

abbrev CurveLicensed {G : Type} [Fintype G] [AddCommGroup G] (P : StdSimplex ℝ G) (points : Array KLCurvePoint) :=
  ∀ j : Fin points.size, KLCyclicLicense P (points[j].a/(points[j].den:ℝ)) (points[j].b/(points[j].den:ℝ))

theorem KLStage.optimum {cols rows : Array SparseRow} {weights : Array Nat}
    (ht : isTranspose cols rows = true) (hs : rows.size = weights.size)
    (matrix : ∀ (x : Fin cols.size → ℝ), (∀ i, 0 < i → i < weights.size → 0 ≤ evaluate cols x i) →
      evaluate cols x 0 ≤ 0)
    (s : KLStage) (lib : Array KLSource) (table : Array KLCoordinate)
    (obj : table[0]? = some .objective) (dist : table[1]? = some .distance)
    (libOK : ∀ j : Fin lib.size, lib[j].check table = true) (hv : s.valid lib rows cols.size)
    {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) (cap : UniversalKL s.cap.value) (curve : CurveLicensed P s.points) :
    MartonPFR.optimum P ≤ s.result.value * ruzsaDistance P P := by
  obtain ⟨hm,hz,hc,hd,hp,hb,h0,hrows⟩ := hv
  let val := EntropyView.meaning table P
  let x := fun j : Fin cols.size => val (s.map[j.val]?.getD 0)
  have he (k : ℕ) : padded (fun j : Fin s.map.size => val (s.map[j])) k = padded x k := by
    by_cases h : k < s.map.size
    · simp [padded,h,x,hm ▸ h]
    · simp [padded,h,hm ▸ h]
  have result := matrix x (fun i hi hsize => by
    let j : Fin rows.size := ⟨i,hs ▸ hsize⟩
    have H := (s.calls[i]?.getD default).holds lib table s.map s.points s.cap rows[j]
      (hrows j hi.ne') libOK hp hc P cap curve
    rw [evaluate_sparse ht x j]
    change 0 ≤ sparseValue rows[j] (padded (fun j : Fin s.map.size => val (s.map[j]))) at H
    simpa only [funext he] using H)
  let zero : Fin rows.size := ⟨0,hz⟩
  rw [evaluate_sparse ht x zero] at result
  simp only [Array.getElem?_eq_getElem hz,Option.getD_some] at h0 hb
  have E := sameRow_value h0 val
  rw [mappedRow_value] at E
  have M : sparseValue rows[0] (padded x) = sparseValue rows[0] (fun i => val (s.map[i]?.getD 0)) := by
    unfold sparseValue
    congr 1
    apply List.map_congr_left
    intro p h
    have lt : p.1 < cols.size := of_decide_eq_true (List.all_eq_true.mp hb p h)
    simp [padded,x,lt]
  change sparseValue rows[0] (padded x) ≤ 0 at result
  rw [M,E] at result
  simp [sparseValue,val,EntropyView.meaning,obj,dist,KLCoordinate.value] at result
  have denpos : 0 < (s.result.den : ℝ) := by exact_mod_cast hd
  rw [KLCap.value,div_mul_eq_mul_div,le_div_iff₀ denpos]
  linarith

end MartonPFR.Certificate

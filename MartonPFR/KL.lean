module

public import MartonPFR.Ruzsa


@[expose] public section

open Convexity
open scoped Pointwise

namespace MartonPFR

noncomputable section

variable {α : Type*} [Fintype α]

def supportedBy (P Q : StdSimplex ℝ α) : Prop :=
  ∀ x, 0 < P.weights x → 0 < Q.weights x

/-- Finite part of relative entropy, used when the reference is positive on the support. -/
def klSum (P Q : StdSimplex ℝ α) : ℝ :=
  ∑ x, P.weights x * (Real.log (P.weights x) - Real.log (Q.weights x))

/-- The value is infinite if the second law vanishes on an atom of the first law. -/
def relativeEntropy (P Q : StdSimplex ℝ α) : WithTop ℝ := by
  classical
  exact if supportedBy P Q then ↑(klSum P Q) else ⊤

theorem gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p - q ≤ p * (Real.log p - Real.log q) := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, hq]
  · have H := Real.log_le_sub_one_of_pos (div_pos (h hp) hp)
    rw [Real.log_div (h hp).ne' hp.ne'] at H
    have H' := mul_le_mul_of_nonneg_right H hp.le
    simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at H'
    linarith

theorem klSum_nonneg {P Q : StdSimplex ℝ α} (h : supportedBy P Q) : 0 ≤ klSum P Q := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => gibbs_term (P.weights_nonneg x)
    (Q.weights_nonneg x) (h x))
  simpa [klSum, Finset.sum_sub_distrib] using H

theorem relativeEntropy_nonneg (P Q : StdSimplex ℝ α) : 0 ≤ relativeEntropy P Q := by
  classical
  by_cases h : supportedBy P Q
  · simpa [relativeEntropy, h] using klSum_nonneg h
  · simp [relativeEntropy, h]

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem cosetMass_sum (P : StdSimplex ℝ G) (V : AddSubgroup G) (t : G) :
    cosetMass P V t = ∑ z ∈ points V, P.weights (z + t) := by
  classical
  unfold cosetMass
  rw [Finset.sum_filter]
  rw [← Equiv.sum_comp (Equiv.addRight t)]
  simp [← mem_points]

theorem cosetMass_convolve (P T : StdSimplex ℝ G) (V : AddSubgroup G) :
    cosetMass (convolve P T) V 0 = ∑ y, T.weights y * cosetMass P V (-y) := by
  rw [convolve_comm, cosetMass_sum]
  simp only [add_zero, convolve, lawOfWeights_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum, cosetMass_sum]
  simp [sub_eq_add_neg]

def subgroupLaw (V : AddSubgroup G) : StdSimplex ℝ G := by
  classical
  exact uniform (points V) ⟨0, mem_points.mpr V.zero_mem⟩

@[simp] theorem subgroupLaw_weight (V : AddSubgroup G) (x : G) [Decidable (x ∈ V)] :
    (subgroupLaw V).weights x = if x ∈ V then (Nat.card V : ℝ)⁻¹ else 0 := by
  classical
  change (if x ∈ points V then ((points V).card : ℝ)⁻¹ else 0) = _
  rw [card_points]
  split_ifs with h h h <;> simp_all

/-- Every law on the subgroup pays at least the logarithmic loss of its reference mass
there. Here the input law is uniform on the subgroup. -/
theorem uniform_kl_lower (V : AddSubgroup G) (Q : StdSimplex ℝ G)
    (h : supportedBy (subgroupLaw V) Q) :
    -Real.log (cosetMass Q V 0) ≤ klSum (subgroupLaw V) Q := by
  classical
  let U := subgroupLaw V
  let m := cosetMass Q V 0
  have cardpos : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  have zero_mem := mem_points.mpr V.zero_mem
  have hQzero : 0 < Q.weights 0 := h 0 (by simpa only [subgroupLaw_weight, ite_eq_left V.zero_mem, inv_pos] using cardpos)
  have hm : 0 < m := by
    change 0 < cosetMass Q V 0
    rw [cosetMass_sum]
    simp only [add_zero]
    exact hQzero.trans_le (Finset.single_le_sum (fun x _ => Q.weights_nonneg x) zero_mem)
  let restricted := lawOfWeights (fun x => if x ∈ V then Q.weights x / m else 0)
    (fun x => by split_ifs
                 · exact div_nonneg (Q.weights_nonneg x) hm.le
                 · exact le_rfl)
    (by
      simp only [← mem_points (H := V), Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
      have hsum : ∑ x ∈ points V, Q.weights x = m := by simp [m, cosetMass_sum]
      rw [hsum, div_self hm.ne'])
  have hrest : supportedBy U restricted := by
    intro x hpos
    have hx : x ∈ V := by by_contra hn; simp [U, hn] at hpos
    simpa [restricted, hx] using div_pos (h x hpos) hm
  have hterm (x : G) :
      U.weights x * (Real.log (U.weights x) - Real.log (restricted.weights x)) =
      U.weights x * (Real.log (U.weights x) - Real.log (Q.weights x)) + U.weights x * Real.log m := by
    by_cases hx : x ∈ V
    · have hp : 0 < Q.weights x := h x (by simpa only [subgroupLaw_weight, ite_eq_left hx, inv_pos] using cardpos)
      simp only [restricted, lawOfWeights_apply, ite_eq_left hx, Real.log_div hp.ne' hm.ne']
      ring
    · simp [U, hx]
  have h0 := klSum_nonneg hrest
  unfold klSum at h0
  simp_rw [hterm] at h0
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, U.total_of_fintype, one_mul] at h0
  change -Real.log m ≤ klSum U Q
  unfold klSum
  linarith

/-- The uniform law on a translated subgroup smooths the reference to a constant
on the subgroup. -/
theorem smoothed_on_subgroup (P : StdSimplex ℝ G) (V : AddSubgroup G) (t z : G)
    (hz : z ∈ V) :
    (convolve P (reindex (subgroupLaw V)
       (Equiv.addRight t))).weights z = cosetMass P V t / Nat.card V := by
  classical
  simp only [convolve, lawOfWeights_apply, reindex, subgroupLaw_weight, Equiv.coe_addRight, cosetMass, Finset.sum_filter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  have hx : z - x + t ∈ V ↔ x - t ∈ V := by
    rw [show z - x + t = z - (x - t) by abel]
    constructor
    · intro H
      simpa using V.sub_mem hz H
    · exact V.sub_mem hz
  by_cases h : x - t ∈ V <;> simp [hx, h, div_eq_mul_inv]

/-- For every subgroup the best convolutional approximation to its uniform law
has relative entropy minus the log of the largest coset mass of the reference. -/
theorem kl_subgroup_projection (P : StdSimplex ℝ G) (V : AddSubgroup G) :
    ∃ t : G, 0 < cosetMass P V t ∧ (∀ s, cosetMass P V s ≤ cosetMass P V t) ∧
      IsLeast (Set.range (fun T => relativeEntropy (subgroupLaw V) (convolve P T)))
        ((-Real.log (cosetMass P V t) : ℝ) : WithTop ℝ) := by
  classical
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (cosetMass P V) Finset.univ_nonempty
  have hmax (s : G) := ht s (Finset.mem_univ _)
  have hsome : ∃ x, 0 < P.weights x := by
    by_contra! h
    have hz (x : G) := le_antisymm (h x) (P.weights_nonneg x)
    simpa [hz] using P.total_of_fintype
  obtain ⟨x, hx⟩ := hsome
  have hm : 0 < cosetMass P V t := by
    apply lt_of_lt_of_le _ (hmax x)
    rw [cosetMass_sum]
    apply lt_of_lt_of_le hx
    simpa only [zero_add] using (Finset.single_le_sum
      (f := fun z => P.weights (z+x)) (fun z _ => P.weights_nonneg (z+x)) (mem_points.mpr V.zero_mem))
  refine ⟨t, hm, hmax, ?_, ?_⟩
  · let T := reindex (subgroupLaw V) (Equiv.addRight t)
    have hc : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
    have hs (z : G) (hz : z ∈ V) := smoothed_on_subgroup P V t z hz
    have hpos : supportedBy (subgroupLaw V) (convolve P T) := by
      intro z h
      by_cases hz : z ∈ V
      · exact (hs z hz).symm ▸ div_pos hm hc
      · simp [hz] at h
    refine ⟨T, ?_⟩
    change relativeEntropy (subgroupLaw V) (convolve P T) = _
    simp only [relativeEntropy, ite_eq_left hpos]
    apply congrArg (fun r : ℝ => (r : WithTop ℝ))
    unfold klSum
    have ht' (z : G) :
        (subgroupLaw V).weights z * (Real.log ((subgroupLaw V).weights z) -
          Real.log ((convolve P T).weights z)) =
          (subgroupLaw V).weights z * (-Real.log (cosetMass P V t)) := by
      by_cases hz : z ∈ V
      · rw [show (convolve P T).weights z = _ from hs z hz]
        simp only [subgroupLaw_weight, ite_eq_left hz, Real.log_inv, Real.log_div hm.ne' hc.ne']
        ring
      · simp [hz]
    simp_rw [ht']
    rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
  · rintro _ ⟨T, rfl⟩
    by_cases h : supportedBy (subgroupLaw V) (convolve P T)
    · change ((_ : ℝ) : WithTop ℝ) ≤ relativeEntropy (subgroupLaw V) (convolve P T)
      simp only [relativeEntropy, ite_eq_left h, WithTop.coe_le_coe]
      have hp : 0 < cosetMass (convolve P T) V 0 := by
        rw [cosetMass_sum]
        simp only [add_zero]
        have h0 := h 0 (by simp [V.zero_mem, Fintype.card_pos])
        exact h0.trans_le (Finset.single_le_sum (fun z _ => (convolve P T).weights_nonneg z)
          (mem_points.mpr V.zero_mem))
      apply le_trans _ (uniform_kl_lower V _ h)
      apply neg_le_neg
      apply Real.log_le_log hp
      rw [cosetMass_convolve]
      calc
        _ ≤ ∑ y, T.weights y * cosetMass P V t := Finset.sum_le_sum
          (fun y _ => mul_le_mul_of_nonneg_left (hmax (-y)) (T.weights_nonneg y))
        _ = _ := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
    · simp [relativeEntropy, h]

end
end MartonPFR

module

public import MartonPFR.KLProduct
public import MartonPFR.Observations


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G N : Type*} [Fintype G] [AddCommGroup G] [Fintype N] [AddCommGroup N]

theorem cosetMass_convolve_at (P T : StdSimplex ℝ G) (V : AddSubgroup G) (t : G) :
    cosetMass (convolve P T) V t = ∑ y, T.weights y * cosetMass P V (t-y) := by
  rw [convolve_comm, cosetMass_sum]
  simp only [convolve, lawOfWeights_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum, cosetMass_sum]
  simp_rw [add_sub_assoc]

theorem cosetMass_convolve_le (P T : StdSimplex ℝ G) (V : AddSubgroup G) (t : G) :
    cosetMass (convolve P T) V t ≤ cosetPeak P V := by
  rw [cosetMass_convolve_at]
  calc
    _ ≤ ∑ y, T.weights y * cosetPeak P V := Finset.sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (mass_le_peak P V (t-y)) (T.weights_nonneg y))
    _ = _ := by rw [← Finset.sum_mul, T.total_of_fintype, one_mul]

/-- Transfer a pointwise likelihood-ratio bound to every subgroup at once. -/
theorem optimum_of_domination (P T F : StdSimplex ℝ G) {c : ℝ} (hc : 0 < c)
    (dom : ∀ x, F.weights x ≤ c * (convolve P T).weights x) :
    optimum P ≤ optimum F + 2 * Real.log c + entropy F - entropy P := by
  obtain ⟨V,hV⟩ := optimum_attained F
  obtain ⟨t,ht⟩ := peak_attained F V
  have H : cosetPeak F V ≤ c * cosetPeak P V := by
    calc
      _ = cosetMass F V t := ht.symm
      _ ≤ c * cosetMass (convolve P T) V t := by
        rw [cosetMass_sum, cosetMass_sum, Finset.mul_sum]
        exact Finset.sum_le_sum (fun z _ => dom (z+t))
      _ ≤ _ := mul_le_mul_of_nonneg_left (cosetMass_convolve_le _ _ _ _) hc.le
  have hlog := Real.log_le_log (peak_pos F V) H
  rw [Real.log_mul hc.ne' (peak_pos P V).ne'] at hlog
  apply (optimum_le P V).trans
  rw [← hV]
  unfold subgroupCost
  linarith

theorem reindex_map_equiv {α β : Type*} [Fintype α] [Fintype β] (P : StdSimplex ℝ α) (e : α ≃ β) :
    P.map e = reindex P e.symm := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [reindex, Finsupp.mapDomain_apply_of_injective e.injective]

theorem transported_mass (P : StdSimplex ℝ G) (e : G ≃+ N) (V : AddSubgroup G) (t : G) :
    cosetMass (P.map e) (V.map e.toAddMonoidHom) (e t) = cosetMass P V t := by
  rw [cosetMass, cosetMass, Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  have mem : e x - e t ∈ V.map e.toAddMonoidHom ↔ x-t ∈ V := by
    rw [← e.map_sub]
    constructor
    · rintro ⟨z,hz,he⟩
      exact e.injective he ▸ hz
    · intro hz
      exact ⟨_,hz,rfl⟩
  change (if e x - e t ∈ _ then (P.map (⇑e)).weights (e x) else 0) = _
  by_cases hx : x-t ∈ V
  · rw [ite_eq_left (mem.mpr hx), ite_eq_left hx]
    exact Finsupp.mapDomain_apply_of_injective e.injective P.weights x
  · rw [ite_eq_right (fun h => hx (mem.mp h)), ite_eq_right hx]

theorem transported_peak (P : StdSimplex ℝ G) (e : G ≃+ N) (V : AddSubgroup G) :
    cosetPeak (P.map e) (V.map e.toAddMonoidHom) = cosetPeak P V := by
  obtain ⟨s,hs⟩ := peak_attained (P.map e) (V.map e.toAddMonoidHom)
  obtain ⟨t,ht⟩ := peak_attained P V
  obtain ⟨u,rfl⟩ := e.surjective s
  apply le_antisymm
  · rw [← hs, transported_mass]
    exact mass_le_peak _ _ _
  · rw [← ht, ← transported_mass P e V t]
    exact mass_le_peak _ _ _

theorem optimum_map_le (Q : StdSimplex ℝ G) (f : G ≃+ N) : optimum (Q.map f) ≤ optimum Q := by
  obtain ⟨H,h⟩ := optimum_attained Q
  apply (optimum_le _ (H.map f.toAddMonoidHom)).trans
  have hc : Nat.card (H.map f.toAddMonoidHom) = Nat.card H :=
    Nat.card_congr (H.equivMapOfInjective f.toAddMonoidHom f.injective).symm.toEquiv
  rw [← h]
  simp only [subgroupCost, hc, entropy_map_injective _ _ f.injective, transported_peak]
  exact le_rfl

theorem optimum_map_equiv (P : StdSimplex ℝ G) (e : G ≃+ N) : optimum (P.map e) = optimum P := by
  apply le_antisymm (optimum_map_le P e)
  have H := optimum_map_le (P.map e) e.symm
  rw [← StdSimplex.map_comp] at H
  simpa using H

end
end MartonPFR

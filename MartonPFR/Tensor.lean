module

public import MartonPFR.Convolution


@[expose] public section

open Convexity
open scoped Pointwise

namespace MartonPFR

noncomputable section

variable {G N : Type*} [Fintype G] [AddCommGroup G] [Fintype N] [AddCommGroup N]

def cosetPeak (P : StdSimplex ℝ G) (V : AddSubgroup G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (cosetMass P V)

theorem mass_le_peak (P : StdSimplex ℝ G) (V : AddSubgroup G) (t : G) :
    cosetMass P V t ≤ cosetPeak P V := Finset.le_sup' _ (Finset.mem_univ _)

theorem peak_attained (P : StdSimplex ℝ G) (V : AddSubgroup G) :
    ∃ t, cosetMass P V t = cosetPeak P V := by
  obtain ⟨t, _, hm, _⟩ := kl_subgroup_projection P V
  exact ⟨t, le_antisymm (mass_le_peak _ _ _) (Finset.sup'_le _ _ (fun x _ => hm x))⟩

theorem peak_pos (P : StdSimplex ℝ G) (V : AddSubgroup G) : 0 < cosetPeak P V := by
  obtain ⟨t, h, _, _⟩ := kl_subgroup_projection P V
  exact h.trans_le (mass_le_peak _ _ _)

def subgroupCost (P : StdSimplex ℝ G) (V : AddSubgroup G) : ℝ :=
  Real.log (Nat.card V) - entropy P - 2 * Real.log (cosetPeak P V)

def optimum (P : StdSimplex ℝ G) : ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty (subgroupCost P)

theorem optimum_le (P : StdSimplex ℝ G) (V : AddSubgroup G) :
    optimum P ≤ subgroupCost P V := by
  classical
  exact Finset.inf'_le _ (Finset.mem_univ _)

theorem optimum_attained (P : StdSimplex ℝ G) : ∃ V, subgroupCost P V = optimum P := by
  classical
  obtain ⟨V, _, hV⟩ := Finset.exists_min_image (Finset.univ : Finset (AddSubgroup G))
    (subgroupCost P) Finset.univ_nonempty
  exact ⟨V, le_antisymm (Finset.le_inf' _ _ (fun i hi => hV i hi)) (optimum_le _ _)⟩

theorem klBound_iff_optimum (c : ℝ) :
    KLSubgroupBound G c ↔ ∀ P : StdSimplex ℝ G, optimum P ≤ c * ruzsaDistance P P := by
  constructor
  · intro h P
    obtain ⟨V, t, hp, hs⟩ := h P
    apply (optimum_le P V).trans
    unfold subgroupCost
    linarith [Real.log_le_log hp (mass_le_peak P V t)]
  · intro h P
    obtain ⟨V, hV⟩ := optimum_attained P
    obtain ⟨t, ht⟩ := peak_attained P V
    refine ⟨V, t, ht.symm ▸ peak_pos P V, ?_⟩
    rw [ht]
    exact hV.trans_le (h P)

/-- Projection on the first coordinate and the vertical subgroup of a subgroup of a product. -/
def horizontal (H : AddSubgroup (G × N)) : AddSubgroup G :=
  H.map (AddMonoidHom.fst G N)

def vertical (H : AddSubgroup (G × N)) : AddSubgroup N :=
  H.comap (AddMonoidHom.inr G N)

omit [Fintype G] [Fintype N] in
theorem horizontal_iff (H : AddSubgroup (G × N)) (x : G) :
    x ∈ horizontal H ↔ ∃ y : N, (x,y) ∈ H := by
  constructor
  · rintro ⟨⟨u,v⟩, h, rfl⟩
    exact ⟨v,h⟩
  · rintro ⟨y,h⟩
    exact ⟨(x,y), h,rfl⟩

omit [Fintype G] [Fintype N] in
theorem vertical_iff (H : AddSubgroup (G × N)) {x : G} {y z : N} (h : (x,y) ∈ H) :
    (x,z) ∈ H ↔ z - y ∈ vertical H := by
  change (x,z) ∈ H ↔ ((0:G),z-y) ∈ H
  constructor
  · intro hz
    simpa using H.sub_mem hz h
  · intro hz
    simpa using H.add_mem hz h

theorem card_horizontal_vertical (H : AddSubgroup (G × N)) :
    Nat.card H = Nat.card (horizontal H) * Nat.card (vertical H) := by
  classical
  have slice (x : G) :
      (∑ y : N, if (x,y) ∈ H then 1 else 0 : ℕ) =
        if x ∈ horizontal H then Nat.card (vertical H) else 0 := by
    by_cases h : x ∈ horizontal H
    · obtain ⟨y, hy⟩ := (horizontal_iff _ _).mp h
      rw [ite_eq_left h]
      simp_rw [vertical_iff H hy]
      calc
        _ = ∑ u : N, if u ∈ vertical H then (1:ℕ) else 0 :=
          Equiv.sum_comp (Equiv.subRight y) (fun u => if u ∈ vertical H then (1:ℕ) else 0)
        _ = _ := by
          have hset : Finset.univ.filter (fun y => y ∈ vertical H) = points (vertical H) := by ext; simp
          simp [hset]
    · have hnone (y : N) : (x,y) ∉ H := fun hy => h ((horizontal_iff _ _).mpr ⟨y,hy⟩)
      simp [hnone,h]
  have key (S : Finset (G × N)) : ∑ z : G × N, (if z ∈ S then 1 else 0 : ℕ) = S.card := by simp
  rw [← card_points H, ← key, Fintype.sum_prod_type]
  simp_rw [mem_points, slice]
  have hset : Finset.univ.filter (fun x => x ∈ horizontal H) = points (horizontal H) := by ext; simp
  simp [← Finset.sum_filter, hset]

theorem cosetMass_independent_le (P : StdSimplex ℝ G) (Q : StdSimplex ℝ N)
    (H : AddSubgroup (G × N)) (t : G × N) :
    cosetMass (independent P Q) H t ≤
      cosetMass P (horizontal H) t.1 * cosetPeak Q (vertical H) := by
  classical
  obtain ⟨u,v⟩ := t
  simp only [cosetMass, Finset.sum_filter, independent, lawOfWeights_apply, Fintype.sum_prod_type,
    Prod.mk_sub_mk, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x-u ∈ horizontal H
  · obtain ⟨y,hy⟩ := (horizontal_iff _ _).mp hx
    have Hs (z : N) : (x-u,z-v) ∈ H ↔ z-(v+y) ∈ vertical H := by
      rw [vertical_iff H hy, sub_add_eq_sub_sub]
    simp_rw [Hs]
    rw [ite_eq_left hx]
    have he : (∑ z, if z - (v+y) ∈ vertical H then P.weights x * Q.weights z else 0) =
        P.weights x * cosetMass Q (vertical H) (v+y) := by
      simp only [cosetMass, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [he]
    exact mul_le_mul_of_nonneg_left (mass_le_peak _ _ _) (P.weights_nonneg _)
  · have hn (z : N) : (x-u,z-v) ∉ H := fun h => hx ((horizontal_iff _ _).mpr ⟨_,h⟩)
    simp [hn,hx]

theorem points_prod (V : AddSubgroup G) (W : AddSubgroup N) :
    points (V.prod W) = (points V) ×ˢ (points W) := by
  ext ⟨x,y⟩
  simp only [mem_points, Finset.mem_product]
  rfl

theorem product_mass (P : StdSimplex ℝ G) (Q : StdSimplex ℝ N)
    (V : AddSubgroup G) (W : AddSubgroup N) (t : G × N) :
    cosetMass (independent P Q) (V.prod W) t = cosetMass P V t.1 * cosetMass Q W t.2 := by
  rw [cosetMass_sum, cosetMass_sum, cosetMass_sum, points_prod, Finset.sum_product]
  simp [independent, ← Finset.mul_sum, ← Finset.sum_mul]

theorem peak_product_subgroup (P : StdSimplex ℝ G) (Q : StdSimplex ℝ N)
    (V : AddSubgroup G) (W : AddSubgroup N) :
    cosetPeak (independent P Q) (V.prod W) = cosetPeak P V * cosetPeak Q W := by
  obtain ⟨t, h⟩ := peak_attained (independent P Q) (V.prod W)
  obtain ⟨u, hu⟩ := peak_attained P V
  obtain ⟨v, hv⟩ := peak_attained Q W
  apply le_antisymm
  · rw [← h, product_mass]
    exact mul_le_mul (mass_le_peak _ _ _) (mass_le_peak _ _ _)
      (by rw [cosetMass_sum]; exact Finset.sum_nonneg fun _ _ => Q.weights_nonneg _)
      (peak_pos P V).le
  · rw [← hu, ← hv, ← product_mass P Q V W (u,v)]
    exact mass_le_peak _ _ _

theorem optimum_independent (P : StdSimplex ℝ G) (Q : StdSimplex ℝ N) :
    optimum (independent P Q) = optimum P + optimum Q := by
  have posG (V : AddSubgroup G) : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  have posN (W : AddSubgroup N) : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
  apply le_antisymm
  · obtain ⟨V,hV⟩ := optimum_attained P
    obtain ⟨W,hW⟩ := optimum_attained Q
    apply (optimum_le _ (V.prod W)).trans
    have hc : Nat.card (V.prod W) = Nat.card V * Nat.card W := by
      rw [← card_points (V.prod W), points_prod, Finset.card_product, card_points, card_points]
    rw [← hV, ← hW]
    simp only [subgroupCost, hc, Nat.cast_mul, Real.log_mul (posG V).ne' (posN W).ne',
      entropy_independent, peak_product_subgroup, Real.log_mul (peak_pos P V).ne' (peak_pos Q W).ne']
    exact le_of_eq (by ring)
  · obtain ⟨H,hH⟩ := optimum_attained (independent P Q)
    obtain ⟨t, ht⟩ := peak_attained (independent P Q) H
    have hp := cosetMass_independent_le P Q H t
    rw [ht] at hp
    have hup := hp.trans (mul_le_mul_of_nonneg_right (mass_le_peak P (horizontal H) t.1)
      (peak_pos Q (vertical H)).le)
    have hlog := Real.log_le_log (peak_pos _ _) hup
    rw [Real.log_mul (peak_pos P _).ne' (peak_pos Q _).ne'] at hlog
    apply (add_le_add (optimum_le P (horizontal H)) (optimum_le Q (vertical H))).trans
    rw [← hH]
    simp only [subgroupCost, card_horizontal_vertical H, Nat.cast_mul, entropy_independent,
      Real.log_mul (posG _).ne' (posN _).ne']
    linarith

end
end MartonPFR

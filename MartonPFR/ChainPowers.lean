module

public import MartonPFR.ChainSubgroup
public import MartonPFR.EnsembleTransfer


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {ι G N : Type} [Fintype ι] [Fintype G] [AddCommGroup G] [Fintype N] [AddCommGroup N]

def pullCost (e : N ≃+ G) (τ : StdSimplex ℝ G → ℝ) (P : StdSimplex ℝ N) : ℝ := τ (P.map e)

theorem map_shift_equiv (e : N ≃+ G) (P : StdSimplex ℝ N) (t : N) :
    (translate P t).map e = translate (P.map e) (e t) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [translate_weight, ← e.map_sub, StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective e.injective]

theorem map_mixed_equiv (e : N ≃+ G) (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ N) :
    (mixture w F).map e = mixture w (fun i => (F i).map e) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [mixture, Finsupp.mapDomain_apply_of_injective e.injective]

theorem admissible_pullCost (e : N ≃+ G) {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) :
    Admissible (pullCost e τ) where
  shift := by intro F t; rw [pullCost, map_shift_equiv, h.shift]; rfl
  reveal := by
    intro I _ w F
    have H := h.reveal w (fun i => (F i).map e)
    rw [← map_mixed_equiv] at H
    simpa only [meanCost, pullCost, entropy_map_injective _ _ e.injective] using H

theorem map_subgroupLaw (e : N ≃+ G) (V : AddSubgroup N) :
    (subgroupLaw V).map e = subgroupLaw (V.map e.toAddMonoidHom) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  have hc : Nat.card (V.map e.toAddMonoidHom) = Nat.card V :=
    Nat.card_congr (V.equivMapOfInjective e.toAddMonoidHom e.injective).symm.toEquiv
  have hm : e x ∈ V.map e.toAddMonoidHom ↔ x ∈ V := by
    constructor
    · rintro ⟨z,hz,he⟩
      exact e.injective he ▸ hz
    · exact fun h => ⟨x,h,rfl⟩
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective e.injective]
  simp only [subgroupLaw_weight, hc, hm]

theorem minimumCost_pullCost (e : N ≃+ G) (τ : StdSimplex ℝ G → ℝ) :
    minimumCost (pullCost e τ) = minimumCost τ := by
  have H (V : AddSubgroup N) : pullCost e τ (subgroupLaw V) = τ (subgroupLaw (V.map e.toAddMonoidHom)) := by
    rw [pullCost, map_subgroupLaw]
  apply le_antisymm
  · obtain ⟨V,hV⟩ := minimumCost_attained τ
    apply (minimumCost_le _ (V.comap e.toAddMonoidHom)).trans
    rw [H, AddSubgroup.map_comap_eq_self_of_surjective e.surjective, hV]
  · obtain ⟨V,hV⟩ := minimumCost_attained (pullCost e τ)
    rw [← hV,H]
    exact minimumCost_le _ _

def chainPower (τ : StdSimplex ℝ G → ℝ) : (n : ℕ) → StdSimplex ℝ (Fin n → G) → ℝ
  | 0 => fun _ => 0
  | n+1 => pullCost (consAddEquiv n).symm (chainCost τ (chainPower τ n))

theorem admissible_chainPower {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) (n : ℕ) :
    Admissible (chainPower τ n) := by
  induction n with
  | zero =>
    constructor
    · intro; intros; rfl
    · intro I _ w F
      have H := entropy_mixture w F
      simp only [chainPower, meanCost, mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
      linarith
  | succ n ih => exact admissible_pullCost _ (admissible_chainCost h ih)

theorem minimumCost_chainPower {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) (n : ℕ) :
    minimumCost (chainPower τ n) = n * minimumCost τ := by
  induction n with
  | zero =>
    obtain ⟨V,hV⟩ := minimumCost_attained (chainPower τ 0)
    rw [← hV]
    simp [chainPower]
  | succ n ih =>
    rw [chainPower, minimumCost_pullCost, minimumCost_chainCost _ (admissible_chainPower h n), ih]
    push_cast
    ring

theorem chainPower_powerLaw (τ : StdSimplex ℝ G → ℝ) (P : StdSimplex ℝ G) (n : ℕ) :
    chainPower τ n (powerLaw n P) = n * τ P := by
  induction n with
  | zero => simp [chainPower]
  | succ n ih =>
    rw [chainPower, pullCost, powerLaw_succ]
    change chainCost τ (chainPower τ n) (((independent P (powerLaw n P)).map (consAddEquiv n)).map (consAddEquiv n).symm) = _
    rw [← StdSimplex.map_comp]
    simp only [AddEquiv.symm_comp_self, StdSimplex.map_id, chainCost_independent, ih]
    push_cast
    ring

/-- A diagonal inequality valid throughout the class extends to independently
drawn ensemble labels, even if the labels have arbitrary real probabilities. -/
theorem admissible_ensemble_transfer {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) {b : ℝ} (hb : 0 ≤ b)
    (license : ∀ n (σ : StdSimplex ℝ (Fin n → G) → ℝ), Admissible σ →
      ∀ Z, minimumCost σ ≤ 2 * σ Z + b * ruzsaDistance Z Z) :
    minimumCost τ ≤ 2 * meanCost τ w F + b * ensembleDistance w F := by
  apply slope_le (N := 0) (c := (2*b+1)*entropy w)
  intro n _
  let M := mixture w (fun i => powerLaw n (F i))
  have hs := admissible_chainPower h n
  have H := license n _ hs M
  rw [minimumCost_chainPower h] at H
  have hd := mul_le_mul_of_nonneg_left (distance_mixture_powers w F n) hb
  have ht := (abs_le.mp (hs.reveal w (fun i => powerLaw n (F i)))).1
  have hm (a : StdSimplex ℝ G → ℝ) : meanCost (chainPower a n) w (fun i => powerLaw n (F i)) =
      n * meanCost a w F := by
    simp only [meanCost, chainPower_powerLaw, mul_left_comm _ (n:ℝ), ← Finset.mul_sum]
  have he : meanCost entropy w (fun i => powerLaw n (F i)) = n * meanCost entropy w F := by
    simp only [meanCost, entropy_powerLaw, mul_left_comm _ (n:ℝ), ← Finset.mul_sum]
  rw [hm, he] at ht
  change -((entropy M - _)/2) ≤ _ - chainPower τ n M at ht
  have hu := (entropy_mixture_powers w F n).2
  change entropy M ≤ _ at hu
  change b * ruzsaDistance M M ≤ _ at hd
  linarith

end
end MartonPFR

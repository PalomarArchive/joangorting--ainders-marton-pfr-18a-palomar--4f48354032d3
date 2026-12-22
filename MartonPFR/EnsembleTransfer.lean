module

public import MartonPFR.KLTransfer
public import MartonPFR.Minimizer


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {ι J G N : Type} [Fintype ι] [Fintype J] [Fintype G] [AddCommGroup G]
  [Fintype N] [AddCommGroup N]

omit [AddCommGroup G] in
theorem supported_power {F Q : StdSimplex ℝ G} (h : supportedBy F Q) (n : ℕ) :
    supportedBy (powerLaw n F) (powerLaw n Q) := by
  intro x hx
  rw [powerLaw_weight] at hx ⊢
  apply Finset.prod_pos
  intro i _
  apply h
  apply lt_of_le_of_ne (F.weights_nonneg _)
  intro hz
  exact hx.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)

theorem klSum_equiv {α β : Type} [Fintype α] [Fintype β] (P Q : StdSimplex ℝ α) (e : α ≃ β) :
    klSum (P.map e) (Q.map e) = klSum P Q := by
  rw [reindex_map_equiv, reindex_map_equiv]
  exact Equiv.sum_comp e.symm (fun x => P.weights x * (Real.log (P.weights x) - Real.log (Q.weights x)))

omit [AddCommGroup G] in
theorem klSum_powerLaw (F Q : StdSimplex ℝ G) (h : supportedBy F Q) (n : ℕ) :
    klSum (powerLaw n F) (powerLaw n Q) = n * klSum F Q := by
  induction n with
  | zero => simp [klSum]
  | succ n ih =>
    rw [powerLaw_succ n F, powerLaw_succ n Q, klSum_equiv, klSum_product _ _ _ _ h (supported_power h n), ih]
    push_cast
    ring

theorem klProjection_power_le (P F : StdSimplex ℝ G) {n : ℕ} (hn : 0 < n) :
    klProjection (powerLaw n P) (powerLaw n F) ≤ n * klProjection P F := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [mul_comm, ← div_le_iff₀ hn']
  apply le_csInf (values_nonempty _ _)
  rintro r ⟨T,hs,rfl⟩
  have H := supported_power hs n
  rw [← convolve_powerLaw] at H
  have K := klProjection_le H
  rw [convolve_powerLaw, klSum_powerLaw _ _ hs, mul_comm] at K
  exact (div_le_iff₀ hn').mpr K

theorem convolve_mixtures (w : StdSimplex ℝ ι) (v : StdSimplex ℝ J)
    (F : ι → StdSimplex ℝ G) (Q : J → StdSimplex ℝ G) :
    convolve (mixture w F) (mixture v Q) =
      mixture (independent w v) (fun z => convolve (F z.1) (Q z.2)) := by
  ext x
  simp only [convolve, mixture, independent, lawOfWeights_apply, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  ring

def ensembleDistance (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) : ℝ :=
  ∑ z : ι × ι, (independent w w).weights z * ruzsaDistance (F z.1) (F z.2)

theorem ensembleDistance_formula (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) :
    ensembleDistance w F = meanCost entropy (independent w w) (fun z => convolve (F z.1) (F z.2)) -
      meanCost entropy w F := by
  unfold ensembleDistance ruzsaDistance meanCost
  simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [independent_mean w w (fun i => entropy (F i)) (fun i => entropy (F i))]
  ring

omit [AddCommGroup G] in
theorem entropy_mixture_powers (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) (n : ℕ) :
    let M := mixture w (fun i => powerLaw n (F i))
    n * meanCost entropy w F ≤ entropy M ∧ entropy M ≤ n * meanCost entropy w F + entropy w := by
  have H := entropy_mixture w (fun i => powerLaw n (F i))
  have K := entropy_mixture_le w (fun i => powerLaw n (F i))
  simp_rw [entropy_powerLaw, mul_left_comm _ (n:ℝ), ← Finset.mul_sum] at H K
  exact ⟨H, by unfold meanCost; linarith⟩

theorem distance_mixture_powers (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) (n : ℕ) :
    let M := mixture w (fun i => powerLaw n (F i))
    ruzsaDistance M M ≤ n * ensembleDistance w F + 2 * entropy w := by
  let M := mixture w (fun i => powerLaw n (F i))
  have hs : convolve M M =
      mixture (independent w w) (fun z => powerLaw n (convolve (F z.1) (F z.2))) := by
    dsimp only [M]
    rw [convolve_mixtures]
    simp_rw [convolve_powerLaw]
  have h₁ := (entropy_mixture_powers w F n).1
  have h₂ := (entropy_mixture_powers (independent w w) (fun z => convolve (F z.1) (F z.2)) n).2
  rw [← hs, entropy_independent] at h₂
  change n * meanCost entropy w F ≤ entropy M at h₁
  change entropy (convolve M M) - _ ≤ _
  rw [ensembleDistance_formula]
  change entropy (convolve M M) - (entropy M + entropy M)/2 ≤ _
  linarith

/-- The KL transfer for arbitrary finite ensembles, with real-valued label
probabilities. The product construction first samples one label for an entire block. -/
theorem ensemble_kl_transfer (P : StdSimplex ℝ G) (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G)
    {b : ℝ} (hb : 0 ≤ b)
    (license : ∀ m n (Z : StdSimplex ℝ (Fin n → Fin m → G)), optimum Z ≤ b * ruzsaDistance Z Z) :
    optimum P ≤ b * ensembleDistance w F + 2 * meanCost (klProjection P) w F +
      meanCost entropy w F - entropy P := by
  apply slope_le (N := 0) (c := (2*b+1)*entropy w)
  intro n hn
  let M := mixture w (fun i => powerLaw n (F i))
  have transfer := one_law_kl_transfer (powerLaw n P) M hb (license n)
  rw [optimum_powerLaw, entropy_powerLaw] at transfer
  have hu := (entropy_mixture_powers w F n).2
  have hd := mul_le_mul_of_nonneg_left (distance_mixture_powers w F n) hb
  have hj : klProjection (powerLaw n P) M ≤ n * meanCost (klProjection P) w F := by
    apply (klProjection_convex (powerLaw n P) w _).trans
    unfold meanCost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (klProjection_power_le P (F i) (by exact_mod_cast hn)) (w.weights_nonneg i)
  change entropy M ≤ _ at hu
  change b * ruzsaDistance M M ≤ _ at hd
  linarith

end
end MartonPFR

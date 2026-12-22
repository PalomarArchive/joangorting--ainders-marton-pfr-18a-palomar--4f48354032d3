module

public import MartonPFR.Trimming
public import MartonPFR.Perturbation


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem slope_le {u v c N : ℝ} (h : ∀ n : ℕ, N < (n:ℝ) → n*u ≤ n*v+c) : u ≤ v := by
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (max N (c/(u-v)))
  have ht := h n ((le_max_left _ _).trans_lt hn)
  have hc := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ((le_max_right _ _).trans_lt hn)
  linarith

theorem finite_kl_transfer (P F T : StdSimplex ℝ G) {b : ℝ} (hb : 0 ≤ b)
    (license : ∀ n (Z : StdSimplex ℝ (Fin n → G)), optimum Z ≤ b * ruzsaDistance Z Z)
    (hs : supportedBy F (convolve P T)) {ε : ℝ} (hε : 0 < ε) :
    optimum P ≤ b * ruzsaDistance F F + 2*(klSum F (convolve P T) + ε) + entropy F - entropy P := by
  let Q := convolve P T
  let C := likelihoodVariance F Q / ε^2
  let g := Real.log (Fintype.card G)
  let e₀ := 2*C*g + 2*Real.log 2
  let e₁ := 4*C*g + 2*Real.log 2
  have hg : 0 ≤ g := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := G))
  apply slope_le (N := max 1 (2*C)) (c := b*(e₀+e₁)+e₀+2*Real.log 2)
  intro n hn
  have hn' : 0 < (n:ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hn)
  have hn0 : 0 < n := by exact_mod_cast hn'
  let U := powerLaw n F
  let E := typical F Q ε n
  let m := eventMass U E
  have prob : (1-m)*n ≤ C := typical_complement F Q hε hn0
  have m₁ : m ≤ 1 := eventMass_le_one _ _
  have mhalf : 1/2 < m := by
    have H := (le_max_right (1:ℝ) (2*C)).trans_lt hn
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_right hh hn'.le]
  have m₀ : 0 < m := by linarith
  let Z := eventLaw U E m₀
  let c := Real.exp (n*(klSum F Q+ε)) / m
  have hc : 0 < c := div_pos (Real.exp_pos _) m₀
  have dom (x : Fin n → G) : Z.weights x ≤ c * (convolve (powerLaw n P) (powerLaw n T)).weights x := by
    rw [convolve_powerLaw]
    exact typical_domination F Q hs ε n m₀ x
  have transfer := optimum_of_domination _ _ _ hc dom
  rw [optimum_powerLaw, entropy_powerLaw] at transfer
  have capped := license n Z
  have hlog : Real.log c ≤ (n:ℝ)*(klSum F Q + ε) + Real.log 2 := by
    have H := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) mhalf.le
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at H
    change Real.log (Real.exp _ / m) ≤ _
    rw [Real.log_div (Real.exp_pos _).ne' m₀.ne', Real.log_exp]
    linarith
  have lower (x : Fin n → G) : m * Z.weights x ≤ U.weights x := eventLaw_le U E m₀ x
  have hsize : Real.log (Fintype.card (Fin n → G)) = n*g := by
    simp [Fintype.card_pi, Real.log_pow, g]
  have hF : |entropy Z - n*entropy F| ≤ e₀ := by
    have H := entropy_of_dominated Z U ⟨m₀.le,m₁⟩ lower
    rw [hsize, show entropy U = n*entropy F from entropy_powerLaw n F] at H
    exact H.trans (by dsimp only [e₀]; nlinarith [mul_le_mul_of_nonneg_right prob hg])
  have hFF : |entropy (convolve Z Z) - n*entropy (convolve F F)| ≤ e₁ := by
    have low := convolve_dominated Z U m₀.le lower
    have H := entropy_of_dominated (convolve Z Z) (convolve U U)
      ⟨sq_nonneg m, pow_le_one₀ m₀.le m₁⟩ low
    change |entropy (convolve Z Z) - entropy (convolve (powerLaw n F) (powerLaw n F))| ≤ _ at H
    rw [convolve_powerLaw, entropy_powerLaw, hsize] at H
    have rate : (1-m^2)*n ≤ 2*C := by
      nlinarith [mul_nonneg (sq_nonneg (1-m)) hn'.le]
    exact H.trans (by dsimp only [e₁]; nlinarith [mul_le_mul_of_nonneg_right rate hg])
  have hd : ruzsaDistance Z Z ≤ n*ruzsaDistance F F + (e₀+e₁) := by
    unfold ruzsaDistance
    obtain ⟨l₁,u₁⟩ := abs_le.mp hF
    obtain ⟨l₂,u₂⟩ := abs_le.mp hFF
    linarith
  have hb' := mul_le_mul_of_nonneg_left hd hb
  have H := (abs_le.mp hF).2
  change _ ≤ (n:ℝ)*(b*ruzsaDistance F F + 2*(klSum F Q+ε) + entropy F - entropy P) + _ 
  linarith

/-- A universal cap on product groups transfers to an arbitrary target law and its
KL projection onto convolutions of the reference. -/
theorem one_law_kl_transfer (P F : StdSimplex ℝ G) {b : ℝ} (hb : 0 ≤ b)
    (license : ∀ n (Z : StdSimplex ℝ (Fin n → G)), optimum Z ≤ b * ruzsaDistance Z Z) :
    optimum P ≤ b * ruzsaDistance F F + 2 * klProjection P F + entropy F - entropy P := by
  have H : (optimum P - b*ruzsaDistance F F - entropy F + entropy P)/2 ≤ klProjection P F := by
    apply le_csInf (values_nonempty _ _)
    rintro r ⟨T,hs,rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    linarith [finite_kl_transfer P F T hb license hs hε]
  linarith

end
end MartonPFR

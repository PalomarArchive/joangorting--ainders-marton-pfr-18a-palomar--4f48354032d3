module

public import MartonPFR.KLProduct


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

def meanCost {ι : Type} [Fintype ι] (τ : StdSimplex ℝ G → ℝ)
    (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) : ℝ := ∑ i, w.weights i * τ (F i)

/-- The two inequalities that license the scalar conditioning and convolution rows. -/
structure Admissible (τ : StdSimplex ℝ G → ℝ) : Prop where
  shift (F : StdSimplex ℝ G) (t : G) : τ (translate F t) = τ F
  reveal {ι : Type} [Fintype ι] (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) :
    |meanCost τ w F - τ (mixture w F)| ≤ (entropy (mixture w F) - meanCost entropy w F) / 2

theorem admissible_klPenalty (P : StdSimplex ℝ G) : Admissible (klPenalty P) where
  shift := by intro F t; simp [klPenalty]
  reveal := klPenalty_conditioning P

theorem Admissible.scaled {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) {s : ℝ} (hs : 1 ≤ s) :
    Admissible (fun F => τ F / s) where
  shift := by intro F t; rw [h.shift]
  reveal := by
    intro ι _ w F
    have hr := h.reveal w F
    have hn := (abs_nonneg _).trans hr
    have hpos : 0 < s := by linarith
    simp only [meanCost, ← mul_div_assoc, ← Finset.sum_div, ← sub_div, abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    exact hr.trans (le_mul_of_one_le_right hn hs)

def potential (τ : StdSimplex ℝ G → ℝ) (F : StdSimplex ℝ G) : ℝ := 2 * τ F + entropy F

theorem Admissible.conditioning_rows {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    {ι : Type} [Fintype ι] (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) :
    0 ≤ potential τ (mixture w F) - meanCost (potential τ) w F ∧
    potential τ (mixture w F) - meanCost (potential τ) w F ≤
      2 * (entropy (mixture w F) - meanCost entropy w F) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (h.reveal w F)
  have he : meanCost (potential τ) w F = 2 * meanCost τ w F + meanCost entropy w F := by
    simp only [meanCost, potential, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  unfold potential
  constructor <;> linarith

theorem Admissible.convolution_rows {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (F N : StdSimplex ℝ G) :
    0 ≤ potential τ (convolve F N) - potential τ F ∧
    potential τ (convolve F N) - potential τ F ≤ 2 * (entropy (convolve F N) - entropy F) := by
  rw [convolve_comm, convolve_as_mixture]
  simpa [meanCost, potential, h.shift, ← Finset.sum_mul] using h.conditioning_rows N (translate F)

theorem Admissible.convolution_cost {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (F N : StdSimplex ℝ G) :
    |τ (convolve F N) - τ F| ≤ (entropy (convolve F N) - entropy F) / 2 := by
  obtain ⟨hl,hu⟩ := h.convolution_rows F N
  unfold potential at hl hu
  rw [abs_le]
  constructor <;> linarith

/-- A Ruzsa-distance comparison transfers immediately to any admissible penalty. -/
theorem Admissible.distance_cost {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (F N : StdSimplex ℝ G) : |τ N - τ F| ≤ ruzsaDistance F N := by
  have H := h.convolution_cost F N
  have K := h.convolution_cost N F
  rw [convolve_comm N F] at K
  obtain ⟨h₁,h₂⟩ := abs_le.mp H
  obtain ⟨k₁,k₂⟩ := abs_le.mp K
  rw [abs_le]
  unfold ruzsaDistance
  constructor <;> linarith

/-- Repeated strict improvement reaches scale one after finitely many steps. -/
theorem bootstrap_scale {licensed : ℝ → Prop} {s r : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) (hr' : r < 1)
    (base : licensed s)
    (step : ∀ t, 1 ≤ t → licensed t → licensed (max 1 (t*r))) : licensed 1 := by
  have hpow (n : ℕ) : licensed (max 1 (s * r ^ n)) := by
    induction n with
    | zero => simpa [hs] using base
    | succ n ih =>
      have H := step _ (le_max_left 1 _) ih
      rw [max_mul_of_nonneg _ _ hr, one_mul, ← max_assoc, max_eq_left hr'.le, mul_assoc,
        ← pow_succ] at H
      exact H
  have spos : 0 < s := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one spos) hr'
  have hl : s * r ^ n ≤ 1 := by rw [mul_comm]; exact ((lt_div_iff₀ spos).mp hn).le
  simpa only [max_eq_left hl] using hpow n

end
end MartonPFR

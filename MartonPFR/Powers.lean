module

public import MartonPFR.Domination
public import MartonPFR.MatrixForms


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G : Type} [Fintype G]

def powerLaw (n : ℕ) (P : StdSimplex ℝ G) : StdSimplex ℝ (Fin n → G) :=
  independentInputs (fun _ => P)

@[simp] theorem powerLaw_weight (n : ℕ) (P : StdSimplex ℝ G) (x : Fin n → G) :
    (powerLaw n P).weights x = ∏ i, P.weights (x i) := rfl

theorem powerLaw_succ (n : ℕ) (P : StdSimplex ℝ G) :
    powerLaw (n+1) P = (independent P (powerLaw n P)).map (Fin.consEquiv (fun _ : Fin (n+1) => G)) := by
  ext x
  rw [reindex_map_equiv, powerLaw_weight, Fin.prod_univ_succ]
  rfl

theorem power_expectation_succ (n : ℕ) (P : StdSimplex ℝ G) (f : (Fin (n+1) → G) → ℝ) :
    (∑ x, (powerLaw (n+1) P).weights x * f x) =
      ∑ a, P.weights a * ∑ y, (powerLaw n P).weights y * f (Fin.cons a y) := by
  rw [powerLaw_succ, expect_map, Fintype.sum_prod_type]
  simp only [independent, lawOfWeights_apply, Finset.mul_sum, mul_assoc]
  rfl

theorem entropy_powerLaw (n : ℕ) (P : StdSimplex ℝ G) : entropy (powerLaw n P) = n * entropy P := by
  induction n with
  | zero =>
    simp [entropy]
  | succ n ih =>
    rw [powerLaw_succ, entropy_map_injective _ _ (Fin.consEquiv _).injective, entropy_independent, ih]
    push_cast
    ring

def centeredSum (f : G → ℝ) {n : ℕ} (x : Fin n → G) : ℝ := ∑ i, f (x i)

omit [Fintype G] in
theorem centered_succ (f : G → ℝ) {n : ℕ} (x : G) (y : Fin n → G) :
    centeredSum f (Fin.cons x y) = f x + centeredSum f y := by
  simp [centeredSum, Fin.sum_univ_succ]

theorem power_centered_moments (P : StdSimplex ℝ G) (f : G → ℝ) (hz : ∑ x, P.weights x * f x = 0)
    (n : ℕ) :
    (∑ x, (powerLaw n P).weights x * (∑ i, f (x i))) = 0 ∧
    (∑ x, (powerLaw n P).weights x * (∑ i, f (x i))^2) = n * ∑ x, P.weights x * (f x)^2 := by
  change (∑ x, (powerLaw n P).weights x * centeredSum f x) = 0 ∧
    (∑ x, (powerLaw n P).weights x * (centeredSum f x)^2) = _
  induction n with
  | zero => simp [centeredSum]
  | succ n ih =>
    obtain ⟨hl,hs⟩ := ih
    rw [power_expectation_succ n P (centeredSum f), power_expectation_succ n P (fun x => (centeredSum f x)^2)]
    simp_rw [centered_succ]
    constructor
    · simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype,
        one_mul, hl, add_zero] using hz
    · have inner (a : G) : (∑ y, (powerLaw n P).weights y * (f a + centeredSum f y)^2) =
          f a ^ 2 + n * ∑ x, P.weights x * (f x)^2 := by
        calc
          _ = ∑ y, ((powerLaw n P).weights y * (f a)^2 +
              (2*f a)*((powerLaw n P).weights y * centeredSum f y) +
              (powerLaw n P).weights y * (centeredSum f y)^2) := by
            apply Finset.sum_congr rfl
            intro y _
            ring
          _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
              ← Finset.mul_sum, hl, hs, StdSimplex.total_of_fintype]
            ring
      simp_rw [inner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype]
      push_cast
      ring

variable [AddCommGroup G]

def consAddEquiv (n : ℕ) : G × (Fin n → G) ≃+ (Fin (n+1) → G) where
  toEquiv := Fin.consEquiv (fun _ => G)
  map_add' x y := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem optimum_powerLaw (n : ℕ) (P : StdSimplex ℝ G) : optimum (powerLaw n P) = n * optimum P := by
  induction n with
  | zero =>
    obtain ⟨V,hV⟩ := optimum_attained (powerLaw 0 P)
    obtain ⟨t,ht⟩ := peak_attained (powerLaw 0 P) V
    have H : V = ⊤ := by
      ext x
      simp only [AddSubgroup.mem_top, iff_true]
      exact (Subsingleton.elim x 0) ▸ V.zero_mem
    subst V
    have hm : cosetMass (powerLaw 0 P) ⊤ t = 1 := by simp [cosetMass]
    rw [← hV, subgroupCost, ← ht, hm, entropy_powerLaw]
    simp
  | succ n ih =>
    rw [powerLaw_succ]
    change optimum ((independent P (powerLaw n P)).map (consAddEquiv n)) = _
    rw [optimum_map_equiv, optimum_independent, ih]
    push_cast
    ring

theorem convolve_powerLaw (n : ℕ) (P Q : StdSimplex ℝ G) :
    convolve (powerLaw n P) (powerLaw n Q) = powerLaw n (convolve P Q) := by
  ext x
  simp only [convolve, powerLaw_weight, lawOfWeights_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => P.weights y * Q.weights (x i-y))).symm

theorem ruzsaDistance_powerLaw (n : ℕ) (P Q : StdSimplex ℝ G) :
    ruzsaDistance (powerLaw n P) (powerLaw n Q) = n * ruzsaDistance P Q := by
  simp only [ruzsaDistance, convolve_powerLaw, entropy_powerLaw]
  ring

end
end MartonPFR

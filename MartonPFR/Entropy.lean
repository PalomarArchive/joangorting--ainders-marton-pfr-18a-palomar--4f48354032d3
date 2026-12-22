module

public import MartonPFR.Covering
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Geometry.Convex.ConvexSpace.Defs


@[expose] public section

open scoped Pointwise
open Convexity

namespace MartonPFR

noncomputable section

variable {G : Type*} [Fintype G]

/-- Shannon entropy in natural logarithms. A change of log base cancels in the ratio. -/
def entropy (P : StdSimplex ℝ G) : ℝ := ∑ x, Real.negMulLog (P.weights x)

def lawOfWeights (p : G → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) :
    StdSimplex ℝ G where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg x := by simpa using hp x
  total := by simpa [Finsupp.sum_fintype] using h1

@[simp] theorem lawOfWeights_apply {p : G → ℝ} (hp h1) (x : G) :
    (lawOfWeights p hp h1).weights x = p x := by simp [lawOfWeights]

variable [DecidableEq G]

def uniform (A : Finset G) (hA : A.Nonempty) : StdSimplex ℝ G :=
  lawOfWeights (fun x => if x ∈ A then (A.card : ℝ)⁻¹ else 0)
    (fun x => by positivity) (by simp [hA.card_pos.ne'])

@[simp] theorem uniform_apply (A : Finset G) (hA : A.Nonempty) (x : G) :
    (uniform A hA).weights x = if x ∈ A then (A.card : ℝ)⁻¹ else 0 := by
  simp [uniform]

@[simp] theorem entropy_uniform (A : Finset G) (hA : A.Nonempty) :
    entropy (uniform A hA) = Real.log A.card := by
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp [entropy, Real.negMulLog_def, apply_ite, Real.log_inv, ha]

omit [DecidableEq G] in
theorem entropy_le_log_card (P : StdSimplex ℝ G) (S : Finset G) (hS : S.Nonempty)
    (h : ∀ x ∉ S, P.weights x = 0) : entropy P ≤ Real.log S.card := by
  have mass : ∑ x ∈ S, P.weights x = 1 := by
    rw [← P.total_of_fintype]
    exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => h x hx)
  have he : entropy P = ∑ x ∈ S, Real.negMulLog (P.weights x) :=
    (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by simp [h x hx])).symm
  have hp : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have H := Finset.sum_le_sum (s := S) (fun x _ =>
    Real.negMulLog_le_one_sub_self (mul_nonneg hp.le (P.weights_nonneg x)))
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, mass, one_mul, mul_one, Finset.sum_const,
    nsmul_eq_mul, sub_self] at H
  rw [he]
  apply (mul_le_mul_iff_right₀ hp).mp
  unfold Real.negMulLog at H ⊢
  nlinarith

variable [AddCommGroup G]

/-- Convolution of two independent laws. -/
def convolve (P Q : StdSimplex ℝ G) : StdSimplex ℝ G :=
  lawOfWeights (fun z => ∑ x, P.weights x * Q.weights (z - x))
    (fun _ => Finset.sum_nonneg fun x _ => mul_nonneg (P.weights_nonneg x) (Q.weights_nonneg _))
    (by
      rw [Finset.sum_comm]
      have h (x : G) : ∑ z, Q.weights (z - x) = 1 := by
        simpa using (Equiv.subRight x).sum_comp (fun z => Q.weights z)
      simp [← Finset.mul_sum, h])

def ruzsaDistance (P Q : StdSimplex ℝ G) : ℝ :=
  entropy (convolve P Q) - (entropy P + entropy Q) / 2

theorem uniform_self_distance_le (A : Finset G) (hA : A.Nonempty) :
    ruzsaDistance (uniform A hA) (uniform A hA) ≤ Real.log ((A + A).card / (A.card : ℝ)) := by
  have hAA := hA.add hA
  have hp : ∀ z ∉ A + A, (convolve (uniform A hA) (uniform A hA)).weights z = 0 := by
    intro z hz
    simp only [convolve, lawOfWeights_apply, uniform_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ A
    · have hnot : z - x ∉ A := by
        intro h
        exact hz (Finset.mem_add.mpr ⟨x, hx, z - x, h, by abel⟩)
      simp [hnot]
    · simp [hx]
  have H := entropy_le_log_card _ _ hAA hp
  rw [ruzsaDistance, entropy_uniform, Real.log_div (by exact_mod_cast hAA.card_pos.ne')
    (by exact_mod_cast hA.card_pos.ne')]
  linarith

/-- Probability of the coset containing the specified point. -/
def cosetMass (P : StdSimplex ℝ G) (V : AddSubgroup G) (t : G) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => x - t ∈ V), P.weights x

/-- An existential version of the KL subgroup comparison. Maximizing over the coset
for a fixed subgroup only decreases the left side. -/
def KLSubgroupBound (G : Type*) [Fintype G] [AddCommGroup G] (c : ℝ) : Prop :=
  ∀ P : StdSimplex ℝ G, ∃ (V : AddSubgroup G) (t : G),
    0 < cosetMass P V t ∧
    Real.log (Nat.card V) - entropy P - 2 * Real.log (cosetMass P V t) ≤
      c * ruzsaDistance P P

theorem covering_of_kl_subgroup_bound [Module (ZMod 2) G]
    {c : ℝ} (hc : 0 ≤ c) (hKL : KLSubgroupBound G c) (A : Finset G) (hA : A.Nonempty) :
    ∃ (H : AddSubgroup G) (T : Finset G), Nat.card H ≤ A.card ∧ A ⊆ T + points H ∧
      (T.card : ℝ) ≤ 2 * (((A + A).card : ℝ) / A.card) ^ (c + 1) := by
  classical
  obtain ⟨V, t, hmass, hcost⟩ := hKL (uniform A hA)
  let B := A.filter (fun x => x - t ∈ V)
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hv : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  have hs : cosetMass (uniform A hA) V t = (B.card : ℝ) / A.card := by
    unfold cosetMass
    simp only [uniform_apply, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_mul_inv]
    congr 1
    norm_cast
    congr 1
    ext x
    simp [B, and_comm]
  rw [hs] at hcost hmass
  have hb : (0 : ℝ) < B.card := (div_pos_iff_of_pos_right ha).mp hmass
  have hB : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast hb)
  refine covering_of_dense_slice A B V t c hB (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2) ?_
  let K := ((A + A).card : ℝ) / A.card
  have hK : 0 < K := div_pos (by exact_mod_cast (hA.add hA).card_pos) ha
  have hr := hcost.trans (mul_le_mul_of_nonneg_left (uniform_self_distance_le A hA) hc)
  rw [entropy_uniform, Real.log_div hb.ne' ha.ne'] at hr
  apply (Real.log_le_log_iff (mul_pos ha hv) (mul_pos (Real.rpow_pos_of_pos hK _) (by positivity))).mp
  rw [Real.log_mul ha.ne' hv.ne', Real.log_mul (Real.rpow_pos_of_pos hK c).ne' (by positivity),
    Real.log_rpow hK, Real.log_pow]
  dsimp [K] at *
  linarith

end
end MartonPFR

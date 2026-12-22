module

public import MartonPFR.ChainPowers


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {ι G : Type} [Fintype ι] [Fintype G]

def fairBit : StdSimplex ℝ Bool := lawOfWeights (fun _ => 1/2) (by intro; norm_num)
  (by rw [Fintype.sum_bool]; norm_num)

theorem fairBit_mean (a b : ℝ) : (∑ i : Bool, fairBit.weights i * (if i then a else b)) = (a+b)/2 := by
  rw [Fintype.sum_bool]
  simp [fairBit]
  ring

def averageLaw (P Q : StdSimplex ℝ G) : StdSimplex ℝ G := mixture fairBit (fun i => if i then P else Q)

theorem averageLaw_weight (P Q : StdSimplex ℝ G) (x : G) :
    (averageLaw P Q).weights x = (P.weights x + Q.weights x)/2 := by
  simp [averageLaw, mixture, fairBit]
  ring

theorem entropy_averageLaw (P Q : StdSimplex ℝ G) :
    (entropy P + entropy Q)/2 ≤ entropy (averageLaw P Q) ∧
    entropy (averageLaw P Q) ≤ (entropy P + entropy Q)/2 + entropy fairBit := by
  have H := entropy_mixture fairBit (fun i => if i then P else Q)
  have K := entropy_mixture_le fairBit (fun i => if i then P else Q)
  simp_rw [apply_ite entropy, fairBit_mean] at H K
  exact ⟨H, by unfold averageLaw; linarith⟩

theorem mixture_averageLaw (w : StdSimplex ℝ ι) (F Q : ι → StdSimplex ℝ G) :
    mixture w (fun i => averageLaw (F i) (Q i)) = averageLaw (mixture w F) (mixture w Q) := by
  ext x
  rw [averageLaw_weight]
  simp only [mixture, lawOfWeights_apply, averageLaw_weight, mul_div_assoc', mul_add,
    ← Finset.sum_div, Finset.sum_add_distrib]

def productFamily (F : ι → StdSimplex ℝ G) {n : ℕ} (a : Fin n → ι) : StdSimplex ℝ (Fin n → G) :=
  independentInputs (fun j => F (a j))

theorem mixture_productFamily (w : StdSimplex ℝ ι) (F : ι → StdSimplex ℝ G) (n : ℕ) :
    mixture (powerLaw n w) (productFamily F) = powerLaw n (mixture w F) := by
  ext x
  change (∑ a : Fin n → ι, (∏ j, w.weights (a j)) * ∏ j, (F (a j)).weights (x j)) = _
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j i => w.weights i * (F i).weights (x j))).symm

omit [Fintype ι] in
theorem productFamily_succ (F : ι → StdSimplex ℝ G) {n : ℕ} (a : Fin (n+1) → ι) :
    productFamily F a = (independent (F (a 0)) (productFamily F (Fin.tail a))).map
      (Fin.consEquiv (fun _ : Fin (n+1) => G)) := by
  ext x
  rw [reindex_map_equiv]
  change (∏ i, (F (a i)).weights (x i)) = _
  rw [Fin.prod_univ_succ]
  rfl

variable [AddCommGroup G]

omit [Fintype ι] in
theorem chainPower_productFamily (τ : StdSimplex ℝ G → ℝ) (F : ι → StdSimplex ℝ G)
    {n : ℕ} (a : Fin n → ι) : chainPower τ n (productFamily F a) = ∑ j, τ (F (a j)) := by
  induction n with
  | zero => simp [chainPower]
  | succ n ih =>
    rw [chainPower,pullCost,productFamily_succ]
    change chainCost τ (chainPower τ n) (((independent _ _).map (consAddEquiv n)).map (consAddEquiv n).symm) = _
    rw [← StdSimplex.map_comp]
    simp only [AddEquiv.symm_comp_self,StdSimplex.map_id,chainCost_independent,ih,Fin.sum_univ_succ,Fin.tail]

omit [Fintype ι] [AddCommGroup G] in
theorem entropy_productFamily (F : ι → StdSimplex ℝ G) {n : ℕ} (a : Fin n → ι) :
    entropy (productFamily F a) = ∑ j, entropy (F (a j)) := by
  induction n with
  | zero => simp [entropy]
  | succ n ih =>
    rw [productFamily_succ, entropy_map_injective _ _ (Fin.consEquiv _).injective, entropy_independent,
      ih, Fin.sum_univ_succ]
    rfl

theorem sum_expectation_powerLaw (w : StdSimplex ℝ ι) (f : ι → ℝ) (n : ℕ) :
    (∑ a : Fin n → ι, (powerLaw n w).weights a * ∑ j, f (a j)) = n * ∑ i, w.weights i * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [power_expectation_succ]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,StdSimplex.total_of_fintype,one_mul,ih]
    simp only [Nat.cast_succ,add_mul,one_mul]
    ring

theorem productFamily_translate (F : G → StdSimplex ℝ G) {n : ℕ} (c : Fin n → G) :
    productFamily (fun i => translate (F i) i) c = translate (productFamily F c) c := by
  ext x
  rfl

variable [Module (ZMod 2) G]

def symmetrizedKernel (F : G → StdSimplex ℝ G) (c : G) : StdSimplex ℝ G :=
  averageLaw (F c) (translate (F c) c)

theorem symmetrizedKernel_invariant (F : G → StdSimplex ℝ G) (c : G) :
    translate (symmetrizedKernel F c) c = symmetrizedKernel F c := by
  ext x
  simp only [translate_weight,symmetrizedKernel,averageLaw_weight,sub_sub, ZModModule.add_self,sub_zero]
  ring

omit [Module (ZMod 2) G] in
theorem symmetrizedKernel_entropy (F : G → StdSimplex ℝ G) (c : G) :
    entropy (F c) ≤ entropy (symmetrizedKernel F c) ∧
    entropy (symmetrizedKernel F c) ≤ entropy (F c)+entropy fairBit := by
  have H := entropy_averageLaw (F c) (translate (F c) c)
  rw [entropy_translate] at H
  unfold symmetrizedKernel
  constructor <;> linarith

omit [Module (ZMod 2) G] in
theorem symmetrizedKernel_cost {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) (F : G → StdSimplex ℝ G) (c : G) :
    τ (symmetrizedKernel F c) ≤ τ (F c) + entropy fairBit/2 := by
  have H := (abs_le.mp (h.reveal fairBit (fun i => if i then F c else translate (F c) c))).1
  simp only [meanCost, apply_ite τ, apply_ite entropy, h.shift, entropy_translate, ite_self,
    ← Finset.sum_mul, StdSimplex.total_of_fintype,one_mul] at H
  change -((entropy (symmetrizedKernel F c) - entropy (F c))/2) ≤ τ (F c) - τ (symmetrizedKernel F c) at H
  linarith [(symmetrizedKernel_entropy F c).2]

end
end MartonPFR

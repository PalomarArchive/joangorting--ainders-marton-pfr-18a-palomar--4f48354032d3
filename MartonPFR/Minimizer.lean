module

public import MartonPFR.Stability


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

theorem mixture_sumPosterior (A B : StdSimplex ℝ G) :
    mixture (convolve A B) (sumPosterior A B) = A := by
  ext x
  simp only [mixture, lawOfWeights_apply, sumPosterior_mass, ← Finset.mul_sum]
  have h := Equiv.sum_comp (Equiv.subRight x) (fun u => B.weights u)
  rw [show ∑ p, B.weights (p-x) = 1 from h.trans B.total_of_fintype, mul_one]

theorem mixture_shift_sumPosterior [Module (ZMod 2) G] (A B : StdSimplex ℝ G) :
    mixture (convolve A B) (fun p => translate (sumPosterior A B p) p) = B := by
  ext x
  simp only [mixture, lawOfWeights_apply, translate_weight]
  have he (p : G) : x-p = p-x := by simp [ZModModule.sub_eq_add, add_comm]
  simp_rw [he, sumPosterior_mass, sub_sub_cancel, ← Finset.sum_mul]
  have h := Equiv.sum_comp (Equiv.subRight x) (fun u => A.weights u)
  rw [show ∑ p, A.weights (p-x) = 1 from h.trans A.total_of_fintype, one_mul]

theorem Admissible.cut_costs [Module (ZMod 2) G] {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (A B : StdSimplex ℝ G) :
    2 * τ (convolve A B) ≤ τ A + τ B + ruzsaDistance A B ∧
    2 * meanCost τ (convolve A B) (sumPosterior A B) ≤ τ A + τ B + ruzsaDistance A B := by
  have hc := (abs_le.mp (h.convolution_cost A B)).2
  have hd := (abs_le.mp (h.convolution_cost B A)).2
  rw [convolve_comm B A] at hd
  have ha := (abs_le.mp (h.reveal (convolve A B) (sumPosterior A B))).2
  have hb := (abs_le.mp (h.reveal (convolve A B) (fun p => translate (sumPosterior A B p) p))).2
  rw [mixture_sumPosterior] at ha
  rw [mixture_shift_sumPosterior] at hb
  simp only [meanCost, h.shift, entropy_translate, sumPosterior_entropy] at ha hb ⊢
  unfold ruzsaDistance
  constructor <;> linarith

def pairScore (τ : StdSimplex ℝ G → ℝ) (A B : StdSimplex ℝ G) : ℝ :=
  16 * ruzsaDistance A B + τ A + τ B

def IsMinimizingPair (τ : StdSimplex ℝ G → ℝ) (X Y : StdSimplex ℝ G) : Prop :=
  ∀ A B, pairScore τ X Y ≤ pairScore τ A B

theorem Admissible.has_minimizer {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) :
    ∃ X Y, IsMinimizingPair τ X Y := by
  obtain ⟨X,Y,hm⟩ := h.exists_minimizing_pair
  refine ⟨X,Y,fun A B => ?_⟩
  unfold pairScore
  linarith [hm A B]

def cutInformation (A B C D : StdSimplex ℝ G) : ℝ :=
  conditionalInfo (sumLeftLaw (convolve A B) (convolve C D))
    (fun z => fibreOutput A B C D (z.2,z.1-z.2))

theorem independent_mean {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : StdSimplex ℝ ι) (v : StdSimplex ℝ κ) (f : ι → ℝ) (g : κ → ℝ) :
    ∑ z : ι × κ, (independent w v).weights z * (f z.1 + g z.2) =
      (∑ i, w.weights i * f i) + ∑ j, v.weights j * g j := by
  simp only [independent, lawOfWeights_apply, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp [← Finset.sum_mul, ← Finset.mul_sum]
  · simp [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

theorem IsMinimizingPair.cut [Module (ZMod 2) G] {τ : StdSimplex ℝ G → ℝ} {X Y : StdSimplex ℝ G}
    (hm : IsMinimizingPair τ X Y) (h : Admissible τ) (A B C D : StdSimplex ℝ G) :
    2 * pairScore τ X Y + 16 * cutInformation A B C D ≤
      16 * (ruzsaDistance A C + ruzsaDistance B D) +
        τ A + τ B + τ C + τ D + ruzsaDistance A B + ruzsaDistance C D := by
  let P := convolve A B
  let Q := convolve C D
  let w := independent P Q
  have hs := hm P Q
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun z : G × G => fun _ =>
    mul_le_mul_of_nonneg_left (hm (sumPosterior A B z.1) (sumPosterior C D z.2)) (w.weights_nonneg z))
  rw [← Finset.sum_mul, w.total_of_fintype, one_mul] at hh
  have hf : pairScore τ X Y ≤ 16 * fibreDistance A B C D +
      meanCost τ P (sumPosterior A B) + meanCost τ Q (sumPosterior C D) := by
    calc
      _ ≤ _ := hh
      _ = _ := by
        change ∑ z : G × G, w.weights z * (16 * _ + _ + _) = _
        simp_rw [add_assoc, mul_add, Finset.sum_add_distrib]
        have hc := independent_mean P Q (fun x => τ (sumPosterior A B x)) (fun y => τ (sumPosterior C D y))
        simp only [mul_add, Finset.sum_add_distrib] at hc
        congr 1
        · unfold fibreDistance
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          change w.weights z * (16 * _) = 16 * (w.weights z * _)
          ring
  obtain ⟨ab₁,ab₂⟩ := h.cut_costs A B
  obtain ⟨cd₁,cd₂⟩ := h.cut_costs C D
  have hi := fibring A B C D
  change ruzsaDistance P Q + fibreDistance A B C D + cutInformation A B C D = _ at hi
  change _ ≤ 16 * ruzsaDistance P Q + τ P + τ Q at hs
  change 2 * τ P ≤ _ at ab₁
  change 2 * τ Q ≤ _ at cd₁
  change 2 * meanCost τ P _ ≤ _ at ab₂
  change 2 * meanCost τ Q _ ≤ _ at cd₂
  linarith

theorem IsMinimizingPair.small_information [Module (ZMod 2) G] {τ : StdSimplex ℝ G → ℝ}
    {X Y : StdSimplex ℝ G} (hm : IsMinimizingPair τ X Y) (h : Admissible τ) :
    16 * cutInformation X Y Y X ≤ 2 * ruzsaDistance X Y ∧
    16 * cutInformation X X Y Y ≤ 4 * ruzsaDistance X Y := by
  have s : ruzsaDistance Y X = ruzsaDistance X Y := by
    unfold ruzsaDistance
    rw [convolve_comm Y X, add_comm (entropy Y)]
  have t := ruzsa_triangle X Y X
  have u := ruzsa_triangle Y X Y
  have v := hm.cut h X Y Y X
  have k := hm.cut h X X Y Y
  rw [s] at t u v
  unfold pairScore at v k
  constructor <;> linarith

end
end MartonPFR

module

public import MartonPFR.Cyclic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α G : Type} [Fintype α] [Fintype G] [AddCommGroup G]

omit [AddCommGroup G] in
theorem entropy_mixture_le (w : StdSimplex ℝ α) (F : α → StdSimplex ℝ G) :
    entropy (mixture w F) ≤ entropy w + ∑ i, w.weights i * entropy (F i) := by
  have he : (joint w F).map Prod.snd = mixture w F := by
    rw [map_joint w F (fun _ x => x)]
    congr 1
    funext i
    exact StdSimplex.map_id (F i)
  simpa only [he, entropy_joint] using entropy_map_le (joint w F) Prod.snd

theorem Admissible.reveal_label {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (w : StdSimplex ℝ α) (F : α → StdSimplex ℝ G) :
    |meanCost τ w F - τ (mixture w F)| ≤ entropy w / 2 := by
  apply (h.reveal w F).trans
  unfold meanCost
  linarith [entropy_mixture_le w F]

theorem Admissible.range_cost {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) (F Q : StdSimplex ℝ G) :
    |τ F - τ Q| ≤ Real.log (Fintype.card G) := by
  let δ : StdSimplex ℝ G := StdSimplex.single 0
  have ht (x : G) : translate δ x = StdSimplex.single x := by
    ext z
    simp only [translate_weight, δ, StdSimplex.weights_single, Finsupp.single_apply]
    have eqn : 0 = z-x ↔ x = z := by rw [eq_comm, sub_eq_zero, eq_comm]
    rw [eqn]
  have hc (x : G) : τ (StdSimplex.single x) = τ δ := ht x ▸ h.shift δ x
  have hm (P : StdSimplex ℝ G) : mixture P (StdSimplex.single (R := ℝ)) = P := by
    ext x
    simp [mixture, Finsupp.single_apply, mul_ite]
  have hbound (P : StdSimplex ℝ G) : |τ δ - τ P| ≤ Real.log (Fintype.card G)/2 := by
    have H := h.reveal_label P (StdSimplex.single (R := ℝ))
    simp only [meanCost, hc, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul, hm] at H
    exact H.trans (by
      have := entropy_le_log_card P Finset.univ Finset.univ_nonempty (by simp)
      simpa using div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨hl,hu⟩ := abs_le.mp (hbound F)
  obtain ⟨kl,ku⟩ := abs_le.mp (hbound Q)
  rw [abs_le]
  constructor <;> linarith

def bernoulli (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : StdSimplex ℝ Bool :=
  lawOfWeights (fun b => if b then p else 1-p)
    (fun b => by cases b <;> simp [hp.1, hp.2]) (by simp)

def mixTwo (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (F Q : StdSimplex ℝ G) : StdSimplex ℝ G :=
  mixture (bernoulli p hp) (fun b => if b then Q else F)

omit [AddCommGroup G] in
theorem mixTwo_weight (p hp) (F Q : StdSimplex ℝ G) (x : G) :
    (mixTwo p hp F Q).weights x = (1-p)*F.weights x + p*Q.weights x := by
  simp [mixTwo, mixture, bernoulli, add_comm]

theorem entropy_bernoulli (p hp) :
    entropy (bernoulli p hp) = Real.negMulLog p + Real.negMulLog (1-p) := by
  simp [entropy, bernoulli]

theorem Admissible.mixTwo_cost {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ)
    (p hp) (F Q : StdSimplex ℝ G) :
    |(1-p)*τ F + p*τ Q - τ (mixTwo p hp F Q)| ≤
      (Real.negMulLog p + Real.negMulLog (1-p))/2 := by
  have H := h.reveal_label (bernoulli p hp) (fun b => if b then Q else F)
  rw [entropy_bernoulli] at H
  simpa [meanCost, bernoulli, add_comm, mixTwo] using H

/-- Fraction of the probability mass that two finite laws have in common. -/
def overlap (P Q : StdSimplex ℝ G) : ℝ := ∑ x, min (P.weights x) (Q.weights x)

omit [AddCommGroup G] in
theorem overlap_bounds (P Q : StdSimplex ℝ G) : overlap P Q ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨Finset.sum_nonneg fun x _ => le_min (P.weights_nonneg x) (Q.weights_nonneg x),
    (Finset.sum_le_sum (s := Finset.univ) fun x _ => min_le_left (P.weights x) (Q.weights x)).trans_eq P.total_of_fintype⟩

def normalizeWeights (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (s : ℝ) (hs : 0 < s) (h : ∑ x, f x = s) :
    StdSimplex ℝ G :=
  lawOfWeights (fun x => f x/s) (fun x => div_nonneg (hf x) hs.le)
    (by rw [← Finset.sum_div, h, div_self hs.ne'])

omit [AddCommGroup G] in
theorem overlap_decomposition (P Q : StdSimplex ℝ G) (hp : 0 < overlap P Q) (hq : overlap P Q < 1) :
    ∃ (R U V : StdSimplex ℝ G) (h : 1-overlap P Q ∈ Set.Icc (0:ℝ) 1),
      P = mixTwo _ h R U ∧ Q = mixTwo _ h R V := by
  let s := overlap P Q
  let m := fun x => min (P.weights x) (Q.weights x)
  have he : ∑ x, m x = s := rfl
  have hδ : 0 < 1-s := sub_pos.mpr hq
  let R := normalizeWeights m (fun x => le_min (P.weights_nonneg _) (Q.weights_nonneg _)) s hp he
  have decomp (F : StdSimplex ℝ G) (hm : ∀ x, m x ≤ F.weights x) :
      ∃ U, F = mixTwo (1-s) (show 1-s ∈ Set.Icc (0:ℝ) 1 from ⟨hδ.le,by linarith⟩) R U := by
    have hsum : ∑ x, (F.weights x-m x) = 1-s := by rw [Finset.sum_sub_distrib, F.total_of_fintype, he]
    let U := normalizeWeights (fun x => F.weights x-m x) (fun x => sub_nonneg.mpr (hm x)) _ hδ hsum
    refine ⟨U, ?_⟩
    ext x
    rw [mixTwo_weight]
    change _ = (1-(1-s))*(m x/s) + (1-s)*((F.weights x - m x)/(1-s))
    have hp' : s ≠ 0 := hp.ne'
    rw [show 1-(1-s) = s by ring, mul_div_cancel₀ _ hp', mul_div_cancel₀ _ hδ.ne']
    ring
  obtain ⟨U,hu⟩ := decomp P (fun _ => min_le_left _ _)
  obtain ⟨V,hv⟩ := decomp Q (fun _ => min_le_right _ _)
  exact ⟨R,U,V,⟨hδ.le, by linarith⟩,hu,hv⟩

omit [AddCommGroup G] in
theorem overlap_one_iff (P Q : StdSimplex ℝ G) : overlap P Q = 1 ↔ P = Q := by
  constructor
  · intro h
    let m := fun x => min (P.weights x) (Q.weights x)
    have eqw (F : StdSimplex ℝ G) (hm : ∀ x, m x ≤ F.weights x) (x : G) : F.weights x = m x := by
      have ht : ∑ x, (F.weights x - m x) = 0 := by
        rw [Finset.sum_sub_distrib, F.total_of_fintype, show ∑ x, m x = 1 from h, sub_self]
      have hx := (Finset.single_le_sum (f := fun z => F.weights z-m z) (fun z _ => sub_nonneg.mpr (hm z))
        (Finset.mem_univ x)).trans_eq ht
      linarith [hm x]
    ext x
    exact (eqw P (fun _ => min_le_left _ _) x).trans (eqw Q (fun _ => min_le_right _ _) x).symm
  · rintro rfl
    simp [overlap]

theorem Admissible.stability {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) (P Q : StdSimplex ℝ G) :
    |τ P - τ Q| ≤ (1-overlap P Q) * Real.log (Fintype.card G) +
      Real.negMulLog (1-overlap P Q) + Real.negMulLog (overlap P Q) := by
  obtain ⟨hl,hu⟩ := overlap_bounds P Q
  rcases hl.eq_or_lt with he | hp
  · simpa only [← he, sub_zero, one_mul, Real.negMulLog_zero, Real.negMulLog_one, add_zero]
      using h.range_cost P Q
  rcases hu.eq_or_lt with he | hq
  · have eqn := (overlap_one_iff P Q).mp he
    rw [he, eqn]
    simp
  obtain ⟨R,U,V,hd,hP,hQ⟩ := overlap_decomposition P Q hp hq
  obtain ⟨p₁,p₂⟩ := abs_le.mp (h.mixTwo_cost _ hd R U)
  obtain ⟨q₁,q₂⟩ := abs_le.mp (h.mixTwo_cost _ hd R V)
  rw [← hP, sub_sub_cancel] at p₁ p₂
  rw [← hQ, sub_sub_cancel] at q₁ q₂
  obtain ⟨l,u⟩ := abs_le.mp (h.range_cost U V)
  have left := mul_le_mul_of_nonneg_left l hd.1
  have right := mul_le_mul_of_nonneg_left u hd.1
  rw [abs_le]
  constructor <;> linarith

theorem Admissible.continuous {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) : Continuous τ := by
  rw [continuous_iff_continuousAt]
  intro P
  have hov : Continuous (fun Q => overlap Q P) := by
    unfold overlap
    fun_prop
  have hc : Continuous (fun Q => (1-overlap Q P) * Real.log (Fintype.card G) +
      Real.negMulLog (1-overlap Q P) + Real.negMulLog (overlap Q P)) := by fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun Q => (Real.dist_eq _ _).symm ▸ h.stability Q P)
  simpa only [ContinuousAt, (overlap_one_iff P P).mpr rfl, sub_self, zero_mul,
    Real.negMulLog_zero, Real.negMulLog_one, add_zero] using hc.continuousAt (x := P)

omit [AddCommGroup G] in
theorem entropy_continuous : Continuous (entropy (G := G)) := by
  unfold entropy
  fun_prop

theorem ruzsaDistance_continuous : Continuous (fun q : StdSimplex ℝ G × StdSimplex ℝ G =>
    ruzsaDistance q.1 q.2) := by
  unfold ruzsaDistance entropy
  simp only [convolve, lawOfWeights_apply]
  fun_prop

theorem attains_minimum {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    {f : T → ℝ} (h : Continuous f) : ∃ t, ∀ u, f t ≤ f u := by
  obtain ⟨t, _, ht⟩ := IsCompact.exists_isMinOn (s := (Set.univ : Set T)) (f := f)
    isCompact_univ Set.univ_nonempty h.continuousOn
  exact ⟨t, fun u => ht (Set.mem_univ u)⟩

theorem Admissible.exists_minimizing_pair {τ : StdSimplex ℝ G → ℝ} (h : Admissible τ) :
    ∃ X Y : StdSimplex ℝ G, ∀ A B : StdSimplex ℝ G,
      ruzsaDistance X Y + (τ X + τ Y)/16 ≤ ruzsaDistance A B + (τ A + τ B)/16 := by
  let f := fun q : StdSimplex ℝ G × StdSimplex ℝ G => ruzsaDistance q.1 q.2 + (τ q.1 + τ q.2)/16
  have hc : Continuous f := by
    apply Continuous.add (ruzsaDistance_continuous (G := G))
    apply Continuous.div_const
    exact (h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd)
  obtain ⟨q,hm⟩ := attains_minimum (f := f) hc
  exact ⟨q.1,q.2, fun A B => hm (A,B)⟩

end
end MartonPFR

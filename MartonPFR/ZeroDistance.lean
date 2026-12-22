module

public import MartonPFR.Potential


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR

noncomputable section

variable {α G : Type*} [Fintype α] [Fintype G] [AddCommGroup G]

theorem gibbs_term_lt {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < p → 0 < q) (hne : p ≠ q) :
    p - q < p * (Real.log p - Real.log q) := by
  rcases hp.eq_or_lt with hp | hp
  · have := lt_of_le_of_ne hq (by simpa [← hp] using hne)
    simpa [← hp]
  · have H := Real.log_lt_sub_one_of_pos (div_pos (h hp) hp) (by
      intro he
      exact hne ((div_eq_one_iff_eq hp.ne').mp he).symm)
    rw [Real.log_div (h hp).ne' hp.ne'] at H
    have H' := mul_lt_mul_of_pos_right H hp
    simp only [sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at H'
    linarith

theorem klSum_eq_zero_iff {P Q : StdSimplex ℝ α} (h : supportedBy P Q) :
    klSum P Q = 0 ↔ P = Q := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨x, hx⟩ : ∃ x, P.weights x ≠ Q.weights x := by
      by_contra! hsame
      exact hn (StdSimplex.ext (Finsupp.ext hsame))
    have HS := Finset.sum_lt_sum (s := Finset.univ)
      (fun i _ => gibbs_term (P.weights_nonneg i) (Q.weights_nonneg i) (h i))
      ⟨x, Finset.mem_univ _, gibbs_term_lt (P.weights_nonneg x) (Q.weights_nonneg x) (h x) hx⟩
    rw [Finset.sum_sub_distrib, P.total_of_fintype, Q.total_of_fintype, sub_self] at HS
    exact (ne_of_gt HS) he
  · rintro rfl
    simp [klSum]

omit [AddCommGroup G] in
theorem mixture_entropy_equality {w : StdSimplex ℝ α} {F : α → StdSimplex ℝ G}
    (h : entropy (mixture w F) = ∑ i, w.weights i * entropy (F i)) {i : α}
    (hi : 0 < w.weights i) : F i = mixture w F := by
  let Q := mixture w F
  have hs (j : α) (hj : 0 < w.weights j) : supportedBy (F j) Q := by
    intro x hx
    exact (mul_pos hj hx).trans_le (Finset.single_le_sum (f := fun k => w.weights k * (F k).weights x)
      (fun k _ => mul_nonneg (w.weights_nonneg k) ((F k).weights_nonneg x)) (Finset.mem_univ j))
  have hz : klSum Q Q = 0 := by simp [klSum]
  have hid := klSum_mixture_identity w F Q
  change _ = klSum Q Q + entropy (mixture w F) at hid
  rw [hz, zero_add, h] at hid
  have ht : ∑ j, w.weights j * klSum (F j) Q = 0 := by linarith
  have nonneg (j : α) : 0 ≤ w.weights j * klSum (F j) Q := by
    rcases (w.weights_nonneg j).eq_or_lt with hj | hj
    · simp [← hj]
    · exact mul_nonneg hj.le (klSum_nonneg (hs j hj))
  have hi' := (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)).trans_eq ht
  have hz' := le_antisymm hi' (nonneg i)
  exact (klSum_eq_zero_iff (hs i hi)).mp ((mul_eq_zero.mp hz').resolve_left hi.ne')

theorem translate_comp (P : StdSimplex ℝ G) (t u : G) :
    translate (translate P t) u = translate P (u+t) := by
  ext x
  rw [translate_weight, translate_weight, translate_weight, sub_add_eq_sub_sub]

def stabilizer (P : StdSimplex ℝ G) : AddSubgroup G where
  carrier := {t | translate P t = P}
  zero_mem' := by ext x; simp
  add_mem' {a b} ha hb := by
    change translate P (a+b) = P
    change translate P a = P at ha
    change translate P b = P at hb
    rw [← translate_comp, hb, ha]
  neg_mem' {a} ha := by
    change translate P a = P at ha
    change translate P (-a) = P
    calc
      _ = translate (translate P a) (-a) := congrArg (fun F => translate F (-a)) ha.symm
      _ = _ := translate_undo P a

omit [AddCommGroup G] in
theorem positive_atom (P : StdSimplex ℝ G) : ∃ z, 0 < P.weights z := by
  have h : 0 < ∑ x, P.weights x := by rw [P.total_of_fintype]; norm_num
  simpa using (Finset.sum_pos_iff_of_nonneg (fun x _ => P.weights_nonneg x)).mp h

theorem invariant_mass {P : StdSimplex ℝ G} {t : G} (h : t ∈ stabilizer P) (x : G) :
    P.weights (x-t) = P.weights x := congrArg (fun Q : StdSimplex ℝ G => Q.weights x) h

theorem support_difference {P Q : StdSimplex ℝ G} (h : entropy (convolve P Q) = entropy Q)
    {x y : G} (hx : 0 < P.weights x) (hy : 0 < P.weights y) : x - y ∈ stabilizer Q := by
  have he : entropy (mixture P (translate Q)) = ∑ t, P.weights t * entropy (translate Q t) := by
    simpa [← convolve_as_mixture, ← Finset.sum_mul] using h
  have eqn := (mixture_entropy_equality he hx).trans (mixture_entropy_equality he hy).symm
  change translate Q (x-y) = Q
  rw [show x-y = -y+x by abel, ← translate_comp, eqn, translate_undo]

theorem stabilizer_le_of_pairs {P Q : StdSimplex ℝ G}
    (hd : ∀ x y, 0 < P.weights x → 0 < P.weights y → x-y ∈ stabilizer Q) :
    stabilizer P ≤ stabilizer Q := by
  obtain ⟨x,hx⟩ := positive_atom P
  intro t ht
  have he := invariant_mass ht (x+t)
  rw [add_sub_cancel_right] at he
  simpa using hd (x+t) x (he ▸ hx) hx

theorem uniform_of_invariant {P : StdSimplex ℝ G}
    (hd : ∀ x y, 0 < P.weights x → 0 < P.weights y → x-y ∈ stabilizer P) :
    ∃ t, P = translate (subgroupLaw (stabilizer P)) t := by
  obtain ⟨t, ht⟩ := positive_atom P
  let H := stabilizer P
  have const (x : G) (hx : x-t ∈ H) : P.weights x = P.weights t := by
    simpa using (invariant_mass hx x).symm
  have zero (x : G) (hx : x-t ∉ H) : P.weights x = 0 := by
    apply le_antisymm _ (P.weights_nonneg x)
    exact le_of_not_gt fun h => hx (hd x t h ht)
  let law := translate (subgroupLaw H) t
  have hv : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have prop (x : G) : P.weights x = law.weights x * ((Nat.card H : ℝ) * P.weights t) := by
    by_cases hc : x-t ∈ H
    · rw [const x hc]
      change _ = (subgroupLaw H).weights (x-t) * _
      rw [subgroupLaw_weight, ite_eq_left hc]
      field_simp
    · rw [zero x hc]
      change _ = (subgroupLaw H).weights (x-t) * _
      rw [subgroupLaw_weight, ite_eq_right hc, zero_mul]
  have total : (Nat.card H : ℝ) * P.weights t = 1 := by
    have ht' := P.total_of_fintype
    calc
      _ = ∑ x, law.weights x * ((Nat.card H : ℝ) * P.weights t) := by rw [← Finset.sum_mul, law.total_of_fintype, one_mul]
      _ = 1 := by simpa only [← prop] using ht'
  refine ⟨t, ?_⟩
  ext x
  simpa only [total, mul_one] using prop x

/-- Zero Ruzsa distance forces both laws to be uniform on cosets of one subgroup. -/
theorem zeroDistance_structure (P Q : StdSimplex ℝ G) (h : ruzsaDistance P Q = 0) :
    ∃ (H : AddSubgroup G) (s t : G), P = translate (subgroupLaw H) s ∧ Q = translate (subgroupLaw H) t := by
  have hp := entropy_convolve_ge Q P
  rw [convolve_comm Q P] at hp
  have hq := entropy_convolve_ge P Q
  unfold ruzsaDistance at h
  have eqP : entropy (convolve Q P) = entropy P := by rw [convolve_comm]; linarith
  have eqQ : entropy (convolve P Q) = entropy Q := by linarith
  have leQ := stabilizer_le_of_pairs (P := P) (Q := Q) (fun _ _ => support_difference eqQ)
  have leP := stabilizer_le_of_pairs (P := Q) (Q := P) (fun _ _ => support_difference eqP)
  obtain ⟨s,hs⟩ := uniform_of_invariant (P := P) (fun _ _ hx hy => leP (support_difference eqQ hx hy))
  obtain ⟨t,ht⟩ := uniform_of_invariant (P := Q) (fun _ _ hx hy => leQ (support_difference eqP hx hy))
  exact ⟨stabilizer P,s,t,hs,(le_antisymm leQ leP).symm ▸ ht⟩

end
end MartonPFR

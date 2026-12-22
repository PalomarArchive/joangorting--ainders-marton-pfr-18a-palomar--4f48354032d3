module

public import MartonPFR.SharedLabel


@[expose] public section

open Convexity
open scoped Classical

namespace MartonPFR.BinaryRows
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]
variable {n : Nat} (w : StdSimplex ℝ G) (F : G → StdSimplex ℝ G)

omit [AddCommGroup G] in
theorem shared_bare_map {ι : Type} [Fintype ι] (f : (Fin n → G) → ι) :
    (sharedTuple n w F).map (fun x => f (Fin.tail x)) = mixture w (fun c => (powerLaw n (F c)).map f) := by
  rw [sharedTuple,← StdSimplex.map_comp]
  change (joint w _).map (fun z => f z.2) = _
  exact (map_joint w (fun c => powerLaw n (F c)) (fun _ x => f x))

theorem shared_unit (i : Fin n) (sym : ∀ c, translate (F c) c = F c) (τ : StdSimplex ℝ G → ℝ) :
    (sharedSample τ n w F).center #[2*(2^i.val)] = cyclicS w F / 2 := by
  rw [shared_center,singleton_entropy]
  have E : (scalar (2*2^i.val) : (Fin (n+1) → G) → G) = fun x => Fin.tail x i := by
    funext x
    conv_lhs => rw [← Fin.cons_self_tail x]
    exact (scalar_even _ _ _).trans (scalar_unit i _)
  rw [E,shared_bare_map (f := fun x => x i)]
  have he (c : G) : (powerLaw n (F c)).map (fun x => x i) = F c := input_coordinate (fun _ => F c) i
  simp only [he,cyclicS,sym]
  rw [show #[2*2^i.val].size = 1 from rfl, Nat.cast_one,one_mul]
  ring

theorem shared_drop (p : Array Nat) :
    average w (fun c => entropyOf (powerLaw n (F c)) p) ≤ entropyOf (sharedTuple n w F) (evenRows p) := by
  let e := bareEquiv (G := G) p
  have E : e ∘ (observation (evenRows p) : (Fin (n+1) → G) → _) =
      fun x => observation p (Fin.tail x) := by
    funext x
    change bareEquiv p (observation (evenRows p) x) = observation p (Fin.tail x)
    conv_lhs => rw [← Fin.cons_self_tail x]
    exact bare_eq p _ _
  have H := entropy_map_injective ((sharedTuple n w F).map (observation (evenRows p))) e e.injective
  rw [← StdSimplex.map_comp,E,shared_bare_map] at H
  exact (entropy_mixture w (fun c => (powerLaw n (F c)).map (observation p))).trans_eq H

end
end MartonPFR.BinaryRows

/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Portions adapted from MIT-licensed work by Ali Uyar (2026) and Abdul Rahim Iqbal (2026).
-/
module

public import MartonPFR.PureKLBootstrap
public import MartonPFR.CertKL.Chain
public import MartonPFR.CertInner.Curve

@[expose] public section

namespace MartonPFR

/-- Final machine-checked universal KL-divergence bound `c_KL ≤ 15915751 / 4000000 = 3.97893775`. -/
theorem universal_kl_bound : UniversalKL ((15915751 : ℝ) / 4000000) :=
  MartonPFR.CertKL.universal_kl_final MartonPFR.CertInner.pure_kl_curve_licensed

end MartonPFR

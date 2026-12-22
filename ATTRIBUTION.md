# Attribution and Upstream Provenance

This repository is released under the MIT License (`LICENSE`) and builds on the
following MIT-licensed upstream developments:

1. **Ali Uyar (`[U2026]`):**
   - Repository: `https://github.com/aliuyar1234/verified-math-bounds`
   - Pinned commit: `8dd05667fb41961e08e6562cc48aeb86dd6550fd` (`131-marton-pfr-exponent`)
   - License: MIT (`Copyright (c) 2026 Ali Uyar`)
   - Contribution adapted: Core Lean 4 Shannon-entropy, Marton/PFR, witness, and covering
     library (originally proving `C_18 <= 312380397 / 62500000 = 4.998086352`), ported to
     Lean `v4.36.0` `module` syntax and extended with our pure-`Nat` kernel-checked
     certificate verification layer (`AccTree`, `LookupTree`, `FastStage`,
     `FastCodeCheck`, `PureKLBootstrap`, `OrdinaryEntropy.singletons`).

2. **Abdul Rahim Iqbal / Rahim Iqbal (`[Iqb2026w]`):**
   - Repository: `https://github.com/abdulrahimiqbal/verified-world-records`
   - Pinned commit: `fb71e95b47a51594e62729e0c6c56f0f63973913` (`examples/pfr_18a_ub_498229`)
   - License: MIT (`Copyright (c) 2026 Rahim Iqbal`)
   - Contribution adapted: Exact-Q diagram verification conventions and **159 inner
     cyclic rational identities** (`MartonPFR/CertInner/Branches0..19`, `Curve.lean`,
     `86,936` positive integer multipliers) retained, pruned by transitive closure, and
     reindexed directly from Iqbal's 172 upstream `kl_curve` inner identities (retaining
     their exact bounds, denominators, rows, and positive weights; originally part of
     an external rational certificate for `C_18 <= 4.982289831`).
   - Distinction of newly synthesized components: The **57 outer KL descent steps**
     (`MartonPFR/CertKL/Step0..56`, `Chain.lean`, `16,547` positive integer multipliers;
     `0` KL result bounds identical to upstream), obtained by transplanting ordinary
     Shannon-entropy configurations into the KL descent menu and eliminating the
     common-family bootstrap from the final proof closure, together with the Lean
     `v4.36.0` `module` port and pure-`Nat` kernel-checked certificate verification
     infrastructure, are newly synthesized in this work by Anders Houlberg (2026).

3. **Foundational Background:**
   - W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture of Marton*,
     `arXiv:2311.05762`.
   - Terence Tao, `teorth/optimizationproblems`, `constants/18a.md`.

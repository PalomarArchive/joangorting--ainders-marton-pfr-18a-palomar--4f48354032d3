# Marton's Conjecture (PFR) Constant `18a`: `C_18 ≤ 19915751 / 4000000 < 4.979`

Machine-checked Lean `v4.36.0` (`module`-compliant) proof of the upper bound

$$C_{18} \le \frac{19915751}{4000000} = 4.97893775 < \frac{4979}{1000} = 4.979$$

for Marton's conjecture / the Polynomial Freiman–Ruzsa theorem over $\mathbb{F}_2^n$
(constant `18a` in Terence Tao's [`optimizationproblems`](https://github.com/teorth/optimizationproblems/blob/main/constants/18a.md) database).

## Main Theorems (`Challenge.lean` / `Solution.lean`)

- `MartonPFR18a.marton_covering_18a`: For every $n \in \mathbb{N}$, nonempty finite $A \subseteq \mathbb{F}_2^n$, and $K \in \mathbb{R}$ with $|A + A| \le K |A|$, there exist an $\mathbb{F}_2$-subspace $H \le \mathbb{F}_2^n$ with $|H| \le |A|$ and $T \subseteq \mathbb{F}_2^n$ with $A \subseteq T + H$ and $|T| \le 2 K^{19915751 / 4000000}$.
- `MartonPFR18a.marton_covering_lt_4979`: Rounded corollary $|T| \le 2 K^{4979 / 1000}$.

Both declarations use only Mathlib definitions in `Challenge.lean` (`50` lines, `4` Mathlib-only imports), zero `sorry` in `Solution`, zero `native_decide`/`ofReduceBool`/`unsafe`/`partial`/`extern`, and strictly the three standard axioms `[propext, Classical.choice, Quot.sound]`.

## Proof & Certificate Architecture

1. **Zero-Common-Bootstrap Exact-$\mathbb{Q}$ Certificate (`216` identities, `103,483` positive integer multipliers):**
   - **57 newly synthesized outer KL descent steps** (`MartonPFR/CertKL/Step0..56`, `Chain.lean`, `16,547` positive multipliers; `0` KL result bounds identical to upstream): obtained by transplanting ordinary Shannon-entropy configurations into the KL-mode LP menu (`kl_trial = 3982037 / 1000000`), descending directly from the elementary bound $b_0 = 16$ to $c_{\mathrm{KL}} \le 15915751 / 4000000 = 3.97893775$ with no common-family bootstrap in the final proof dependency chain.
   - **159 retained, pruned, and reindexed inner cyclic rational identities** (`MartonPFR/CertInner/Branches0..19`, `Curve.lean`, `86,936` positive multipliers; max inner contraction ratio $\approx 0.9999873936 \le 99999/100000$): adapted directly (including their exact bounds, denominators, rows, and positive integer weights) by transitive-closure pruning and index remapping from the 172 upstream `kl_curve` inner identities of Abdul Rahim Iqbal (`[Iqb2026w]`, MIT).
2. **Pure-`Nat` Kernel-Checked Verification Layer (`AccTree`, `LookupTree`, `FastStage`, `FastCodeCheck`, `PureKLBootstrap`, `OrdinaryEntropy.singletons`):**
   - Uses a formally proved pure-`Nat` binary-tree sparse accumulator (`AccTree`), balanced `LookupTree` lookups, contiguous bit-run unpacking (`unpackRuns`), singleton-block compression, and `List`-based array equality (`arrEq`) checked directly inside Lean's kernel via `decide +kernel` (zero `native_decide`, zero `ofReduceBool`).

## Building & Checking

```bash
lake --wfail build MartonPFR Solution
```

Comparator configuration: `comparator.json` (checks `MartonPFR18a.marton_covering_18a` and `MartonPFR18a.marton_covering_lt_4979` with permitted axioms `["propext", "Quot.sound", "Classical.choice"]`).

## License & Attribution

Released under the MIT License (`LICENSE`; see `ATTRIBUTION.md` for full commit-pinned provenance).

- **Ali Uyar (`[U2026]`, MIT):** Core Lean 4 Shannon-entropy, Marton/PFR, witness, and covering library adapted from [`aliuyar1234/verified-math-bounds`](https://github.com/aliuyar1234/verified-math-bounds/tree/8dd05667fb41961e08e6562cc48aeb86dd6550fd/131-marton-pfr-exponent) (commit `8dd05667fb41961e08e6562cc48aeb86dd6550fd`, originally proving $C_{18} \le 312380397/62500000 = 4.998086352$), ported to Lean `v4.36.0` `module` mode and extended with our pure-`Nat` kernel verification layer.
- **Abdul Rahim Iqbal / Rahim Iqbal (`[Iqb2026w]`, MIT):** Exact-$\mathbb{Q}$ diagram verification conventions and the 159 inner cyclic rational identities (pruned by transitive closure and reindexed from the 172 upstream inner identities, retaining their exact bounds, denominators, rows, and 86,936 positive weights) adapted from [`abdulrahimiqbal/verified-world-records`](https://github.com/abdulrahimiqbal/verified-world-records/tree/fb71e95b47a51594e62729e0c6c56f0f63973913/examples/pfr_18a_ub_498229) (commit `fb71e95b47a51594e62729e0c6c56f0f63973913`, external rational certificate $C_{18} \le 4.982289831$). Our 57 outer KL descent steps (`16,547` positive multipliers) and Lean `v4.36.0` kernel-checked verification infrastructure are newly synthesized.
- **Background:** W. T. Gowers, B. Green, F. Manners, and T. Tao, *On a conjecture of Marton* (`arXiv:2311.05762`); T. Tao, `teorth/optimizationproblems` (`constants/18a.md`).

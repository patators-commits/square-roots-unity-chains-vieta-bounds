# Vieta-Jumping Representation Formula and Infinite Chebyshev Collision Exclusion for Mutual Square-Roots-of-Unity Chains

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634340.svg)](https://doi.org/10.5281/zenodo.25634340)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization for $\mathcal{A}(n) = \{1 \le a < n : n \mid a^2 - 1 \land a \mid n^2 - 1\}$ (`arXiv:2603.17434`, `FormalConjectures/Arxiv/2603.17434/SquareRootsOfUnityChains.lean`), proving the exact Vieta-Chebyshev representation formula $|\mathcal{A}(n)| = 2 + |R(n)|$ (`∀ n ≥ 3`), the global Chebyshev non-collision equivalence for $|\mathcal{A}(n)| \le 3$, the infinite collision-exclusion family $X_3(u) \neq X_{4s+1}(v)$ (`∀ u, v ≥ 3, s ≥ 1`), and exact sharpness $|\mathcal{A}(8)| = 3$.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`SquareRootsUnityChains.card_formula`** — `(A n).card = 2 + (R n).card` for all `n ≥ 3`.
2. **`SquareRootsUnityChains.card_A_le_three_iff`** — `(∀ n : ℕ, (A n).card ≤ 3) ↔ (∀ u v r s : ℕ, 3 ≤ u → 3 ≤ v → 3 ≤ r → r < s → X u r ≠ X v s)`.
3. **`SquareRootsUnityChains.no_collision_3_4s1`** — `X u 3 ≠ X v (4 * s + 1)` for all `u ≥ 3`, `v ≥ 3`, `s ≥ 1`.
4. **`SquareRootsUnityChains.sharp_eight_and_uniform_lower_bound`** — `(A 8).card = 3 ∧ ∀ C : ℕ, (∀ n : ℕ, (A n).card ≤ C) → 3 ≤ C`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `SquareRootsUnityChains/Defs.lean` — shared definitions (`A`, `X`, `R`) matching `FormalConjectures`.
- `SquareRootsUnityChains/Core.lean` — complete machine-checked proof (`0 sorry`, `0 native_decide`).
- `SquareRootsUnityChains.lean` — top-level library module.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

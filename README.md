# Reversible dynamics of composites of any number of regular polygon systems

[![Lean CI](https://github.com/Freeky7819/r42-polygons-k/actions/workflows/lean.yml/badge.svg)](https://github.com/Freeky7819/r42-polygons-k/actions/workflows/lean.yml)

**Result.** Let A_1, …, A_k (any k ≥ 1) be regular polygon state spaces (generalized probabilistic
theories) with n_1, …, n_k ≥ 4 vertices; different sizes are allowed. For *every* composite K with
P_k ⊆ K ⊆ X_k — from the pure product vertices P_k to the maximal tensor product X_k, with no convexity
or closedness assumed — every reversible linear map g of K (g(K) = K) has the form

  g = (R_1 ⊗ … ⊗ R_k) ∘ π,  R_j ∈ D_{n_j},  π a permutation of factors of equal size.

No reversible map correlates the systems. For two triangles (n = 3, classical) this fails; the
repository proves that as a negative control.

The two theorems (`euclidean_bound`, `reversible_local`) and the negative control
(`Triangle.negative_control`) are machine-checked in **Lean 4.19.0 + Mathlib v4.19.0**, with no
`sorry` and only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. The statements were
committed before any proof existed and were not changed afterwards.

## Context

This addresses the residual of IQOQI Open Quantum Problem 42 / Open Quantum Problems entry **F12**
left open after issue #131 (two polygons): *"The residual keeps composites of three or more polygons
open."* (editor, 15 December 2026). Prior results:

- Gross, Müller, Colbeck, Dahlsten (2010): boxworld, maximal tensor product.
- Al-Safi, Richens (2015): even polygons and identical odd polygons, maximal tensor product.
- Blore (2026, F12 #101): hypercubes [−1,1]^d, any number, every composite; Lean.
- Žakelj (2026, F12 #131): two regular polygons n, m ≥ 4, every composite; Lean.

This repository extends the "every composite" statement to any number of regular polygons, of
mixed sizes, all n_j ≥ 4.

## Key idea

The two-polygon proof used a weighted norm ⟨M,M⟩_H ≤ 3^k. That bound is **false** for k ≥ 3: three
decagons give 16 + 5√5 > 27 (`numerics/`). The proof instead uses the plain Euclidean norm in the
self-dual coordinates (vertex radius √sec(π/n)):

  ‖M‖² ≤ ∏_j (1 + sec(π/n_j)) on X_k, with equality exactly on P_k,

proved by induction over the factors from a one-polygon moment lemma. Because vertices and extreme
effects then have equal length and equal second moments, a Cauchy–Schwarz/Jensen chain forces every
reversible g to permute P_k; a linear-dependence (fibre) lemma then gives the local form.

## Contents

| path | content |
|---|---|
| `PROOF.md` | written proof |
| `lean/` | Lean 4 project: frozen definitions and statements (`R42Defs.lean`, `R42Statements.lean`), proof modules, negative control (`Triangle.lean`) |
| `numerics/` | exact check of the three-decagon counterexample to the weighted bound, LP checks of the Euclidean bound |
| `RELATED_WORK.md` | literature search and its scope |
| `AI_USE.md` | how AI systems were used |

## Reproducing

Run from the repository root with Bash, elan and Python 3. Elan reads `lean/lean-toolchain`.
Lake builds missing dependencies from source if the Mathlib cache is unavailable.

```bash
set -eo pipefail
cd lean
python3 ../ci/check_statements.py
lake exe cache get || echo "Continuing without the Mathlib cache"
lake build
lake env lean ../ci/Audit.lean | python3 ../ci/check_axioms.py
cd ..
```

For the numerical checks, run these commands from the repository root.

```bash
python3.11 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python numerics/checks.py
```

An independent rebuild from a fresh Lean 4.19.0 / Mathlib v4.19.0 installation (Linux) completed in
56 s for the 19 project modules, with no warnings and the axiom output above.

## Author

Damjan Žakelj. See `AI_USE.md`.

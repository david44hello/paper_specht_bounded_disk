# Specht's (1965) Zero-Location Problem Solved for Hermite and Laguerre Polynomials

Lean 4.37.1 formalization of all main theorems and corollaries of the paper *Specht's (1965) Zero-Location Problem Solved for Hermite and Laguerre Polynomials* by Dave Goel ([doi:10.5281/zenodo.25627840](https://doi.org/10.5281/zenodo.25627840); version 1: [doi:10.5281/zenodo.25627841](https://doi.org/10.5281/zenodo.25627841)), using theorem numbers from version 1.

## What is in this repository

- [`lean/`](lean/) — Complete Lean 4.37.1 formalization proving Theorems 1.1 and 1.4 and Corollaries 1.2 and 1.5 unconditionally from Lean's three standard axioms, with no external results assumed, together with `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `formalization.yaml`, and `CLAIM_MAP.tsv`. The guide in the [`lean` folder](lean/README.md) explains the exact scope and verification commands.
- [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE) — Apache License, Version 2.0.

## Quick check

```bash
cd lean
bash scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE).

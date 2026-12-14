# Extremal Uniform (ℓ₁, ℓ₂)-Intersecting Families Have ℓ₁ = ℓ₂ Unless n = 5

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24878120](https://doi.org/10.5281/zenodo.24878120)  
**Source Problem:** [arXiv:2210.11858](https://arxiv.org/abs/2210.11858)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Marmor proved that a k-uniform family (A₁, …, Aₘ) of distinct subsets of an n-element set in which consecutive members meet in ℓ₁ points and all other pairs meet in ℓ₂ points has m ≤ n. Extremal families (m = n) with ℓ₁ = ℓ₂ are exactly the symmetric designs, and on 5 points there is a sporadic extremal family with (k, ℓ₁, ℓ₂) = (2, 0, 1). Marmor asked (Question 5.1) whether an extremal family with ℓ₁ ≠ ℓ₂ exists for some n ≠ 5. We show that none does: for every n ≥ 3 with n ≠ 5, every extremal k-uniform (ℓ₁, ℓ₂)-intersecting family has ℓ₁ = ℓ₂. The proof uses the first two moments of the point-incidence sums f_w(x) = Σ_{i : x ∈ A_i} w_i. Put a = k − ℓ₂ and d = ℓ₁ − ℓ₂. When 2|d| > a, integrality of f_w on three explicit test vectors forces n = 5. When 2|d| ≤ a, the tridiagonal path form is positive definite, and two Cauchy–Schwarz estimates trap the integer k² − nℓ₂ strictly between two consecutive integers. The main theorem is formalized in Lean and checked independently using only the standard axioms.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 6 Lean modules (1,172 lines total), including the 122-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (122 lines, SHA-256 `d84180ccd19fda9b…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `MarmorQ51.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `MarmorQ51.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `MarmorQ51.PathIntersecting` | (ℓ₁, ℓ₂)-intersecting family (Marmor, Definition 1.5(3)) |
| `MarmorQ51.IsExtremalFamily` | Extremal family: n pairwise distinct k-subsets of an n-set that are (ℓ₁, ℓ₂)-intersecting (m = n in Marmor, Theorem 1.7) |
| `MarmorQ51.ExceptionalFamilyExists` | Existence statement of Question 5.1: an extremal family with ℓ₁ ≠ ℓ₂, n ≥ 3, n ≠ 5 |
| `MarmorQ51.weightSum` | S(w) = Σ_i w_i |
| `MarmorQ51.incidenceSum` | Point-incidence sum f_w(x) = Σ_{i : x ∈ A_i} w_i |
| `MarmorQ51.pathQuad` | Path quadratic form q(w) = a Σ w_i² + 2d Σ w_i w_{i+1} |
| `MarmorQ51.param_bounds` | Parameter bounds (2.1): a = k − ℓ₂ ≥ 1, 2a ≤ n, d = ℓ₁ − ℓ₂ ≠ 0 |
| `MarmorQ51.sum_incidenceSum` | First moment identity in (2.2): Σ_x f_w(x) = k S(w) |
| `MarmorQ51.sum_incidenceSum_sq` | Second moment identity in (2.2): Σ_x f_w(x)² = q(w) + ℓ₂ S(w)² |
| `MarmorQ51.hypermetric_bound` | Lemma 2 (discrete hypermetric bound (2.3)) |
| `MarmorQ51.block_inequality` | Block-vector inequality (3.3): r a ≥ (2r − 1) e |
| `MarmorQ51.no_exceptional_large_ratio` | Proposition 3 (the indefinite range 2|d| > a is impossible when n ≠ 5) |
| `MarmorQ51.pathQuad_eq_sos` | Sum-of-squares identity (4.1) |
| `MarmorQ51.exists_dual_weights` | Dual weight vector w* with f_{w*} ≡ 1 |
| `MarmorQ51.upper_bound_N` | Upper bound (4.3), in the form n·N ≤ n·θ − 2d |
| `MarmorQ51.no_exceptional_small_ratio` | Proposition 4 (positive-definite range 2|d| ≤ a is impossible) |
| `MarmorQ51.no_exceptional_family` | Theorem 1 |
| `MarmorQ51.main_target` | Negative answer to Marmor's Question 5.1 (answer = false) |

**Scope:** Proves MarmorQ51.main_target with MarmorQ51.answer = false, i.e. ¬ MarmorQ51.ExceptionalFamilyExists: there are no natural numbers n, k, l₁, l₂ and no A : Fin n → Finset (Fin n) with 3 ≤ n, n ≠ 5, l₁ ≠ l₂, A injective, every A i of cardinality k, and PathIntersecting A l₁ l₂ (for all i ≠ j, |A i ∩ A j| = l₁ if i + 1 = j or j + 1 = i, and l₂ otherwise). Independently verified via math-check using only the standard Lean axioms (propext, Classical.choice, Quot.sound).

**Mechanization boundary:** The complete main result, Theorem 1 (no extremal k-uniform (ℓ₁, ℓ₂)-intersecting family with ℓ₁ ≠ ℓ₂ exists for any n ≥ 3 with n ≠ 5), is formalized in Lean as MarmorQ51.main_target and verified independently using only the standard axioms, including every intermediate step: the parameter bounds, the moment identities, the discrete hypermetric bound, both regime propositions, and the Cauchy–Schwarz trapping argument. Prose-only content in the Research Note is limited to context: the historical remarks on Fisher, Bose and Marmor, the observation that the n = 5 family attains the parameters a = 1, d = −1, and the remark linking Lemma 2 to the Deza–Kelly hypermetric inequalities.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=6 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `d84180ccd19fda9b…`, `Defs.lean` `656d45ed2845a111…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/marmor-path-intersecting-families
cd marmor-path-intersecting-families
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms MarmorQ51.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Hypermetric.lean`](Hypermetric.lean), [`Moments.lean`](Moments.lean), [`PositiveDefinite.lean`](PositiveDefinite.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_marmor_path_intersecting_families,
  author       = {Linh V. H. Le},
  title        = {Extremal Uniform (ℓ₁, ℓ₂)-Intersecting Families Have ℓ₁ = ℓ₂ Unless n = 5},
  year         = {2026},
  doi          = {10.5281/zenodo.24878120},
  url          = {https://doi.org/10.5281/zenodo.24878120}
}
```

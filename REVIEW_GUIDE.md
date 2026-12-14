# Review guide: Extremal Uniform (ℓ₁, ℓ₂)-Intersecting Families Have ℓ₁ = ℓ₂ Unless n = 5

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24878120](https://doi.org/10.5281/zenodo.24878120)
- **Source problem:** [arXiv:2210.11858](https://arxiv.org/abs/2210.11858)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 122 | `d84180ccd19fda9bece4fbd0bf363711d8a307e3732ee4f3b94effa80defa22a` |
| [`Defs.lean`](Defs.lean) | 58 | `656d45ed2845a111fce292752883eceaf3752a4d65e81441c279fa7fe582882b` |
| [`comparator.json`](comparator.json) | 15 | `3b742c67dd20a2767efe006678c5075618c1c6d37b02d31087ebce3ee4a8e4b7` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `MarmorQ51.main_target`
- **Exported answer/definition(s):** `MarmorQ51.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Marmor Question 5.1 — Standalone Challenge Specification

Standalone Lean 4.35.0 challenge for **Question 5.1** of:

> Avichai Marmor, *Tight Lower Bound for Pattern Avoidance and Symmetric Functions*,
> Israel Journal of Mathematics 270 (2025), 337–356 (`arXiv:2210.11858`, Section 5.1).

> **Question 5.1.** Is there a uniform `(ℓ₁, ℓ₂)`-intersecting [extremal] family with
> `ℓ₁ ≠ ℓ₂` and `n ≠ 5`?

## Mathematical Model and Notation Dictionary

- Ground set `[n] = {1, …, n}` is modeled as `Fin n` (0-indexed `{0, …, n - 1}`).
- An ordered family `F = (A_1, …, A_m)` of subsets of `[n]` is modeled as
  `A : Fin m → Finset (Fin n)`. Shifting indices by `1` preserves `|i - j|`.
- `PathIntersecting A l₁ l₂`: Definition 1.5(3) (`(ℓ₁, ℓ₂)`-intersecting), stating that
  for all `i ≠ j`, `|A_i ∩ A_j| = ℓ₁` when `|i - j| = 1` and `|A_i ∩ A_j| = ℓ₂` when
  `|i - j| ≥ 2`.
- `IsExtremalFamily n k l₁ l₂ A`: an extremal family achieving equality `m = n` in
  Theorem 1.7 — `n` distinct `k`-subsets of `[n]` forming an `(ℓ₁, ℓ₂)`-intersecting
  family (Section 5.1).
- `ExceptionalFamilyExists`: the existence proposition of Question 5.1 — an extremal
  `k`-uniform `(ℓ₁, ℓ₂)`-intersecting family on `[n]` with `ℓ₁ ≠ ℓ₂` and `n ≠ 5`.
  The condition `3 ≤ n` excludes `n ≤ 2`, where no pair of indices satisfies `|i - j| ≥ 2`
  so `ℓ₂` would be unconstrained and `ℓ₁ ≠ ℓ₂` would hold vacuously.
- `answer : Bool` and `main_target`: resolves the open yes/no question by providing
  `answer = true` with a proof of `ExceptionalFamilyExists`, or `answer = false` with
  a proof of `¬ ExceptionalFamilyExists`.
-/

namespace MarmorQ51

/-- A family `A = (A_0, …, A_{m-1})` of subsets of `Fin n` is `(l₁, l₂)`-intersecting
(Marmor, `arXiv:2210.11858`, Definition 1.5(3)) if for all distinct indices `i ≠ j`,
`|A_i ∩ A_j| = l₁` whenever `|i - j| = 1` and `|A_i ∩ A_j| = l₂` whenever `|i - j| ≥ 2`. -/
def PathIntersecting {m n : ℕ} (A : Fin m → Finset (Fin n)) (l₁ l₂ : ℕ) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    (A i ∩ A j).card = if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then l₁ else l₂

/-- An ordered family `A : Fin n → Finset (Fin n)` is an extremal `k`-uniform
`(l₁, l₂)`-intersecting family (achieving equality `m = n` in Marmor, `arXiv:2210.11858`,
Theorem 1.7 and Section 5.1) if the `n` sets are pairwise distinct, each has cardinality `k`,
and `A` is `(l₁, l₂)`-intersecting. -/
def IsExtremalFamily (n k l₁ l₂ : ℕ) (A : Fin n → Finset (Fin n)) : Prop :=
  Function.Injective A ∧
  (∀ i : Fin n, (A i).card = k) ∧
  PathIntersecting A l₁ l₂

/-- The existence statement of Marmor (`arXiv:2210.11858`, Section 5.1, Question 5.1):
there exists an extremal `k`-uniform `(l₁, l₂)`-intersecting family of `n` distinct
subsets of `[n]` with `l₁ ≠ l₂` and `n ≠ 5`, where `3 ≤ n` ensures that both
`|i - j| = 1` and `|i - j| ≥ 2` index pairs exist. -/
def ExceptionalFamilyExists : Prop :=
  ∃ (n k l₁ l₂ : ℕ) (A : Fin n → Finset (Fin n)),
    3 ≤ n ∧ n ≠ 5 ∧ l₁ ≠ l₂ ∧ IsExtremalFamily n k l₁ l₂ A

/-- Truth value resolving Marmor (`arXiv:2210.11858`, Section 5.1, Question 5.1):
`true` if an exceptional extremal family exists (`n ≥ 3`, `n ≠ 5`, `l₁ ≠ l₂`),
`false` otherwise. -/
def answer : Bool := sorry

/-- Positive witness from Marmor (`arXiv:2210.11858`, Section 5.1, Equation (1)):
the sporadic 5-set family `{{1,2}, {3,4}, {1,5}, {2,3}, {1,4}}` is an extremal
`2`-uniform `(0, 1)`-intersecting family on `Fin 5`, confirming why `n ≠ 5` is needed. -/
theorem sanity_exceptional_five_family :
    ∃ A : Fin 5 → Finset (Fin 5), IsExtremalFamily 5 2 0 1 A := by
  sorry

/-- Positive witness from Marmor (`arXiv:2210.11858`, Section 5.1):
for every `n`, the singleton family `A_i = {i}` is an extremal `1`-uniform
`(0, 0)`-intersecting family (tightness of Theorem 1.7 when `l₁ = l₂`). -/
theorem sanity_singleton_family (n : ℕ) :
    IsExtremalFamily n 1 0 0 (fun i : Fin n => {i}) := by
  sorry

/-- Boundary check explaining why `3 ≤ n` is required in `ExceptionalFamilyExists`:
at `n = 2`, no pair of indices has `|i - j| ≥ 2`, so `l₂` is unconstrained and
the singleton family trivially satisfies `IsExtremalFamily 2 1 0 1`. -/
theorem sanity_n2_unconstrained_l2 :
    IsExtremalFamily 2 1 0 1 (fun i : Fin 2 => {i}) := by
  sorry

/-- Negative check (smallest case of Marmor's `n ≤ 16` search, Section 5.1):
no extremal `k`-uniform `(l₁, l₂)`-intersecting family on `Fin 3` satisfies `l₁ ≠ l₂`. -/
theorem sanity_no_exceptional_n3 :
    ¬ ∃ (k l₁ l₂ : ℕ) (A : Fin 3 → Finset (Fin 3)),
      l₁ ≠ l₂ ∧ IsExtremalFamily 3 k l₁ l₂ A := by
  sorry

/-- Normalization check (Marmor, `arXiv:2210.11858`, Definition 1.5(3)):
`PathIntersecting A l₁ l₂` is equivalent to the two-clause integer-distance condition
`|i - j| = 1 → |A_i ∩ A_j| = l₁` and `|i - j| ≥ 2 → |A_i ∩ A_j| = l₂`. -/
theorem sanity_pathIntersecting_iff {m n : ℕ} (A : Fin m → Finset (Fin n)) (l₁ l₂ : ℕ) :
    PathIntersecting A l₁ l₂ ↔
      (∀ i j : Fin m, Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 → (A i ∩ A j).card = l₁) ∧
      (∀ i j : Fin m, 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) → (A i ∩ A j).card = l₂) := by
  sorry

/-- Consistency check (Marmor, `arXiv:2210.11858`, Section 3, Observation 3.1):
any `k`-uniform `(l₁, l₂)`-intersecting family of `m ≥ 4` sets satisfies `2 * l₂ ≤ l₁ + k`. -/
theorem sanity_observation_3_1 {m n k l₁ l₂ : ℕ} (hm : 4 ≤ m)
    (A : Fin m → Finset (Fin n))
    (hunif : ∀ i : Fin m, (A i).card = k)
    (hpath : PathIntersecting A l₁ l₂) :
    2 * l₂ ≤ l₁ + k := by
  sorry

/-- Main target (Marmor, `arXiv:2210.11858`, Section 5.1, Question 5.1):
decide whether there exists an extremal `k`-uniform `(l₁, l₂)`-intersecting family
of `n` distinct subsets of `[n]` with `3 ≤ n`, `n ≠ 5`, and `l₁ ≠ l₂`. -/
theorem main_target :
    if answer then ExceptionalFamilyExists else ¬ ExceptionalFamilyExists := by
  sorry

end MarmorQ51
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves MarmorQ51.main_target with MarmorQ51.answer = false, i.e. ¬ MarmorQ51.ExceptionalFamilyExists: there are no natural numbers n, k, l₁, l₂ and no A : Fin n → Finset (Fin n) with 3 ≤ n, n ≠ 5, l₁ ≠ l₂, A injective, every A i of cardinality k, and PathIntersecting A l₁ l₂ (for all i ≠ j, |A i ∩ A j| = l₁ if i + 1 = j or j + 1 = i, and l₂ otherwise). Independently verified via math-check using only the standard Lean axioms (propext, Classical.choice, Quot.sound).
- **Mechanization boundary:** The complete main result, Theorem 1 (no extremal k-uniform (ℓ₁, ℓ₂)-intersecting family with ℓ₁ ≠ ℓ₂ exists for any n ≥ 3 with n ≠ 5), is formalized in Lean as MarmorQ51.main_target and verified independently using only the standard axioms, including every intermediate step: the parameter bounds, the moment identities, the discrete hypermetric bound, both regime propositions, and the Cauchy–Schwarz trapping argument. Prose-only content in the Research Note is limited to context: the historical remarks on Fisher, Bose and Marmor, the observation that the n = 5 family attains the parameters a = 1, d = −1, and the remark linking Lemma 2 to the Deza–Kelly hypermetric inequalities.
- **Statement divergences from source paper:** Two transparent differences between the Lean formalization and the Research Note: (1) the ground set is modeled as Fin n and the family as A : Fin n → Finset (Fin n), 0-indexed, whereas Theorem 1 is stated for an arbitrary n-element set X with 1-based indices A₁, …, Aₙ (equivalent by relabeling points, and shifting indices by one does not change |i − j|); (2) Proposition 3 is formalized as no_exceptional_large_ratio, which derives False directly from 2|d| > a and n ≠ 5 (with a = k − ℓ₂ and d = ℓ₁ − ℓ₂ as integers) rather than stating the conclusion a = 1, d = −1, n = 5, and the bound (4.3) is formalized in cleared-denominator form n·N ≤ n·θ − 2d over ℤ.

## 3. Proof architecture and module map

Defs.lean fixes the specification (PathIntersecting, IsExtremalFamily, ExceptionalFamilyExists). Moments.lean defines S(w), f_w and the path form q, proves the parameter bounds, the two moment identities over any commutative ring, and the discrete hypermetric bound. Hypermetric.lean evaluates that bound on the vectors (1, −1, 1, 0, …), (1, 1, 1, 0, …) and the block vectors w^(r) to exclude 2|d| > a when n ≠ 5, while PositiveDefinite.lean proves the sum-of-squares identity, invertibility of w ↦ f_w over ℚ, and the two Cauchy–Schwarz bounds that trap N = k² − nℓ₂ strictly between consecutive integers when 2|d| ≤ a. Solution.lean splits on the regime and closes main_target.

Total Lean source: **6 modules** (**1,172 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 122 | Marmor Question 5.1 — Standalone Challenge Specification — `PathIntersecting` (L43), `IsExtremalFamily` (L51), `ExceptionalFamilyExists` (L60), `answer` (L67), `sanity_exceptional_five_family` (L72), `sanity_singleton_family` (L79), +5 more |
| [`Defs.lean`](Defs.lean) | 58 | Marmor Question 5.1 — Shared Definitions — `PathIntersecting` (L37), `IsExtremalFamily` (L45), `ExceptionalFamilyExists` (L54) |
| [`Hypermetric.lean`](Hypermetric.lean) | 242 | Hypermetric: Elimination of the Indefinite Regime (`2\|d\| > a`) — `two_d_le_a` (L92), `three_a_sub_two_d_le_n` (L121), `blockVec` (L144), `block_inequality` (L152), `no_exceptional_large_ratio` (L204) |
| [`Moments.lean`](Moments.lean) | 265 | Moments: Incidence Forms, Parameter Bounds, and Discrete Hypermetric Bound — `weightSum` (L36), `incidenceSum` (L40), `adjSum` (L45), `pathQuad` (L49), `param_bounds` (L57), `sum_incidenceSum` (L100), +2 more |
| [`PositiveDefinite.lean`](PositiveDefinite.lean) | 424 | PositiveDefinite: Elimination of the Positive-Definite Regime (`2\|d\| ≤ a`) — `edgeSOS` (L40), `pathQuad_eq_sos` (L62), `edgeSOS_pos_of_ne_zero` (L97), `pathQuad_pos_of_ne_zero` (L146), `incidenceLinearMap` (L168), `exists_dual_weights` (L187), +3 more |
| [`Solution.lean`](Solution.lean) | 61 | Solution: Extremal Uniform `(ℓ₁, ℓ₂)`-Intersecting Families Have `ℓ₁ = ℓ₂` Unless `n = 5` — `answer` (L44), `no_exceptional_family` (L48), `main_target` (L57) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms MarmorQ51.main_target'
```

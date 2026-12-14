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

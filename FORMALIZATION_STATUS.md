# Formalization status

Both unconditional bounds are proved. There are no open mathematical or Lean proof obligations. The package uses rational arithmetic for the trace and integer arithmetic for the determinant. The real spectral and stochastic arguments are independently checked in the mathematical audit. The real eigenvalue formulation is explanatory and is not a Lean dependency. The rational projection identity is formalized separately.

## Exact statements

In namespace `Infinite` the main definitions and theorems have the following signatures.

```lean
def Covers {α : Type} {b : ℕ} (k t : ℕ) (B : Fin b → Finset α) : Prop :=
  (∀ i, (B i).card = k) ∧ ∀ S : Finset α, S.card = t → ∃ i, S ⊆ B i

theorem lower (s : ℕ) (hs : 0 < s) (b : ℕ)
    (B : Fin b → Finset (Fin (45*s)))
    (h : Covers (25*s) 4 B) : 22 ≤ b

theorem lower_general (s : ℕ) (hs : 0 < s) (X : Type) [Fintype X]
    (hv : Fintype.card X = 45*s) (b : ℕ) (B : Fin b → Finset X)
    (h : Covers (25*s) 4 B) : 22 ≤ b

theorem pair_lower (s : ℕ) (hs : 0 < s) (X : Type) [Fintype X] [DecidableEq X]
    (hv : Fintype.card X = 45*s) (b : ℕ) (B : Fin b → Finset X)
    (size : ∀ i, (B i).card = 25*s)
    (pair : ∀ x y, x ≠ y → 6 ≤ (sig B x ∩ sig B y).card) : 22 ≤ b
```

Here `sig B x` filters the block indices by membership of point `x`. The ground type in the general statement need not have a supplied enumeration order. The arbitrary parameter `b` remains in the inequalities until the equality case forces 21. No padding is used.

## Module and reuse inventory

| Module | Results and scope |
| --- | --- |
| [Basic](Infinite/Basic.lean) | `Covers`, finite incidence double count `count`, set extension `extend` |
| [Five](Infinite/Five.lean) | `five` rules out any intersecting signature system on at most five coordinates with uniform frequency and $5n>9k$ |
| [Trace](Infinite/Trace.lean) | `proj_norm`, `pivot`, `mass_bound`, `sharp_trace` for arbitrary finite index types and rational entries with shift six |
| [Incidence](Infinite/Incidence.lean) | `six`, `common`, `minorant`, `intersections`, `gram_row`, `rigidity` |
| [Projection](Infinite/Projection.lean) | `projection` proves unit row sums, symmetry and idempotence of the rational normalization |
| [Groups](Infinite/Groups.lean) | `groups` proves the class sizes, pair intersections, number of signatures and point counts |
| [Moments](Infinite/Moments.lean) | `moments` and `obstruction` for any six signatures of the prescribed sizes and intersections |
| [Lower](Infinite/Lower.lean) | `lower_general`, `lower` via four-set counting |
| [Determinant](Infinite/Determinant.lean) | `det_constant` for integral diagonal matrices with a constant update and clearing weights, `nonsquare`, `quotient_impossible`, `pair_lower` |
| [Infinite](Infinite.lean) | Imports both branches and the projection theorem |

## Verification record

The clean project build compiled all ten modules on Lean 4.19.0. The independent example checks in [Audit.lean](Audit.lean) passed. The audit covers all 37 named definitions and theorems in the nine source modules. The final theorems each depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The proofs have no parameter cutoff, custom axioms, unfilled proofs, native evaluation or external proof oracles.

* [Clean build](evidence/build.log)
* [Theorem types and axiom report](evidence/axioms.log)
* [Dependency revisions and automated checks](evidence/check.log)

The build reuses compiled third-party dependencies. All project modules are rebuilt from source. The archive digest and fresh-extraction run logs are kept outside the archive so the reviewed bytes can remain unchanged.

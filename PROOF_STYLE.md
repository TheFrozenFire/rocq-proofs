# Rocq Proof Style Guide

Conventions for formal verification proofs (`*.v` files) in this repository.

## 1. Theorem Naming

| Suffix | Meaning | When to use |
|---|---|---|
| `_spec` | Specification | Stating the key mathematical property |
| `_correct` | Correctness | Operations produce the expected result |
| `_sound` | Soundness | No false positives (constraints prevent invalid states) |
| `_complete` | Completeness | All valid inputs satisfy the property |
| `_binary` | Binary output | Proving a value is 0 or 1 |
| `_bound` | Range bound | Value bounded by an expression |
| `_distinct` | Distinctness | Elements of a set are pairwise distinct |
| `_unique` | Uniqueness | A representation or decomposition is unique |
| `_preserves` | Preservation | An operation preserves a property |

## 2. Hypothesis Naming

Use descriptive names that indicate what the hypothesis asserts. Never rely on auto-generated names (H0, H1, ...).

| Pattern | Convention | Examples |
|---|---|---|
| Binary | `Ha`, `Hb`, `Hc` | `Ha : is_binary a` |
| Bound | `Hbound`, `Hrange` | `Hbound : 0 <= x < 2^n` |
| Length | `Hlen` | `Hlen : length bits = n` |
| All binary | `Hall`, `Hbin` | `Hall : all_binary bits` |
| Equality | `Heq` | `Heq : a = b` |
| Inequality | `Hneq`, `Hne` | `Hneq : a <> b` |
| Positivity | `Hpos` | `Hpos : 0 < p` |
| Membership | `Hin` | `Hin : In x elements` |
| Modular | `Hmod` | `Hmod : a mod p = b mod p` |

## 3. Proof Structure

### Property proofs (`_spec`, `_correct`)
```rocq
Theorem Property_spec : forall (params : T), ...
  (* hypotheses *)
  hypothesis1 -> hypothesis2 ->
  (* conclusion *)
  property.
Proof.
  intros ... .
  (* algebraic reasoning: lia, ring, or custom tactics *)
Qed.
```

### Enumeration proofs (`_distinct`)
```rocq
Theorem Elements_distinct : forall i j,
  (i < n)%nat -> (j < n)%nat -> i <> j ->
  nth i elements default <> nth j elements default.
Proof.
  intros i j Hi Hj Hne.
  (* case analysis or computation *)
Qed.
```

## 4. Custom Tactics

| Tactic | Purpose |
|---|---|
| `binary_cases` | Exhaustive case split on `is_binary` hypotheses (1-3 vars) |
| `solve_in_mod` | Prove `in_mod (x mod p)` |
| `solve_mod_zero` | Reduce `(a - b) mod p = 0` to `a mod p = b mod p` |
| `solve_mod_self_zero` | Prove `(x - x) mod p = 0` |

## 5. File Organization

Each `.v` file follows this structure:

```rocq
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
(* other imports *)

Require Import RocqProofs.Primitives.
(* domain-specific imports *)

Open Scope Z_scope.

Set Default Proof Using "Type".

(** * Module Title
    Brief description of what this module proves. *)

(** ** Section 1: Definitions *)

(** ** Section 2: Core Lemmas *)

(** ** Section 3: Main Theorems *)
```

- Files whose sections are **type-only** keep `Set Default Proof Using "Type"` (needed for `.vos`).
- Files whose sections carry **hypotheses used selectively** (primality, coprimeness, group laws)
  **omit** the directive and leave a one-line note. A blanket `"Type"` drops used hyps; `"All"`
  attaches unused ones and breaks downstream `rewrite` (harness footgun R115).
- Document the mathematical context in comments above each theorem
- Use `(** * ... *)` for top-level sections and `(** ** ... *)` for subsections.
  Those comments **are** the coverage TOC (`tooling/coverage-toc`). Do not cite a
  hand-written `THEORY.md` from a `.v` file.

## 5.1 Named skips (first-class gaps)

Rocq has no keyword for “we decided not to prove this.”  Comments are
invisible to `Print Assumptions`.  Use:

| Form | Meaning |
|---|---|
| `Definition foo_named : Prop := <claim>.` **unused** | **Refuse.** The harness lists it. Nothing depends on it. |
| `Definition foo_named : Prop := <claim>.` taken as a **hypothesis** | **Weakness.** The consumer is weaker by exactly that Prop. `Print Assumptions` stays Closed. |
| `Definition foo_open_named : Prop := <claim>.` **unused** | **Open target.** Unproved, on-goal. Not a ban. Proving or refuting it is success. |
| `NamedRefuse` constructor | Out of *model* (ROM, PPT, NFS, SHA-in-Rocq) — not a Gallina claim, and not a ban on proving a nearby reduction. |
| `Axiom` / `Admitted` | Load-bearing trust or an open proof. **Not** a refuse. |

Name every skip `*_named` or `Refuse_*`, and every live reduction
`*_open_named`.  A comment that says “stay named”
without one of those identifiers is an anti-pattern (M1).

Do not treat `NamedRefuse` or an unused `*_named` as a reason not to
prove the object-level statement.  Honest closure forbids *stamping a
slogan* on a lemma that did not prove it.  It does not forbid proving
the slogan’s precise form.

Do **not** `Axiom` a refuse: that makes every `Closed under the global
context` claim false.

## 6. Proof Techniques

- `lia` for linear integer arithmetic (primary workhorse)
- `ring` for ring equations
- `nia` for nonlinear integer arithmetic (use sparingly, can be slow)
- `vm_compute` for concrete numeric computations
- `auto` for closing goals with available hypotheses
- **Avoid `simpl` on `bits_to_num`** — use `rewrite bits_to_num_cons` instead
- **Use `apply Z.mul_eq_0 in H` then `lia`** instead of `nia` for integral domain reasoning

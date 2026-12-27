# p-vs-bqp

![CI](https://github.com/Dan13681989/p-vs-bqp/actions/workflows/lean_action_ci.yml/badge.svg)

Formal statements of two complexity-theory conjectures in Lean 4:

- **`p_ne_np : ¬ P_eq_NP`** — P ≠ NP
- **`p_ne_bqp : ¬ P_eq_BQP`** — P ≠ BQP

Both theorems are stated with `sorry`. The file contains **zero axioms** —
the only holes are the two `sorry`s, which are the actual open problems.

## What is concrete

Everything except the two `sorry`s:

| Definition | Model |
|---|---|
| `Problem` | `List Bool → Bool` |
| `InP` | `Turing.TM2ComputableInPolyTime` (Mathlib) |
| `InNP` | poly-time verifier + polynomial witness bound |
| `GateCode` | finite universal gate set: `H`, `CNOT`, `Toffoli` |
| `applyGate`, `applyCircuit` | concrete gate semantics on `Fin n → Bool → ℂ` |
| `acceptProb` | Born-rule acceptance probability, output qubit measured at index `x.length` |
| `IsUniform` | P-uniformity via `TM2ComputableInPolyTime` on `ℕ → QCircuit` |
| `InBQP` | uniform poly-size circuit family, bounded error ≤ 1/3 |

## What is *not* proven

The `sorry`s **are** the conjectures. A proof of `p_ne_np` would settle
P ≠ NP; a proof of `p_ne_bqp` would settle P ≠ BQP — modulo standard
encoding-equivalence arguments (`pairEnc`, `encodeGateCode`, `encodeNatU`
are arbitrary but conventional choices).

This repository is a **test harness**, not a result: it states the problems
with enough precision that a proof can be machine-checked.

## Build

Requires Lean 4 via elan.

    lake update
    lake build

- Toolchain: `leanprover/lean4:v4.35.0` (pinned in `lean-toolchain`)
- Dependency: Qatlib via `lakefile.toml`

## Verify

    grep -n "axiom\|sorry" PVsBqp.lean

You should see only two lines — the two `sorry`s. No `axiom` lines.

## License

MIT — see `LICENSE`.


## Related

- [ULOS-FullFunctional](https://github.com/Dan13681989/ULOS-FullFunctional) — modular OS with quantum-ready modules; this repo provides the formal complexity-theoretic statements backing the quantum-readiness claim.

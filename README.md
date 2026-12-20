# Strong ETH in Chaotic Local Quantum Circuits & Translation-Invariant Clifford Circuits (Lean 4)

Formal verification in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) of both companion manuscripts—strictly on top of Mathlib and the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, zero external-literature hypotheses, and zero `native_decide`.

## Repository Layout

This single Lake repository provides two independent `[[lean_lib]]` libraries—one per paper—sharing one pinned Lean/Mathlib toolchain and one unified `comparator/` lock:

- **`StrongETHCircuits/` (`StrongETHCircuits.lean`)** — Paper I: *Eigenstate Thermalization and Its Failure in Chaotic Local Quantum Circuits*
- **`CliffordETH/` (`CliffordETH.lean`)** — Paper II: *Translation-Invariant Clifford Circuits: Failure of Unique Ergodicity and Classification of Thermalizing Observables*
- **`comparator/`** — Public definitions (`StrongETHDefs.lean`, `CliffordETHDefs.lean`, `ChallengeDefs.lean`), locked headline theorems (`Challenge.lean`), and verified proofs (`Solution.lean`).

## Theorem-to-Lean Map

### Paper I — `StrongETHCircuits`
| Paper Theorem | Locked Lean Declaration | Proof Modules |
|---|---|---|
| Main Theorem 1 (`thm:main1`) | `StrongETHCircuits.main_theorem_cz_failure` | `DimerScarsCZ.lean`, `GeneralCZScars.lean`, `InvolutionIndex.lean`, `NoLocalConservation.lean`, `NoLocalConservationRing.lean` |
| Main Theorem 2 (`thm:main2`) | `StrongETHCircuits.main_theorem_degeneracy_lifted` | `PerturbationAndStrict.lean` |
| Main Theorem 3 (`thm:main3`) | `StrongETHCircuits.main_theorem_sdki_thermalization` | `PinchingCliques.lean`, `MagnetizationAndHolder.lean`, `Rank1Certificate.lean`, `GapAndHolder.lean` |

### Paper II — `CliffordETH`
| Paper Theorem | Locked Lean Declaration | Proof Modules |
|---|---|---|
| Main Theorem 1 (`thm:main_nogo`) | `CliffordETH.main_nogo` | `CartierChevalley.lean`, `StabilizerDoubling.lean` |
| Main Theorem 2 (`thm:main_classif`) | `CliffordETH.main_classif` | `KickedIsingRenorm.lean`, `KickedIsingThermal.lean` |

## Building & Verification

```bash
lake exe cache get
lake build StrongETHCircuits CliffordETH Solution
sha256sum -c statement_lock.sha256
lake env lean StrongETHCircuits/AuditAxioms.lean
lake env lean StrongETHCircuits/SanityChecks.lean
lake env lean CliffordETH/AuditAxioms.lean
lake env lean CliffordETH/SanityChecks.lean
lake comparator --inadvisably-no-sandbox
```

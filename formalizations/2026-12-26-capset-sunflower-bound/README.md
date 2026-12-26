# Quotient recursion in Lean 4

[Mathematical overview](../../README.md) · Eric Naslund · [Apache-2.0](../../LICENSE)

[Challenge.lean](Challenge.lean) states five unconditional theorems.
[Solution.lean](Solution.lean) proves them using Lean and Mathlib.
The [comparison](comparator.json) fixes every definition in the statements.
The only holes are the five Challenge proofs. No numerical input files or
compiler-trusted calculations are needed for these results.

| Theorem in `Shannon` | Compared conclusion | Underlying proof |
|---|---|---|
| `sunflower_lower` | Θ(S₂) ≥ 3/2 | [Adm.sunflower_floor](Shannon/AdmBase.lean) |
| `capset_lower` | Θ(C₃)⁷ ≥ 268 | [CapFull.elementary](Shannon/LowerBounds.lean) |
| `capset_transfer` | Θ(C₃)⁷ ≥ 192r − 32 + 6/(r − 1), where r = Θ(S₂) | [CapFull.transfer](Shannon/LowerBounds.lean) |
| `admissible_two_lower` | Θ(A₂)² ≥ 2 + √2 | [Adm.square_floor](Shannon/LowerBounds.lean) |
| `admissible` | Θ(Aₙ) = 2 for every n ≥ 3 | [capacity_Ak_eq_two](Shannon/Admissible.lean) |

**The stronger decimals below are separate from the Palomar comparison.**
Their replay uses compiled evaluation.

## Verify the comparison

With Elan installed, start at the repository root and run the commands below.
Stay in the Lean project directory for all subsequent checks.
The pinned Lean 4.35.0-rc3 toolchain provides `lake comparator`.
Its sandbox requires Linux with Bubblewrap and permission to create
user namespaces or a working setuid installation of Bubblewrap.

```sh
cd formalizations/2026-12-26-capset-sunflower-bound
lake exe cache get
lake build
lake comparator
```

For a [Palomar submission](https://palomar-registry.org/how-to-submit),
the paths below are relative to the repository root. The [license](../../LICENSE)
covers the whole repository.

| Submission field | Path |
|---|---|
| Project directory | `formalizations/2026-12-26-capset-sunflower-bound` |
| [Comparator configuration](comparator.json) | `formalizations/2026-12-26-capset-sunflower-bound/comparator.json` |
| [Formalization metadata](formalization.yaml) | `formalizations/2026-12-26-capset-sunflower-bound/formalization.yaml` |

To inspect the axiom dependencies, run the following check. Each theorem
uses only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Shannon.sunflower_lower
#print axioms Shannon.capset_lower
#print axioms Shannon.capset_transfer
#print axioms Shannon.admissible_two_lower
#print axioms Shannon.admissible
LEAN
```

## Definitions and proofs

A code of length m is a finite indexed family of words. If three words
form a weak triple in every coordinate, all three indices must coincide.
Θ is the supremum of the m-th roots of code sizes over positive lengths.
Concatenating codes multiplies sizes, so this gives the exponential growth rate.

* **C₃** uses triples summing to zero modulo three. Its codes are capsets.
* **S₂** uses binary triples with any number of ones except two.
  For three distinct sets, this condition at every coordinate means their
  pairwise intersections are equal. For A, A, B it means A ⊆ B. Thus codes
  are sunflower-free antichains. Taking a largest constant-size layer of
  any sunflower-free family loses at most a factor of m + 1, leaving the
  exponential rate unchanged. This last interpretation is informal.
* **Aₙ** has zero and n positive letters. All-positive triples are weak.
  A triple containing zero is weak when the other two entries agree.
  For n ≥ 3 a [finite square construction](Shannon/Admissible.lean)
  gives the lower bound. The zero positions determine a codeword uniquely,
  giving the upper bound.

The [endpoint estimates](Shannon/Endpoint.lean) use a binary price with
initial slope λ ≥ 1/2. Choosing a valuation exact at S₂ yields
Θ(S₂) ≥ 1 + λ. Choosing one exact at A₂ and applying a [square
substitution](Shannon/AdmForms.lean) gives Θ(A₂)² ≥ 2 + λ + 1/(2λ).

For the transfer, choose a valuation exact at C₃ and let y be its uniform
binary price. For any 3/2 ≤ r ≤ Θ(S₂), we have y ≥ r and y ≥ 1 + λ.
Each arm in the [seven-coordinate construction](Shannon/Nested.lean)
has weights at least (192,160). Restoring 32 units of the second weight
costs at most 32, so each arm has price at least 192y − 32.
The same lower bound holds for their average. The center adds at
least 6/λ. If λ > r − 1, then

    6/(r − 1) − 6/λ = 6(1 + λ − r) / ((r − 1)λ) ≤ 24(y − r).

Otherwise the center alone covers 6/(r − 1). In either case the total is
at least 192r − 32 + 6/(r − 1). [The Lean proof](Shannon/LowerBounds.lean)
takes r = Θ(S₂) for the transfer and r = 3/2 for the bound 268.
The [table used by this proof](Shannon/NestedWords.lean) has 740 entries
across 20 labelled leaves, representing 708 distinct words. A word may
occur at several leaves.

## Source and scope

Eric Naslund, *Lower Bounds for Hypergraph Shannon Capacity via Quotient
Recursion*, working manuscript of 23 December 2026. The manuscript is
unpublished. The numbering below refers to that draft. All definitions
and proofs needed for the five statements are included here.

| Material | Manuscript location |
|---|---|
| Code model, sunflower layers, admissible alphabet | §2, Proposition 10 and §7, Definition 54 |
| Exact capacity for n ≥ 3 | §9, Theorem 74 and Corollary 76, unweighted conclusion |
| Valuation and sunflower estimate | §10, Theorem 78 and Lemma 80 |
| Two-arm square | §12.1, equation (12.3) |
| Capset construction | §13, Lemma 87 and §14.1, equations (14.2)–(14.3) |

The transfer formula and the elementary bounds are deductions from
these ingredients. The main mathematical contributions presented here
are the explicit relation between capacities and the exact value for
three or more arms. We make no priority claim for the elementary bounds.
In particular, 3/2 is a starting point for the transfer. An earlier
construction of Deuber et al. already gave a sunflower rate above 1.551,
as recorded by [Frankl et al., p. 2](https://math.nyu.edu/~pach/publications/OddSunflowerReprint032124.pdf#page=2).
That comparison is background only.

[formalization.yaml](formalization.yaml) records authorship, AI assistance
and review status.

## Optional numerical refinements

[Certificates.lean](Certificates.lean) proves soundness for the concrete
rational evaluators and conditional bounds using the standard axioms.
Each required check asserts that an evaluator exceeds its rational cutoff.
The kernel verifies the conversion from cutoffs to decimals by
[directed logarithmic rounding](Shannon/Logarithm.lean).
[Records.lean](Records.lean) discharges the four checks with `native_decide`,
which additionally trusts the Lean compiler. Neither compared module
imports Certificates or Records.

| Theorem in `Shannon.Records` | Numerical conclusion | Required checks |
|---|---|---|
| `sunflower` | Θ(S₂) > 1.58332747855637138101253256047630 | S₂ |
| `capset` | Θ(C₃) > 2.24221200302626536194525780435111 | S₂, C₃ |
| `admissible_two` | Θ(A₂) > 1.92089221313178541298726590874643 | A₂ |
| `capset_extended` | Θ(C₃) > 2.2422136590063321869 | S₂, C₃, extended C₃ |

The first capset bound controls the slope in the extended calculation.
[WebSchedules](Shannon/WebSchedules.lean) and [Weave](Shannon/Weave.lean)
prove general rules for signed products. The optional extended input has
6,673 core rows, 69,233 schedules and 5,381 projections, totalling 81,287
rows. Those counts describe the supplied data.

All [inputs](data) are included. The A₂ grid and the signed edge are used
when building Certificates. Records reads the two S₂ row files, the C₃
rows, the A₂ program and the extended input. With XZ Utils installed, run
the following after the main build. Allow about 855 MiB for decompression.

```sh
lake build Certificates
for part in local R M W; do
  xz -dc "data/Web.$part.xz" > ".lake/Web.$part" || exit 1
done
lake env lean "$PWD/Records.lean"
```

No search software, manuscript or private data is required.

## Local verification

A clean build with the pinned dependency cache succeeded without the
`data` directory. The sandboxed Comparator accepted all five theorems in
2 minutes 36 seconds. The external proof checker `con-ron` bundled with
the pinned Lean toolchain accepted 19,560 declarations in `--verified`
mode. NanoDa accepted the same Solution export. The local Palomar notation
audit, rendering and HTML sanitization retained all five declarations.

With the data present, the separate Certificates build and axiom checks
passed. The compiled replay in Records passed all four thresholds in
about 35 minutes with seven Lean threads. These are local checks.
Palomar makes its own acceptance decision.

# Quotient recursion in Lean

[Challenge.lean](Challenge.lean) gives the definitions and two statements.
[Solution.lean](Solution.lean) proves them. The decimals are exact rationals.
All names below are in the namespace `Shannon`.

| Theorem | Conclusion |
|---|---|
| `sunflower_record` | $\Theta(S_2)>1.58627520998283678947690703086481$ |
| `capset_record` | $\Theta(C_3)>2.24540$ |

## Verification

Run from the repository root with Elan installed. The comparator uses
Bubblewrap on Linux with user namespaces enabled. The project pins
Lean `v4.35.0-rc3` and all [Lake dependencies](lake-manifest.json).
The cache download saves time compiling Mathlib.

```sh
cd formalizations/2026-12-30-capset-sunflower-bound
if [ -f "$HOME/.elan/env" ]; then . "$HOME/.elan/env"; fi
lake exe cache get
lake build
lake comparator
```

For [Palomar](https://palomar-registry.org/how-to-submit), the paths
are relative to the repository root.

| Field | Path |
|---|---|
| Project | `formalizations/2026-12-30-capset-sunflower-bound` |
| [Comparator](comparator.json) | `formalizations/2026-12-30-capset-sunflower-bound/comparator.json` |
| [Metadata](formalization.yaml) | `formalizations/2026-12-30-capset-sunflower-bound/formalization.yaml` |

The two `sorry` warnings belong to the independent statement template.
`Solution` imports only [Shannon](Shannon.lean) and its dependencies.
To see the axioms of the actual proofs, run in the project directory

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Shannon.sunflower_record
#print axioms Shannon.capset_record
LEAN
```

Each proof uses only `propext`, `Classical.choice` and `Quot.sound`.
The construction tables and numerical certificates are Lean literals.
No witness files, search programs or network access are needed once the
pinned dependencies have been installed.

## Proof guide

[RateLimit](Shannon/RateLimit.lean) identifies the capacities in the
statements with the limiting growth rates. For sunflowers this includes
passing from an arbitrary family to a layer of sets of equal size.

Each proof fixes a valuation exact at the hypergraph in its statement.
We partition words into blocks, check which triples of blocks can occur,
and use the valuation to bound the weight of the resulting construction.
We then combine the inequalities with nonnegative multipliers. An assumed
upper bound on the capacity gives a contradiction.

* For sunflowers, [FlowerGeomMask](Shannon/FlowerGeomMask.lean) and
  [FlowerGeomNest](Shannon/FlowerGeomNest.lean) illustrate the finite
  constructions. [FlowerLedger](Shannon/FlowerLedger.lean) combines the
  inequalities checked in [SunCertificate](Shannon/SunCertificate.lean).
* For capsets, [AxialDual](Shannon/AxialDual.lean) proves the validity of
  each type of comparison. [AxialCertificate](Shannon/AxialCertificate.lean)
  combines the verified subtotals and rules out the upper bound
  $\Theta(C_3)\le 224540/100000$.

## The capset certificate

The starting point is the `2026-12-30-cap-binary` construction on the
`recursion-web-master` branch of `enaslund/lower-bounds-shannon-capacity`
at commit `814247eb`. Its report
gives $\Theta(C_3)>2.245401157487219092293811465222$. The Lean proof uses
its two successive binary quotients, earlier parity schedules and finite
extensions of those schedules. We chose new comparisons and integer
multipliers for the target $2.24540$. [formalization.yaml](formalization.yaml)
gives the precise sources.

* [TagSplit](Shannon/TagSplit.lean) proves `Layer.Tags.nested`. Splitting twice
  preserves the common block and assigns the other three blocks shares
  $1/2,1/4,1/4$. [TwinPool](Shannon/TwinPool.lean) and
  [CrossBoard](Shannon/CrossBoard.lean) apply this inequality to two
  activation tests. [ReturnRetest](Shannon/ReturnRetest.lean) shows when
  a missed flag can be tested again.
* [NormalGeometry](Shannon/NormalGeometry.lean) labels full projections
  of binary flags by nonzero vectors. [NormalPrice](Shannon/NormalPrice.lean)
  also retains a contribution when the two projected spaces coincide.
  [NormalRate](Shannon/NormalRate.lean) iterates the bound through rank six.
* [ParityProgram](Shannon/ParityProgram.lean) checks each step of an odd
  and even parity construction on up to 63 sites. A repeated ordered
  coordinate occupies a fresh site each time. [ParityPairs](Shannon/ParityPairs.lean)
  follows the deletion of one word and combines the translated classes.
* [LogTangent](Shannon/LogTangent.lean) converts each comparison into an
  integer inequality with an explicit rounding allowance.
  [BillChange](Shannon/BillChange.lean) moves the inequalities to one
  reference point. Each subtotal is computed with `eval%` and verified
  separately with `decide +kernel`. The last kernel check accounts for
  every uncancelled coefficient before concluding the inequality is strict.

The 1,026 comparisons use the frequencies in [AxialPrices](Shannon/AxialPrices.lean)
and the reference values in [AxialPoints](Shannon/AxialPoints.lean). The
66 subtotals include 61 parity constructions. The large checks build in
sequence to limit peak memory use.

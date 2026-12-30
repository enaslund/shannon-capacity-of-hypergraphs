# Quotient recursion in Lean

[Challenge.lean](Challenge.lean) gives the definitions and two statements.
[Solution.lean](Solution.lean) proves them. The decimals are exact rationals.
All names below are in the namespace `Shannon`.

| Theorem | Conclusion |
|---|---|
| `sunflower_record` | $\Theta(S_2)>1.58627520998283678947690703086481$ |
| `capset_record` | $\Theta(C_3)>2.24539135$ |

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
* For capsets, [ParityPairs](Shannon/ParityPairs.lean) combines two
  translated parity classes after deleting one word.
  [AxialDual](Shannon/AxialDual.lean) specifies the comparisons used
  in [AxialCertificate](Shannon/AxialCertificate.lean).

[formalization.yaml](formalization.yaml) identifies the research sources.
The certificates in this directory use their own selections of
comparisons and multipliers.

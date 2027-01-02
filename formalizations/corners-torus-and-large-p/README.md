# Corners on the torus and over prime fields

This project formalizes [*Larger corner-free sets from random lattices*](../../notes/corners-torus-and-large-p.pdf)
([LaTeX](../../notes/corners-torus-and-large-p.tex)). Write
$R(p)=\Theta_\angle(p)/p^2$ for the normalized capacity of
[corners over the prime field](../../problems/corners/torus-and-large-p.md).
We prove

$$
\frac{\sqrt{3}}{2}=c_{\mathbb T,\angle}^{\mathrm{sum}}
\le c_{\mathbb T,\angle}
\le \liminf_{p\to\infty}R(p).
$$

For **every prime** $p$ we prove $R(p)>\sqrt{3}/2$ and give a
quantitative lower bound on the gain for large $p$.

The [mathematical statements](PROPOSITIONS.md) give the six main results
and the supporting bounds. [Solution.lean](Solution.lean) proves the 39
targets using the definitions in [Corners/Definitions.lean](Corners/Definitions.lean).
In Lean, `cSum` is the rate for lifting sums, `cLift` is the rate for
lifting complete corners, and `ratio p` is the normalized capacity.

## Checking the proofs

Run these commands from this directory with Lean installed via elan.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake comparator
```

The [toolchain](lean-toolchain) and [Mathlib revision](lakefile.toml) are
pinned. The first command fetches cached builds of dependencies. No sibling
checkout or external computation is needed.

* `lake build Solution` checks the proofs alone. There are no admissions.
* `lake build` also compiles [Challenge.lean](Challenge.lean). Its 39
  deliberate `sorry` placeholders are the statements for the comparator.
  The challenge imports only Mathlib. The solution never imports it.
* [Audit.lean](Audit.lean) reports the axioms used by every target.
  [comparator.json](comparator.json) allows only `propext`,
  `Classical.choice` and `Quot.sound`. Comparator checks the statements
  and their dependencies against the challenge and replays the proofs.

For Palomar, use the repository root with project path
`formalizations/corners-torus-and-large-p`.
[formalization.yaml](formalization.yaml) records sources, automation,
proof differences and the correspondence below. The [license](../../LICENSE)
is Apache-2.0.

## Results by location in the paper

All names below are in the `Corners` namespace.

| Paper | Theorems in [Solution.lean](Solution.lean) |
| --- | --- |
| Section 1 and Theorem 2 | `block_products`, `corner_lifting`, `sum_lifting` |
| Theorem 3 | `finite_group`, `finite_dimension`, `behrend` |
| Theorem 4 | `capacity_limit`, `comparison`, `strict_gain`, `binary_gain`, `large_prime_gain` |
| Section 2, fundamental domains | `lattice_rate`, `change_of_basis`, `section_probability`, `domain_probability`, `unbounded_lifts`, `unbounded_common`, `hexagon` |
| Lemmas 5 and 7, Proposition 6 | `ball_comparison`, `ball_formula`, `ball_ceiling`, `sum_bounds` |
| Proposition 8 and Lemma 9 | `selector`, `short_layer` |
| Corollary 10 | `communication` |
| Section 5 and Remark 11 | `two_vertices`, `free_lifts`, `transfer`, `order_of_limits`, `dimension_one`, `different_conditions` |
| Proposition 12 | `grid_exponent` |
| Theorem 14 and Lemma 15 | `integer_sum_lifting`, `integer_corner_lifting`, `transfer_colors` |
| Proposition 16 and Lemmas 17–18 | `odd_gain`, `two_stages`, `residue_cost`, `trial_weights` |

## Proof guide

* **Upper bound.** [Riesz](Corners/Riesz) proves the three-set inequality
  using one-dimensional rearrangement, Steiner symmetrization and a
  comparison of radii. [Sheets](Corners/Sheets.lean) handles the different
  preimages of a dilation. [Ball](Corners/Ball) evaluates the spherical
  cap integral. [Circle](Corners/Circle/Sharp.lean) proves the exact
  centered-cube probability $(3/4)^d$. [Hex](Corners/Hex) computes the
  two-dimensional example and proves exact tiling with half-open edges.
* **Lower bound.** [Lattice](Corners/Lattice) averages over shears and
  selects points that project injectively. This gives a common section
  and controls the minimum step for the embedded finite group.
  [Behrend](Corners/Behrend) optimizes the dimension for the grid and the
  cyclic group and constructs the [protocol](Corners/Behrend/Protocol.lean).
* **Corner lifting.** [Trim](Corners/Trim.lean) removes a small exceptional
  set after taking products and choosing a narrow height interval.
  [Grid](Corners/Grid.lean) then samples a translate of the torsion grid.
  The [prime comparison](Corners/PrimeBounds.lean) takes the dimension
  limit first, so only finitely many primes are excluded for each dilation.
* **Strict gain.** [Coding](Corners/Coding) separates two successive
  labels using weighted counts of words of the same type. It also proves
  the two entropy inequalities for discrete laws. [Trial](Corners/Trial)
  averages over a translated mesh. [Gaussian](Corners/Gaussian) proves
  strict positivity and [Asymptotic](Corners/Asymptotic) proves the leading
  coefficient. For the even prime, [Binary.binary](Corners/Binary/Strict.lean)
  proves `693/200 < theta 2` from the paper's table using kernel computation.
* **Integer formulations.** [Integer](Corners/Integer) uses generic
  rotations in the forward direction. [Transfer](Corners/Transfer) moves
  three finite colorings to the torus using Fourier estimates.
  [Regularity](Corners/Regularity) handles corners in the reverse direction.

[Question 13](../../OPEN_PROBLEMS.md#conjecture-32-torus-corners-capacity-and-large-p-limit)
remains open. Both the exact rate for lifting complete corners and the
existence of the outer prime limit are unknown. The proved gain tends to
zero with the prime. The stronger numerical bounds for
[the binary field](../f2-corners/) and [the ternary field](../f3-corners/)
have their own proofs.

## Attribution

The torus and averaging arguments adapt `Shannon.Lift`, `Tensor`, `Shell`,
`Trim`, `Torus` and `Behrend` from [torus-and-large-p-3ap](../torus-and-large-p-3ap/).
The transfer proofs adapt `TorusNote.Finite`, `Rotation`, `Kronecker`, `Section`,
`Fourier` and `Equivalence` from [torus-capacity-note](../torus-capacity-note/).
See the [original revision](https://github.com/enaslund/shannon-capacity-of-hypergraphs/tree/3d457f780d6e826870d95b6ebaeb4d0a908fb77f/formalizations)
and [NOTICE](NOTICE).

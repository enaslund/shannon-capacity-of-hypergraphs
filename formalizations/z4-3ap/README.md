# Three-term progression-free sets modulo four

Let $r(n)$ be the largest size of a subset of $(\mathbb Z/4\mathbb Z)^n$
containing no three **distinct** points $x,y,z$ with $x+z=2y$. We prove

$$
T=\lim_{n\to\infty}r(n)^{1/n}>3.027886516939529631716935613535.
$$

[Challenge.lean](Challenge.lean) states the results using only Mathlib.
[Solution.lean](Solution.lean) proves them in the namespace `Z4ThreeTerm`.
Write $\tau=3.027886516939529631716935613535$. All decimals are exact.

| Theorem | Conclusion |
| --- | --- |
| `rate_tendsto` | The $n$-th roots of $r(n)$ converge to their supremum $T$ over positive $n$. |
| `quotient_bound` | $T>\tau$. |
| `large_sets` | Every sufficiently large dimension $n$ admits a progression-free set of size greater than $\tau^n$. |
| `eight_blocks` | $6980^m\le (118m+1)r(n)$ whenever $8m\le n$. |
| `ordered_bound` | $3.02330475<6980^{1/8}\le T$. |
| `finite_bound` | $123\cdot82^{384}<100\thinspace r(1536)$. |

The predicate `Free` permits triples such as $(0,2,0)$. If the endpoints
differ, cancellation forces the midpoint to differ from each of them.
In a Cartesian product, distinct endpoints differ in some factor. Thus
$r(m+n)\ge r(m)r(n)$. [Growth](Z4ThreeTerm/Growth.lean) proves attainment
of the maximum and applies the subadditive sequence lemma to $-\log r(n)$.

## The parity rule

Write the endpoints as $p+2h$ and $p'+2h'$ with binary vectors.
[Digits](Z4ThreeTerm/Digits.lean) proves that the equation forces

$$
p=p',\qquad y\bmod 2=p\oplus h\oplus h'.
$$

The high bits of the midpoint are unrestricted. See also
[Elsholtz and Pach, Lemma 5.1](https://arxiv.org/pdf/1903.08266v1#page=19).
Both constructions order parity classes so that a change in the high
bits can force the midpoint into a later class.

## The eight-coordinate construction

The [ordered table](Z4ThreeTerm/OrderedData.lean) assigns to each parity
$p$ a rank $\rho(p)\le118$ and a set $B(p)$ of high masks. Each row
lists a basis for a binary subspace and representatives of its extra
cosets. [Ordered](Z4ThreeTerm/Ordered.lean) checks that for distinct
$h,h'\in B(p)$ the rank of $p\oplus h\oplus h'$ exceeds $\rho(p)$.
Linearity lets the checker use the XOR of the two coefficient vectors.

The 256 rows have total weight 6980. In a word of $m$ blocks, a proper
progression would strictly increase the total rank from endpoint to
midpoint. Each fixed rank sum therefore gives a progression-free set.
There are at most $118m+1$ sums. Fixing the remaining coordinates gives
the same lower bound in every dimension $n\ge 8m$ (`eight_blocks`).

For the finite bound, put $F(z)=\sum_p |B(p)|z^{\rho(p)}$.
[Ranks](Z4ThreeTerm/Ranks.lean) proves that the coefficient of $z^j$ in
$F(z)^m$ counts words of total rank $j$. With $m=192$ and $b=2^{2496}$,
even the total number $6980^{192}$ of words is less than $b$, so the
digits of $F(b)^{192}$ in base $b$ have no carries. To read digit 6252,
Lean discards the higher digits of $F(b)^{96}$ before squaring. The lemma
`Ranks.read_square` justifies this truncation and the final bit extraction.
The resulting digit is greater than $1.23\cdot 82^{384}$.

## The nine-coordinate construction

[Families](Z4ThreeTerm/Families.lean) uses `Pays A u` to mean that for
some fixed $c\ge1$, every length $m$ admits a family on the allowed
parities $A$ of size at least $u^m/c$. The fixed loss disappears at
any smaller positive rate.

[Quotient](Z4ThreeTerm/Quotient.lean) fixes the class counts in each
batch of blocks. Class $i$ in batch $j$ has rank $i+j$. Positions of
one rank can share an [auxiliary code](Z4ThreeTerm/Auxiliary.lean).
A separating digit difference forces a strictly later midpoint class.
Equal digits prevent a move to an earlier class. At a maximal changed
rank these rules and the fixed counts would force a change at a higher
rank. Once the classes agree, the inner families separate the endpoints.

The theorem `Rec.paySum` turns this into a sum of class contributions.
To ensure enough four-bit partners for the six-bit slots, the
[arithmetic check](Z4ThreeTerm/Arithmetic.lean) compares that sum with a
smaller sum obtained by multiplying the contributions of widths
$4,6,8,12$ by $4/5,5/4,5/4,25/16$ respectively. Other widths are unchanged.
Taking powers and grouping by class counts yields a large term for which
the product of the multipliers is below one. It has enough four-bit slots
to pair with every six-bit slot, counting a twelve-bit slot twice.

* [GraphData](Z4ThreeTerm/GraphData.lean) gives 264 fixed patterns,
  78 patterns with one wildcard, 112 mixed words and a radius-three
  ball of 93 eight-bit words. A wildcard copies a symbol from a shorter
  codeword. The four-bit rate $g$ used by Lean satisfies
  $g^4<264+78g$, with all prices expressed over $10^{44}$.
  Breadth-first search generates 661 projections from the ordered edges
  of $K_{73,73}$ and $K_{37,37}$. [Graphs](Z4ThreeTerm/Graphs.lean)
  checks the spanning trees and projections.
* [Grids](Z4ThreeTerm/Grids.lean) and [GridData](Z4ThreeTerm/GridData.lean)
  use grids of 156 and 441 entries to handle an initial class with
  19 parity labels, including a core of 12.
* [Witness](Z4ThreeTerm/Witness.lean) gives 222 classes on the full
  parity cube and 180, 110 and 66 classes when the first $b=2,3,4$
  bits are restricted to zero and the unit vectors.
  [Outer](Z4ThreeTerm/Outer.lean) appends a common number of free
  coordinates to the restricted states. `Rec.Outer.system` raises
  their bounds together and `Rec.Outer.finish` closes the full
  recurrence at $\tau+10^{-44}$.

[formalization.yaml](formalization.yaml) identifies the source notes,
original certificates and preceding Lean proofs.

## Verification

From the repository root, with Elan installed, run

```sh
cd formalizations/z4-3ap
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
```

The project pins [Lean](lean-toolchain) and its [dependencies](lake-manifest.json).
Comparator uses Bubblewrap on Linux with user namespaces enabled.
[comparator.json](comparator.json) names the six theorems and leaves no
definition holes. Comparator checks that the challenge and the solution
state them identically, then follows every constant those statements use.
The definitions `Free`, `r` and `T` must therefore agree in full,
including their bodies.

All certificate data are in Lean. The uses of `eval%` generate data only.
For example, [Generate](Z4ThreeTerm/Generate.lean) computes preimages
of binary unit vectors. The kernel checks the resulting matrices and
other finite conditions with `decide +kernel`.
The two constructions can also be built separately with
`lake build Z4ThreeTerm.OrderedData` and `lake build Z4ThreeTerm.Witness`.

The six `sorry` warnings belong to the independent challenge template.
To inspect the proofs, run in this directory

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Z4ThreeTerm.rate_tendsto
#print axioms Z4ThreeTerm.quotient_bound
#print axioms Z4ThreeTerm.large_sets
#print axioms Z4ThreeTerm.eight_blocks
#print axioms Z4ThreeTerm.ordered_bound
#print axioms Z4ThreeTerm.finite_bound
LEAN
```

All six proofs use only `propext`, `Classical.choice` and `Quot.sound`.
For [Palomar](https://palomar-registry.org/how-to-submit), use the
40-character SHA of the public commit containing this project.

| Field | Repository-relative path |
| --- | --- |
| Project | `formalizations/z4-3ap` |
| [Comparator](comparator.json) | `formalizations/z4-3ap/comparator.json` |
| [Metadata](formalization.yaml) | `formalizations/z4-3ap/formalization.yaml` |

# Three-term progression-free sets over 𝔽₇

Write $r_3(\mathbb F_7^n)$ for the largest size of a set in which
$x+z=2y$ implies $x=y=z$. The same word $y$ occupies the middle role
in every coordinate. The Lean proof gives

$$
\boxed{\displaystyle
\lim_{n\to\infty} r_3(\mathbb F_7^n)^{1/n}
= \Theta(P_{7,3}) > 4.455297766253376479077020175065.}
$$

The decimal is exact. For every sufficiently large $n$ the proof
also gives a set of size **strictly greater** than the displayed base
raised to the power $n$. The [code-to-set equivalence](F7/Progressions.lean)
identifies codes for $P_{7,3}$ with injective families whose ranges
satisfy Mathlib's `ThreeAPFree` predicate.

| Declaration in `Shannon` | Result |
|---|---|
| [`f7_threeAP_record`](F7/Solution.lean) | Strict lower bound for capacity |
| [`f7_threeAP_rate`](F7/Progressions.lean) | Ordinary limit of the roots of the maxima |
| [`large_f7_threeAP_free_sets`](F7/Solution.lean) | Sets satisfying Mathlib's `ThreeAPFree` in all sufficiently large dimensions |

## Checking the project

From the repository root, with Elan and Bubblewrap installed, run

```sh
cd formalizations/f7-3ap
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
```

The [challenge](F7/Challenge.lean) states the problem independently.
It contains the three expected `sorry` placeholders. The
[solution](F7/Solution.lean) imports the proofs without importing the
challenge. The [comparator](comparator.json) compares the three theorems
and every constant their statements depend on, including the bodies of
`Weak`, `IsCode`, `rates`, `capacity`, `P73` and `r₇`. It lists no
`definition_names`, so no definition is left as a hole. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. The
[Palomar metadata](formalization.yaml) identifies the project, sources
and public statements.

For additional verification, `lake comparator --paranoid` runs the five
other checkers bundled with the pinned Lean toolchain. This takes longer
than the ordinary comparator run.

Other Lean files can use the result directly.

```lean
import F7
open Shannon

example : (4455297766253376 / 10^15 : ℝ) < capacity P73 :=
  lt_trans (by norm_num) f7_threeAP_record
```

All finite tables and numerical checks are in Lean. The build needs
neither the search repository nor a Python checker. In particular,
the finite tests use kernel reduction. The proof uses the simultaneous
valuation and rate limit from the
[pinned Shannon library](https://github.com/enaslund/shannon-capacity-of-hypergraphs/tree/1e7bc01807d43ca7062c0b134398aefc1b3e1aaf/formalizations/2026-12-30-capset-sunflower-bound).
It assumes no numerical capacity estimate.

## The argument

The construction comes from
[Signed prefix recursions and two-table switches](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/616506ba4414e2ab0862d2cabf2f2997cd9114ba/findings/2026-12-30-f7-3ap.md).
The formalization uses its final orders and a different argument for
asymptotic growth. We show that a small capacity would force a system
of twenty simultaneous price inequalities, and prove that no positive
solution exists.

### Prices and ordered decisions

Let $q$ be the displayed lower bound and take
$\delta=2244518890688953270346997924597612580380/10^{40}$, so $q\delta<1$.
Under the assumption $\Theta(P_{7,3})\le q$, choose a simultaneous
valuation $V$ attaining this capacity. Give each word $w$ weight
$\delta^{|w|}$. The [price](F7/Value.lean) of a set is the supremum
of the valuations of its finite samples. The price $d$ of one unrestricted
digit satisfies $d\le\delta\Theta(P_{7,3})<1$. A [geometric bound](F7/Words.lean)
therefore makes all the prices finite, even for variable-length words.
A progression of such words requires equal lengths and the midpoint
equation at each position.

Products have multiplicative prices. For a list of blocks the sum of
their prices is a lower bound on the ambient price if every progression
whose midpoint has minimum rank forces all three block indices to
agree. For [two blocks](F7/Ordered.lean) the key observation is that
in a power, all binary labels with the same number of first-block
positions form a code. The $n+1$ choices of that number cost only a
subexponential factor.

### Signed prefixes and the four matches

The [digit graph](F7/GraphData.lean) expands the signed prefixes of
the twelve rows. Each edge scales the entire suffix. Multipliers
$(a,b,a)$ with $a=-2b\ne0$ turn the progression equation on the
remaining words into a zero-sum equation. The [closure check](F7/Graph.lean)
propagates 850 ordered exclusions through 70 vertices. It never reaches
the unrestricted vertex 8. The terminal digit 1 then rules out a
zero sum. A [common-depth comparison](F7/Compare.lean) checks the
[ordinary rows](F7/RowChecks.lean), including deferred columns and tails.
For example, the three terms of row 0 each write one digit and pass
to rows 6, 4 and 5. They give $\delta(v_6+v_4+v_5)\le v_0$ for the
row prices $v_i$.

We use eleven ordinary rules, one per row other than 8. A column
$C_b$ leaves one digit and its successor open, a tail $X$ leaves the
row-6 decision from term 7 onward open, and $S=\lbrace 0,1,2,3,4 \rbrace$ is a
pending parameter. Each digit is charged when it is written.

| Match | Inputs | Ordered choices |
|---|---|---:|
| Single | Reserved row 6, $C_4$, $X$ | 596 |
| Pair | Reserved row 6, $C_4$, $C_0$, $S$ | 3,200 |
| Mixed triple | $C_4$, $C_4$, $C_0$, $S$ | 1,936 |
| Equal triple | $C_4$, $C_4$, $C_4$, $S$ | 1,936 |

In the last three matches one fresh digit combines with $S$. The
other labels select one of [two twenty-point tables](F7/Auxiliary.lean).
Each has fifteen singletons and a five-point line returning a parameter.
The board costs at most $v_{15}d\le v_{15}$, where $v_{15}$ is the price
of $S$. Each singleton contributes $\delta^2$, and the line contributes
$\delta v_{15}$. The [protection rule](F7/Protection.lean) uses the
transformed free row to handle simultaneous changes to as many as
three successors.

The [orders](F7/Orders.lean) use the six-digit convention of the source,
with two leading zeros for a single match. The [decoder](F7/Switch.lean)
places a reserved position first. The [checks](F7/SwitchChecks.lean)
verify each rank on every expansion of a returned column, then test
the product of the projected progression relations. For each table,
[reverse lookup](F7/Ranks.lean) locates the last point from the other
two. A [13-bit lane](F7/Lanes.lean)
stores a 12-bit rank and one comparison bit. Lean proves the parallel
comparison sound, including ties.

### The remaining five rules

The [control chain](F7/Chain.lean) links groups of six free copies.
A zero sum needs total budget at least 47 within one group. The control
test propagates the threshold 55 to the next link. We terminate with
one digit equal to 1. Divide the price after $n$ links by the price of
$6n$ free copies. The result is at most $d^{2n}$, since each link uses
two control digits. Summing the one-step inequalities until this bound
is below the initial price gives simultaneous inequalities for budgets
16 through 20. This finite telescoping argument replaces the scheduling
step of the construction.

### Strict inequalities and exact balance

For a rule with input indices $I$ and output polynomial $P$, a market
would satisfy $P(v)\le\prod_{i\in I}v_i$. At the [trial prices](F7/Trial.lean)
$p$, Lean checks the strict reverse inequality. Put $L_i=\log(v_i/p_i)$
and $g_i=p_i\partial_iP(p)$. The [supporting inequality](F7/Tangent.lean)
and [product rule](F7/Jet.lean) give, for every $r>0$,

$$
P(p)(1+\log r)+\sum_i g_i L_i\le rP(v).
$$

Taking $r=\prod_{i\in I}(p_i/v_i)$ gives
$\sum_i g_iL_i<P(p)\sum_{i\in I}L_i$, counting repeated inputs.
The [integer checker](F7/Balance.lean) finds positive multipliers by
fraction-free elimination. It verifies every strict comparison and
equality of the weighted coefficients in **all 21 coordinates**.
Adding the twenty strict inequalities would give a number strictly
less than itself.

The [final list of rules](F7/Schedule.lean) connects these computations
to the sets and their prices. The proof uses exact integer arithmetic
for the certificate and never approximates a logarithm.

## Correspondence with the data

The [construction directory](https://github.com/enaslund/lower-bounds-shannon-capacity/tree/616506ba4414e2ab0862d2cabf2f2997cd9114ba/data/constructions/2026-12-30-seven-progressions)
contains the following inputs. The accompanying
[verification report](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/616506ba4414e2ab0862d2cabf2f2997cd9114ba/data/certificates/2026-12-30-seven-progressions/REPORT.md)
describes the original arithmetic and combinatorial checks.

| File | Use in the proof |
|---|---|
| `blocks.json`, `groups.json` | [Rows and exchanges](F7/RowData.lean), column groups and [expanded graph](F7/GraphData.lean) |
| `links.json`, `flow.json` | Tail and reserved-copy obstruction pairs, single order |
| `chain.json` | Member scores, twenty-eight controls and their charges |
| `switch.json` | Both point tables, pair and triple orders, trial prices and target |

To reproduce the [trial vector](F7/Trial.lean), divide `weights` by
$10^{50}$. Multiply entries 12 and 13 by $\delta$, and entry 14 by
$\delta^3$. Entry 15 is $\delta$ times `price`. The last five entries are
`values` divided by $10^{64}$. Round each to the nearest multiple of
$10^{-40}$. Only the resulting integers enter the proof.

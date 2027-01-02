# Three-term progressions in cyclic groups and on the torus

For every odd integer $m\ge 3$, let $r_m(n)$ be the maximum size of a
three-term-progression-free set in $(\mathbb Z/m\mathbb Z)^n$. We prove

$$
\boxed{\displaystyle
 \Theta(P_m)=\lim_{n\to\infty}r_m(n)^{1/n}>0.584400\thinspace m,
 \qquad c_{\mathbb T}>0.583100.}
$$

The first inequality includes composite moduli. In particular, for each
such $m$ and every sufficiently large $n$, there is a set with more than
$(0.584400\thinspace m)^n$ points. One measurable set gives orders on every odd
grid, so $\liminf_{p\to\infty}\Theta(P_p)/p>0.584400$ along primes.
A separate construction gives the unconditional torus lifting bound.
If the dyadic supremum $\rho$ defined below equals one, the torus estimate
improves to $c_{\mathbb T}>0.584400$.

[Challenge.lean](Challenge.lean) states the results using Mathlib alone.
[Solution.lean](Solution.lean) gives the proofs in the namespace
`Shannon`. The two files are separate entry points. The
[metadata](formalization.yaml) maps the statements to their sources.

## Verification

From this directory, with the [pinned Lean toolchain](lean-toolchain)
and [Mathlib revision](lakefile.toml), run

```sh
export LEAN_NUM_THREADS=2
lake build
lake comparator
```

The build checks the numerical certificates as Lean expressions.
No search program or external data file is needed. The ten
large calculations imported by [CompositeRows](Shannon/CompositeRows.lean)
are arranged in two dependency chains to limit peak memory. Allow
time for both the initial build and the comparator's kernel replay.
The placeholders in the challenge are intentional. The solution uses
only `propext`, `Classical.choice` and `Quot.sound`, as specified in
[comparator.json](comparator.json).

## Finite results

The relation $P_m(x,y,z)$ is $x+z=y+y$ with the same middle slot
in every coordinate. [Capacity](Shannon/Capacity.lean) is the supremum
over positive word lengths of the corresponding roots of code sizes.
[The growth theorem](Shannon/Roth.lean) `cyclic_rate` identifies this supremum with
the limit for Mathlib's extremal function. The code model and
[growth lemmas](Shannon/Growth.lean) adapt the earlier
[capset and sunflower formalization](../capset-sunflower/README.md).
All definitions and proofs needed for the build are local to this
project or supplied by Mathlib.

| Theorem | Result |
|---|---|
| `odd_capacity`, `large_ap_free_sets`, `large_prime_lower` | Uniform bound, eventual finite sets and prime lower limit |
| `common_odd_grids` | One dimension and one measurable set give orders on all translated odd grids. |
| `finite_modulus_bounds` | $\Theta>0.584265m+0.020\min(1,0.0014m)$, $\Theta\ge 0.581283m+0.0365$, and both residue corrections below |
| `overlap_bounds`, `overlap_refinements` | Twelve additive estimates, including the signed, joint and reset corrections |
| `ordered_planes_and_cubes` | Lists of sizes $\lceil(17-6\sqrt 2)m^2/28\rceil$ and $\lceil543161644601m^3/3083246208000\rceil$ |
| `ordered_list_bound`, `line_and_plane` | A size-$`N`$ list gives $\Theta^d\ge N$. The exact line maximum is $(m+1)/2$. At modulus 101 the plane admits 3,113 points. |
| `reducible_plane` | A measurable reducible plane of area $(17-6\sqrt 2)/28$ |
| `ordered_weights`, `finite_prices` | An ordered quotient retains full weight up to a polynomial factor. A common multiplicative price bounds every such quotient and is exact at a chosen target. |
| `weighted_bounds` | $\Theta^2>0.304836484m^2$ and $\Theta^3>0.176606601m^3$ |
| `interval_quotient` | For $m/2<n\le 0.7m$, any $n$ consecutive letters have induced capacity $X>m/2+0.091(n-m/2)$. |
| `pooled_intervals`, `interval_transfer` | The piecewise linear gain through relative length $5/8$, and $X>0.51233m$ from length $59m/100$ onwards |

The residue corrections are $\Theta\ge 0.58128m+c_m$ and
$\Theta\ge 0.5805185349m+a_m$. For $m\equiv1,3\pmod4$ respectively,
$c_m=0.065,0.068$ and $a_m=0.216,0.272$.

In `interval_101` the alphabet has [59 consecutive letters modulo 101](Shannon/IntervalExample.lean).
Every letter is a proper midpoint, and
$X^3\ge 35X^2+101X+39697$, $X^2\ge 35X+865$, and $X>51.765$.
The cubic counts whole interval squares, whole intervals and individual
points after testing at most two further letters.

The [four mixed cubes](Shannon/PhysicalCounts.lean) give further
inequalities for the two intervals $H_{55},H_{59}$ modulo 101.
In `mixed_cubes` we prove

$$
 C(H_{55})>51.15053,\quad C(H_{59})>51.81235,\quad
 C(H_{55}\sqcup H_{59})>103.0916,\quad
 C(H_{55}\boxtimes H_{59})>2656.89 .
$$

The disjoint union and the product each have a pair of simultaneous
prices satisfying all four inequalities. The pairs may differ, so
the disjoint union bound makes no assertion about the sum of the
individual capacities.

## Torus results

Give $\mathbb T^d=(\mathbb R/\mathbb Z)^d$ Haar probability measure.
The [definition](Shannon/Definitions.lean) of $c_{\mathbb T}$ follows
the [torus capacity note](../../notes/torus-capacity.md). Take the
supremum of $\mu(E)^{1/d}$ over positive dimensions and measurable
sets with one positive integer $q$ for which every progression lifts
to a real progression under $x\mapsto\lbrace qx \rbrace$. The unconditional
witness in `torus_lower` uses a power of two.

### Integer progressions

For $R=0.582920$ and $R=0.583100$, `rotation_bounds` gives the
[integer formulation](Shannon/Rotation.lean). For $0<\delta<R$
and all sufficiently large $n$, there are a dense rotation $\theta$
in dimension $n$ and a set $A\subseteq\mathbb Z$ of symmetric
density at least $(R-\delta)^n$ such that

$$
j-r,j,j+r\in A\quad\Longrightarrow\quad\lVert r\theta\rVert_\infty<\delta .
$$

In `prescribed_rotations` one can take any $R\le c_{\mathbb T}$
and prescribe the dense rotation in each dimension.
[The Behrend argument](Shannon/BehrendLimit.lean) proves the
finite estimate in `behrend_bounds` and bounds the limiting
logarithmic loss by $\sqrt{8\log_2(1/c_{\mathbb T})}$.
For all sufficiently large $N$, `behrend_sets` gives a progression-free
subset of $\lbrace 0,\ldots,N-1 \rbrace$ with more than
$N\thinspace 2^{-2.495091\sqrt{\log_2 N}}$ elements. Under $\rho=1$ one can
replace $2.495091$ by $2.489935$.

### Removal and transfer to finite grids

A set is **reducible** if every nonempty finite subset has a point
that cannot be the midpoint of two distinct members of the subset.
In a [lifting set](Shannon/Reduction.lean), maximizing the energy
forces equality after dilation. Ordinary removal then reduces to
checking each fibre of the dilation. This works, in particular, when
$q$ divides two or the dilation is injective on the set.

| Theorem | Result |
|---|---|
| `lifting_removal`, `lifting_measure` | The fibre criterion above, $\mu(E)\le 1/2$ in positive dimension and $\mu(E)\le 2^{-d}$ if $q$ is odd |
| `torus_interval_bound`, `torus_interval_prices` | The [unconditional interval recursion](Shannon/Pooled/Witness.lean) gives measurable potentials and removal after dyadic dilation. |
| `dilated_transfer`, `grid_removal` | For $m$ coprime to $q$, [grid sampling](Shannon/Torus.lean) gives $\mu(E)^{1/d}\le\Theta(P_m)/m$ and reducibility on every translate. |
| `reading_transfer` | [Measurable readings](Shannon/Readings.lean) determining the point up to $q$-torsion give the same comparison. Separate choices require odd $m$. |
| `ordered_grid_transfer` | On odd grids, [balanced words](Shannon/Balanced.lean) turn a sampled list of size $k\ge m^d\mu(E)$ into a progression-free set of size at least $k^n/(n+1)^k$ in dimension $nd$. |
| `finite_grid_transfer` | For every $m$ coprime to $q$, [slicing before sampling](Shannon/GridShell.lean) gives at least $(m^d\mu(E))^n/(1+ndm^2)$ points in dimension $nd$. |

The [odd-grid construction](Shannon/GridOrders.lean) gives one
measurable $E\subseteq\mathbb T^d$ of volume greater than
$0.584400^d$. For every odd $m$, each translated grid restricted to
$E$ is reducible. One translation gives at least $\lceil m^d\mu(E)\rceil$
ordered points. The dimension $d$ and set $E$ are fixed before $m$
is chosen. This construction uses separate choices of preimage.
Its removal guarantee concerns the intersections with odd grids.

### Upper bounds

For a measurable reducible set in positive dimension,
`reducible_bounds` proves $\mu(E)\le 1/2$ and the comparison
with every odd modulus. For odd primes the [prime estimates](Shannon/PrimeLimits.lean)
in `prime_upper_bounds` and `prime_formula` give

$$
 \mu(E)^{1/d}\le\frac{\Theta(P_p)}p\le J_p
 =\inf_{0<s<1}\frac{1-s^p}{p(1-s)s^{(p-1)/3}}
 \longrightarrow J_\infty .
$$

They also give the comparison for the lifting capacity,

$$
 c_{\mathbb T}\le\liminf_p\Theta(P_p)/p
 \le\limsup_p\Theta(P_p)/p\le J_\infty,\qquad
 0.8414343723\le J_\infty<0.8414343724 .
$$

In `block_upper_bounds` the [ordered quotient estimate](Shannon/Quotient.lean)
controls the sum of block values, including its average over translations.
The order may vary with the translation and need only exist almost
everywhere. The values are translation invariant. A block filling the
grid has value $\Theta(P_p)^d$, even though it contains $p^d$ points.

In `local_progressions` every sufficiently small step occurs in any
measurable set of positive volume. Thus a set with no progression of
three distinct points has measure zero. The version using Mathlib's
`ThreeAPFree` is `null_progression_free`.

### The dyadic hypothesis

For a subset of $(\mathbb Z/2^k\mathbb Z)^m$ in which every progression
has even difference, take the $m$-th root of its relative size. Write
$\rho_k$ for the supremum over positive $m$ and $\rho$ for the supremum
over positive $k$. In `fixed_powers` and `mod_four_layer` the
[fixed-power argument](Shannon/Fixed/Limit.lean) gives
$\rho_1=1/2$, $\rho_2\ge 3/4$, $\rho_k<1$ at every positive
fixed exponent and $\rho_k\uparrow\rho$. The [sequential reading
rule](Shannon/Dyadic.lean) in `dyadic_transfer` gives
$\rho^B\mu(E)^{1/d}\le c_{\mathbb T}$ when ties determine each next
coordinate after $B$ doublings. The hypothesis $\rho=1$ in
`dyadic_conditional` remains open.

The [entropy argument](Shannon/Fixed/Entropy.lean) samples a uniform
position in a random triple of digits with sum $m-1$. It maximizes the
entropy of that digit. [Doubling the digit range](Shannon/Fixed/Gap.lean)
gains strictly less than one bit, since an independent fair low bit
would give too large a mean. [Counting within parity classes](Shannon/Fixed/Counts.lean)
and [induction on the exponent](Shannon/Fixed/Induction.lean) then
give exponential decay in the dimension at each fixed exponent.

## Projected capacity

For a measurable alphabet $A$, the [projected capacity](Shannon/Projected.lean)
takes the supremum of $\mu(K)^{1/n}$ over measurable sets with
$MK\subseteq A^n$ and a measurable potential $F$. On progressions
$x+z=2y$ in $K$ one needs $2F(y)\le F(x)+F(z)$, with equality only
if $L(x-y)=0$. The positive integers $M,L$ can differ.

* `projected_circle` proves $C(\mathbb T)=c_{\mathbb T}$. The version
  with $M,L$ powers of two is exactly the [value used by the shared
  recursion](Shannon/ProjectedArcs.lean).
* `projected_products` gives $C(A^n)=C(A)^n$ and
  $C(A)C(B)\le C(A\times B)\le C(A)\mu(B)$, including the upper
  bound with the factors reversed.
* [Ordered blocks](Shannon/BlockPrices.lean) allow each branch to read
  a different number of coordinates. Write $P_i$ for the allowed read
  coordinates before the terminal restriction, $Q_i$ for the terminal
  alphabet and $A$ for the initial alphabet. Then `torus_blocks` gives

$$
  \sum_i \mu(P_i) C(Q_i) \le C(A),\qquad
  \sum_i \mu(P_i) C(Q_i\times D) \le C(A\times D).
$$

  For any one chosen target, `torus_prices` produces multiplicative
  values $W$ with $C\le W\le\mu$, equal to $C$ at that target, and
  satisfying the first inequality for every such decomposition.
  The [reading rule](Shannon/Definitions.lean) with `split = False`
  is unconditional. With `split = True` one may distinguish preimages
  after boundedly many doublings, under the hypothesis $\rho=1$.
* Put $I_e=(-e,1)$ in angular units of period two. The [pooled
  estimate](Shannon/Pooled/Bound.lean) gives $2C(I_e)\ge 1+V(e)$
  for $0\le e\le 1/4$, where $V$ is `pooledGain`. At $e=0.18$,
  `projected_intervals` proves the cubic inequality and $C(I_e)>0.51233$.
* `common_arc_prices` assigns simultaneous values to arcs and unions
  of arcs for each of the two projected capacities, with equality at
  any chosen target. The [same coefficient](Shannon/Coefficient.lean)
  bounds the interval gain and, under $\rho=1$, the two-arc gain
  in (18) and (19) of `blocks.md`. The [one-interval test](Shannon/Spare/Single.lean)
  gives (20) of `arcs.md`. With $g(f)=2W(I_f)-1$ and
  $I=\int_0^{0.193}g(f)\thinspace df$, the [interval estimate](Shannon/Branched/Comparison.lean)
  and the [two-arc estimate](Shannon/Spare/Estimate.lean) give

$$
 I+0.089^2 c>0.0038684,\qquad I+0.089^2\eta>0.0033615 .
$$

  Here $c$ is the coefficient from (18) and (19).
  [Extending](Shannon/Trade.lean) to $0.194$ gives
  $\int_0^{0.194}g(f)\thinspace df\ge 0.00274$ and
  $\int_0^{0.194}g(f)\thinspace df + 0.094^2c\ge 0.0038684$.
  The coefficient $\eta$ is the supremum of the positive part of
  $(f-f^2/(4-6f)-3g(f))/(1+g(f))$ over $0<f\le 0.193$, as in (21).

## How the lower bounds are checked

The [certificate guide](Certificate.md) explains the two numerical
comparisons, their stopping arguments and the role of the recorded data.

1. [Ordered quotients](Shannon/Blocks.lean) and
   [simultaneous valuations](Shannon/Valuation.lean) make it possible
   to retain a whole induced problem in an ordered block. An ordered
   list is the special case of singleton blocks.
2. [Prices on products of arcs](Shannon/Prices.lean) play the same
   role for measurable alphabets. The recursion distinguishes a
   shared continuation rule on the two preimages of a doubled point
   from separate choices. Shared choices give the unconditional
   torus bound. Separate choices transfer directly to odd grids.
3. [The numerical argument](Shannon/Rates.lean) combines interval
   and plane estimates with recursion on rows. For the longer rows,
   [panel estimates](Shannon/Settlement.lean) account for variation
   between the tabulated endpoints. Lean checks the geometry,
   integration bounds and arithmetic for the
   [shared](Shannon/CircleRows.lean) and
   [separate](Shannon/CompositeRows.lean) choices.
4. [Finite corrections](Shannon/Corrections.lean) combine the uniform
   bound with additional finite calculations at the smaller moduli.
   The weighted square and cube estimates follow from the uniform
   bound. The physical ordered lists have independent proofs in
   [Lists](Shannon/Lists.lean) and [PlaneExample](Shannon/PlaneExample.lean).

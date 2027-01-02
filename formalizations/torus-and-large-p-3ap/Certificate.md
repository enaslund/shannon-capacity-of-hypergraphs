# Checking the two numerical bounds

The proof uses two recursions on the same circle, in coordinates of period
two. A real interval of length $a\le 2$ has probability $a/2$.
[Rates](Shannon/Rates.lean) supplies the two entry points. In each case we
fix a system of multiplicative prices $V$ exact at the full circle, then
assume its price $R$ is at most the proposed lower bound.

| Choices after a doubled reading | Assumed upper bound on $2R$ | Initial scale $t$ | Row ranges | Cells |
|---|---:|---:|---:|---:|
| Shared | 1.1662 | 1 | 26 | 357 |
| Separate | 1.1688 | 0.8904 | 52 | 2,769 |

The [parameters](Shannon/Settings.lean) and the [two final comparisons](Shannon/Conclusions.lean)
specify which inequalities each proof needs. The shared case gives a
lifting witness on the torus. The separate case transfers to every odd
grid because doubling is invertible there. It transfers to the torus under
the hypothesis $\rho=1$. The two stages for separate choices use the same
partition, with a different estimate on each cell at each stage.

## Why the comparisons suffice

For a real input $x$ consider the possible continuations $F(x)$ of a
partial word. The [invariant](Shannon/Demands.lean) rules out
$X+Y+Z=0$ whenever $X\in F(x)$, $Y\in F(y)$, $Z\in F(z)$ and
$x+y+z\le 0$. A change of variables turns a forbidden earlier midpoint
into one of these zero sums. A tree indexes the coordinates that the
different tests may use. [Finite projections](Shannon/Budget.lean)
define the normalized price of the available continuations as a supremum.
The price lies between zero and one.

Write $T$ for the trial function, a linear spline on 1,600 equal intervals
from $-1/2$ to $1/2$ with $T(1/2)=1$. A lower estimate $f$ is attainable
if some increasing family satisfying the invariant has price at least
$f(x)$ at every $x>-1/2$. [The row argument](Shannon/Trial.lean) first
uses the interval and plane estimates to attain $tT+\varepsilon$ for
some $\varepsilon>0$.

* For shared choices, evaluation at $1/2$ contradicts the upper bound one.
* For separate choices, start with $tT$. For each $1\le s\le 1/t$ the
  second comparison takes an attainable $stT$ to $stT+\varepsilon$.
  Since $stT\le 1$, it also gives $(1+\varepsilon)stT$.
  [Iteration](Shannon/Ascent.lean) makes the price at $1/2$ exceed one.

These contradictions give strict inequalities in both cases.

## The interval estimate

For the initial planes we need a lower bound on a linear combination
of the interval prices. Write $g(f)=2V(I_f)-1$. One
[product of twelve intervals](Shannon/Branched/Figures.lean) suffices.
Each read chooses from one of four consecutive bins with endpoints
$0.093682$, $0.117968$, $0.147073$, $0.162563$, $0.193$.

* [Reflection about the midpoint](Shannon/Branched/Pairs.lean)
  gives two choices in a bin with mean price at most the bin average.
  A [reserve test](Shannon/Branched/Reserve.lean) permits a larger
  set of endpoint letters. [The real recurrence](Shannon/Branched/Model.lean)
  bounds the resulting payments.
* [Linear interpolation](Shannon/Branched/Quadrature.lean) uses 256
  subintervals per unit. Each payment is a difference of convex functions.
  The increase of a supporting slope bounds the error on a mesh cell.
  These increases telescope, giving a bound on every integration window.
* [The integer calculation](Shannon/Branched/Accounts.lean) carries
  a constant term and five coefficients for the reserve and bin
  prices. [The logarithm inequality](Shannon/Branched/Tangent.lean)
  $\log u\le u-1$ handles a price division by adding the constant term
  to the relevant coefficient. [Rounding](Shannon/Branched/Rounding.lean)
  includes the accumulated integration error and the loss from
  recording each final term to nine decimal places.
* [The comparison](Shannon/Branched/Comparison.lean) then gives
  $\int_0^{0.193}g(f)\thinspace df + 0.089^2c>0.0038684$ for the common
  coefficient $c$. [Integrating a linear lower bound](Shannon/Trade.lean)
  on $[0.193,0.194]$ extends this estimate to the range used in the
  [plane calculation](Shannon/PlaneIntegral.lean).
  [The tangent at 0.075](Shannon/Spare/Estimate.lean)
  gives the corresponding estimate for separated pairs.

## What the kernel checks

[Short rows](Shannon/ShortCheck.lean) use one-coordinate estimates.
For longer rows the allowed interval can have two different preimages.
The data in [CircleRows](Shannon/CircleRows.lean) and the groups imported
by [CompositeRows](Shannon/CompositeRows.lean) subdivide the range of
inputs and then subdivide the columns in each range. Each piece states
a choice of test and rational bounds at its corners.

1. [Controls](Shannon/Controls.lean) decodes the endpoints and choices.
   [Batches](Shannon/Batches.lean) checks that adjacent pieces fit,
   verifies the hypotheses of the chosen estimates and adds the results.
2. [Chord bounds](Shannon/Blend.lean) control the error in linear
   interpolation using $v(1-v)(x-y)^2$ at interpolation fraction $v$.
   [Settlement](Shannon/Settlement.lean) combines the bounds on the
   whole panel. Consequently the check covers the intervals between
   the tabulated points.
3. [Receipts](Shannon/Receipts.lean) stores each subtotal in four
   48-bit fields. The entries represent two endpoint prices, the
   negative of an error bound and the coefficient of the increase.
   [Dual](Shannon/Dual.lean) checks two sets of subtotals against the
   same partition. [Cover](Shannon/Cover.lean) joins adjacent ranges.

All rounding inequalities refer to rational numbers. The representation
in [Exact](Shannon/Exact.lean) uses $(p-n)/d$ with $d>0$.
The `eval%` expressions compute candidate data. Each use depends on a
proof of the corresponding check by kernel reduction (`decide +kernel`).
For example, in [the first group](Shannon/Composite0.lean), `c0` proposes
subtotals, `h0` proves the check, and `slab0` applies the mathematical
bound. Only the verified inequalities enter the proof.

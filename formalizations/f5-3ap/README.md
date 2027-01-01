# Progression-free sets over the five-element field

Let $r_3(n)$ be the largest size of a subset of $\mathbb F_5^n$ in which
$x+z=2y$ implies $x=y=z$. We prove

$$
\lim_{n\to\infty} r_3(n)^{1/n}
= \Theta(P_{5,3}) > 3.341473276251713614155991730449.
$$

We also prove a bound in the punctured cube $(\mathbb F_5^\times)^n$.
All coordinates of all its vectors are nonzero. Here are the three
constructions, with exact rational lower bounds.

| Alphabet | Period in field coordinates | Strict lower bound | Theorem in `Shannon` |
| --- | ---: | ---: | --- |
| Full | 123 | 3.341473276251713614155991730449 | `f5_3ap_record` |
| Full, singleton construction | 63 | 3.341140289256059186233246475504 | `f5_singleton_bound` |
| Nonzero | 237 | 3.303563351305440025333591073134649061540551 | `f5_nonzero_record` |

[Challenge.lean](F5AP/Challenge.lean) gives the definitions and statements
using only Mathlib. [Solution.lean](F5AP/Solution.lean) proves them.
The midpoint role belongs to the same word in every coordinate.
A code is an indexed family of words for which every coordinatewise
progression has all three indices equal. This implies injectivity by
the diagonal test. Capacity is the supremum of $|C|^{1/n}$ over all
codes $C$ of positive length $n$.

* `f5_3ap_growth` and `f5_nonzero_growth` identify the limits for the
  two cubes. [Field](F5AP/Field.lean) proves that the maximum code size
  in each dimension equals Mathlib's `addRothNumber` of the cube.
* `large_f5_3ap_free` and `large_f5_nonzero_3ap_free` give sets satisfying
  Mathlib's `ThreeAPFree` with more than $b^n$ elements for every sufficiently
  large $n$, where $b$ is the respective full or nonzero bound.

## How the construction works

For a fixed target, use one multiplicative valuation $V$ of finite
alphabets that equals the capacity of that target. A price for $A$
means a lower bound on $V(A)$. Write $E(A,B,C)$ for the assertion
that no midpoint in $A$ has endpoints in $B,C$. This is `Apart A B C`
in [Value](F5AP/Value.lean). The order of the arguments matters.

If $E(A,A,B)$ and $E(A,B,B)$ hold, then $V(A\cup B)\ge V(A)+V(B)$.
Indeed, in the binary quotient the midpoint label $A$ forces both
endpoints to have label $A$. Among words of equal Hamming weight this
forces all three label words to agree. Summing over the possible weights
costs a factor of at most $n+1$, which disappears on taking growth rates.

[Period](F5AP/Period.lean) maintains two suffix sets $X,Y$ with
$E(Y,X,X)$. A layer changes their price column by a nonnegative
two-by-two matrix. A `Room` bounds the value of the ambient alphabet in a
positive unit. Units multiply on products, so we can use integer prices
and costs throughout the recursion. If a period with matrix $M$ and
cost $d$ satisfied $Mw\ge(d+1)w$ for a positive column $w$, then after
$n$ iterations the prices would grow by at least $(d+1)^n$ while the
ambient cost grows by $d^n$. This is the contradiction in `Step.impossible`.
The starting pair can consist of two singletons in a fixed auxiliary
alphabet. Its cost is independent of the number of iterations. Only
the factors added by the period need the stated coordinate restrictions.

[Order](F5AP/Order.lean) separates comparisons within a prefix from
those involving a reserved tail. This lets the old suffix condition
handle two endpoints in the other list.

* [Singleton](F5AP/Singleton.lean) proves the 63-coordinate bound
  independently. A shared pivot pays 15 and 17 in the two lists with
  a 36-point transition. Two passes through the possible second marks
  visit the positions in opposite directions. The period is $F U^8$.
* [Punctured](F5AP/Punctured.lean) starts with a different pivot.
  Its 21 simultaneous extensions and 57 upper steps give
  $3(1+21+57)=237$ nonzero coordinates. Two four-point tails are
  copies of the nonzero alphabet, so their prices scale with its value.

## The refined period

A three-digit point $(a,b,c)$ is stored as $25a+5b+c$.
[Field](F5AP/Field.lean) tests a midpoint $y$ and an endpoint $x$
by looking for $2y-x$ in a bit mask. [Grid](F5AP/Grid.lean)
extends the test to ordered tiles and rectangles. Lean proves the
soundness of these tests and evaluates the finite instances in the kernel.

| Files | Part of the proof |
| --- | --- |
| [Catalogue](F5AP/Catalogue.lean), [Quotients](F5AP/Quotients.lean) | Price the seven-point and eight-point alphabets by ordered sums in small powers. Check three products with eleven-point alphabets. |
| [Letters](F5AP/Letters.lean), [Markers](F5AP/Markers.lean), [Upper](F5AP/Upper.lean) | Extend a final group of markers against a larger alphabet and check the pair cuts. Build the unrestricted and restricted upper steps. |
| [Seed](F5AP/Seed.lean), [SecondRow](F5AP/SecondRow.lean) | Start the second row with four pivot points. Retain 76 triples at the fifth step and restart the pair cuts. |
| [Ends](F5AP/Ends.lean), [Passes](F5AP/Passes.lean) | Transfer 0, 33 or 34 terminal pairs between the two passes. Keep track of the second mark relative to position six. |
| [FirstRow](F5AP/FirstRow.lean), [Closing](F5AP/Closing.lean), [Weave](F5AP/Weave.lean) | Induct on the first mark, reserve single marks for the end and handle pivot 96. |
| [Openings](F5AP/Openings.lean), [Layers](F5AP/Layers.lean) | Interleave the first two positions and prove the exclusion between rows. The resulting matrices are certified by `eleven_valid` and `twelve_valid`. |

The last step uses the same valuation on every alphabet, with
$V(\mathbb F_5)=\Theta(P_{5,3})$. The eight-point block $G$ occurs
in two kinds of inequalities. Its third power gives
$V(G)^3\ge 311+3w+3V(G)$, where $w$ is the seven-point lower bound.
For each of the three eleven-point blocks $D$, the product order gives

$$
(V(G)-2)V(D)\ge 38+V(\mathbb F_5^\times)+w.
$$

A larger $V(G)$ improves the single marks but weakens this estimate
for $V(D)$.

[Differences](F5AP/Differences.lean) and [Columns](F5AP/Columns.lean)
control this trade on the columns used in the proof. Write $p$ for
the price of the nonzero line and $u$ for the common lower bound on
the return blocks $D$, both in integer units. For each output $f$,
the loss on decreasing $(p,u)$ to $(a,b)$ is at most

$$
(p-a)\big(f(p+1,u)-f(p,u)\big)
 + (u-b)\big(f(p,u+1)-f(p,u)\big).
$$

Lean proves this estimate by induction through the sums and products.
Rounding $V(G)$ down to $g+h$ in integer units, with $g$ the certified
lower bound, allows a decrease of at most $p-a+2h$ in the return price.
The increase in the single marks covers the part due to $h$.

[Record](F5AP/Record.lean) measures prices in units of $10^{-44}$ per
three-digit position. Suppose the full capacity is at most the proposed
bound. An auxiliary period with one nonzero and 62 unrestricted coordinates
forces

$$
V(\mathbb F_5^\times)>3.31758964083990190496102153039834512210.
$$

This is a conditional estimate for the valuation chosen for the full
alphabet. The independent nonzero bound uses a valuation chosen to
equal capacity on the nonzero alphabet.

In the auxiliary period, each unit lost on the line reduces the
budget for the restricted triple by 11 units. The bounds
on the forward differences show that this saving covers the resulting
loss in both outputs.
At the forced price, the unrestricted period
$L_{11}L_{12}$ has $60+63=123$ coordinates and grows strictly faster
than the ambient bound. This gives the contradiction.

## Reproducing the checks

With Elan installed, run the following from the repository root.
The sandboxed comparator uses Bubblewrap on Linux. The cache command
downloads precompiled Mathlib files and can be skipped if already cached.

```sh
cd formalizations/f5-3ap
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
lake comparator --paranoid
```

The comparator builds `F5AP.Challenge` separately. Its seven `sorry`
warnings are the deliberate statement placeholders. The default build
imports only `F5AP.Solution` and its dependencies.
[comparator.json](comparator.json) checks all seven theorems with no
definition holes and permits only `propext`, `Classical.choice` and
`Quot.sound`. The last command also runs the external checkers bundled
with Lean.

The [manifest](lake-manifest.json) pins the
[Shannon library](https://github.com/enaslund/shannon-capacity-of-hypergraphs/tree/1e7bc01807d43ca7062c0b134398aefc1b3e1aaf/formalizations/2026-12-30-capset-sunflower-bound)
for `Shannon.Global` and `Shannon.RateLimit`. The mathematical sources are
the 30 December 2026 findings, the marked-pivot construction notes and
the associated finite witnesses in `enaslund/lower-bounds-shannon-capacity`.
[formalization.yaml](formalization.yaml) records their revision, file paths
and theorem correspondence. All data needed to check the proof are in
Lean. No research checkout, generator or external numerical calculation
is needed.

The Palomar project directory is `formalizations/f5-3ap`.

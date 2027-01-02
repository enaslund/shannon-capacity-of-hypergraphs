# Capflower capacity

Let $C=\Theta(CF)$, $\Gamma=\Theta(C_3)$, $\sigma=\Theta(S_2)$ and
$U=\Theta(A_2)$. The main result is

$$
\boxed{\displaystyle C> f(\Gamma),\qquad
f(g)=\max\left\lbrace\frac{4613g}{2866g+1},\sqrt[4]{\frac{85g}{29}}\right\rbrace.}
$$

For any $0<g\le\Gamma$, the [transfer theorem](Capflower/Lower.lean)
gives $C>f(g)$. Both functions are increasing. The rational bound
is stronger at $2.24538$ and the fourth root is stronger at $2.3$.
Neither requires a numerical sunflower bound. The two proofs share
the same [nine-word construction](#the-nine-words).

For the upper comparison, [the lift](#upper-bounds) proves
$3C\le\Gamma^2$. The inequality is
[strict for every finite code](#why-the-finite-comparison-is-strict).
A polynomial bound gives $3C<\Gamma^2$ when $4\Gamma^6>729$.
Unconditional strictness at the supremum remains unresolved here.
In the other direction, [ten triples on six points](#a-strict-square-bound)
give $729\Gamma<728C^2$.

The [decimal corollaries](Capflower/Lower.lean) use exact rationals.
Even the elementary capset input $2$ suffices for $1.60923007$.
Using $3C\le\Gamma^2$ with the first fraction gives a stronger
unconditional result.

| Assumption | Consequence |
|---|---|
| $\Gamma\ge 2$ | $C>1318/819>1.60923007$ |
| None | $C>40543657/25193274>1.60930480$ |
| $\Gamma\ge 2.24538$ | $C>517896897/321812954>1.60931028$ |
| $\Gamma>2.24539135$ | $C>207159805951/128725832182>1.609310287$ |
| $\Gamma\ge 2.2454$ | $C>51790151/32181582>1.609310288$ |
| $\Gamma\ge 2.3$ | $C>1.61134$ |

The fourth row uses the input from the
[capset project](../capset-sunflower/README.md).
The [proof guide](Certificate.md) explains the finite inequalities.
Run `python3 check_certificate.py` in this directory to reproduce the
arithmetic with exact fractions. This optional check is independent of Lean.
To use a new capset estimate in Lean, apply `capflower_of_capset`.

```lean
import Capflower

open Shannon
example {g : ℝ} (hg : 0 < g) (h : g ≤ capacity C3) :
    max (4613 * g / (2866 * g + 1)) (Real.sqrt (Real.sqrt (85 * g / 29))) < capacity CF :=
  capflower_of_capset hg h

example (h : 2 ≤ capacity C3) : 1.60923007 < capacity CF :=
  capflower_lower h

example : 1.60930480 < capacity CF :=
  capflower_unconditional

example (h : 2.24538 ≤ capacity C3) : 1.60931028 < capacity CF :=
  capflower_lower_refined h

example (h : 2.3 ≤ capacity C3) : 1.61134 < capacity CF :=
  capflower_power_decimal h

example (h : 2.24539135 < capacity C3) : 1.609310287 < capacity CF :=
  lt_trans (by norm_num) (max_lt_iff.mp (capflower_of_capset (by norm_num) h.le)).1

example (h : 2.2454 ≤ capacity C3) : 1.609310288 < capacity CF :=
  lt_trans (by norm_num) (max_lt_iff.mp (capflower_of_capset (by norm_num) h)).1
```

## Definitions and comparisons

A code is a set of words such that any three words forming a weak triple
in every position are all equal. The test includes repetitions. Capacity
is the supremum over positive lengths $n$ of the $n$-th root of the largest
code size.

* In $CF$ a triple in $\mathbb F_3$ is weak if its sum is $0$ or $1$.
  In $C_3$ only sum $0$ is weak.
* In $S_2$ the weak binary triples have zero, one or three ones.
* In $A_2$ the letters are $0,1,2$. If any entry is zero, the other
  two must agree. All triples without a zero are weak.
* The relation $D$ removes the all-distinct triples from $CF$. Its
  proper triples are $001,112,220$ and their permutations.

The [statement file](Capflower/Challenge.lean) gives the definitions and
claims. The [solution](Capflower/Solution.lean) exports them in the
namespace `Shannon`. The product $\boxtimes$ tests both relations on
each triple of pairs. Write $P=\Theta(C_3\boxtimes S_2)$ and
$J=\Theta(C_3\boxtimes D)$. In the last two rows $M$ is the size of a code
of length $n>0$ and $r$ is independent of the code and length.

| Lean theorem | Conclusion |
|---|---|
| [`capflower_of_capset`](Capflower/Lower.lean) | $0<g\le\Gamma\ \Longrightarrow\ C>f(g)$ |
| [`capflower_rational`](Capflower/Lower.lean) | $C>4613\Gamma/(2866\Gamma+1)$ |
| [`capflower_power`](Capflower/Power.lean) | $29C^4>85\Gamma$ |
| [`capflower_cubic`](Capflower/Bounds.lean) | $C^3\ge\Gamma+2C(\sigma-1)$ |
| [`capflower_quartic`](Capflower/Quartic.lean) | $C^4\ge\Gamma+\Gamma^2(\sigma-1)$ |
| [`capflower_sixth`](Capflower/Sixth.lean) | $C^6\ge\Gamma^2+2C(\Gamma+C)(U-1)$ |
| [`capflower_four`](Capflower/Bounds.lean) | $C^3\ge 4$ |
| [`sunflower_le_capflower`](Capflower/Bounds.lean) | $\sigma\le C$ |
| [`capset_le_capflower_sq`](Capflower/Bounds.lean) | $\Gamma\le C^2$ |
| [`capflower_square`](Capflower/Square.lean) | $729\Gamma<728C^2$ |
| [`capflower_product`](Capflower/Shear.lean) | $2C\le P$ |
| [`capset_sunflower_product`](Capflower/Shear.lean) | $\Gamma\sigma\le P$ |
| [`capflower_joint_cubic`](Capflower/Shear.lean) | $P+2C\sigma(\sigma-1)\le\sigma C^3$ |
| [`capflower_cycle_product`](Capflower/Cycle.lean) | $3C\le J\le\Gamma^2$ |
| [`cyclic3_le_two`](Capflower/Cycle.lean) | $\Theta(D)\le2$ |
| [`capflower_activation`](Capflower/Solution.lean) | $464\Gamma^3\le6885\ \Longrightarrow\ \Gamma\Theta(D)<3C\le J$ |
| [`capflower_parabola`](Capflower/Bounds.lean) | $3C\le\Gamma^2$ |
| [`capflower_upper`](Capflower/Upper.lean) | $4C^3\le27$ |
| [`capflower_lt_capset`](Capflower/Upper.lean) | $C<\Gamma$ |
| [`capflower_lt_sunflower_add_one`](Capflower/Upper.lean) | $C<\sigma+1$ |
| [`capflower_parabola_of_large_capset`](Capflower/Upper.lean) | $4\Gamma^6>729\ \Longrightarrow\ 3C<\Gamma^2$ |
| [`capflower_finite`](Capflower/Finite.lean) | $3^nM\le r\Gamma^{2n}$ for some $0<r<1$ |
| [`capflower_rate`](Capflower/Finite.lean) | $3M^{1/n}<\Gamma^2$ |

### Weighted comparisons

For nonnegative weights $u$, write $\Theta(H;u)$ for the supremum
of the $n$-th roots of the [weighted code sizes](Capflower/Weighted.lean)

$$
\sum_{a\in A}\prod_{i=1}^n u(a_i).
$$

Write $P(x,y)$ for the capacity of $C_3\boxtimes S_2$ with weight
$x$ or $y$ according as the bit is zero or one. Thus $P=P(1,1)$.
Use $x\ge 0$ and $y>0$ in the following [statements](Capflower/Joint.lean).
The signed weights are in the order center, first arm, second arm.

| Lean theorem | Conclusion |
|---|---|
| `capflower_weighted_cubic` | $\Theta(S_2;2C,\Gamma)\le C^3$ |
| `capflower_weighted_quartic` | $\Gamma\Theta(S_2;\Gamma,1)\le C^4$ |
| `capflower_weighted_sixth` | $\Theta(A_2;\Gamma^2,4C\Gamma,4C^2)\le C^6$ |
| `capset_sunflower_weighted` | $\Gamma\Theta(S_2;x,y)\le P(x,y)$ |
| `capflower_weighted_shear` | $(x+y)C\le P(x,y)$ |
| `capflower_weighted_cycle` | $(x+y)J\le 3P(x,y)$ |
| `capflower_weighted_parabola` | $J\le P(2,1)\le\Gamma^2$ |
| `capflower_weighted_joint` | $P(\Gamma,1)\le C^4$ |
| [`sunflower_weighted_gap`](Capflower/Square.lean) | $\Theta(S_2;t,1)>(729/728)^2t$ for $0<t\le3$ |

## The nine words

Choose a simultaneous valuation $V$ attaining $C$. It dominates the
unweighted capacities, multiplies under products and allows independent
blocks to be replaced by their total weights. Write $g=V(C_3)\ge\Gamma$
and let $S(x,y)$ denote the value of $S_2$ with weight $x$ on zero and
$y$ on one.

In $CF^3$ use the [following words](Capflower/Cube.lean).

| Block | Words |
|---|---|
| First, label 0 | 002, 122 |
| First, label 1 | 010, 220 |
| First, label 2 | 111, 201 |
| Second | 102, 211, 020 |

Each of the three displayed pairs is independent. Within the first block, weak triples of
words project to weak triples of labels in $CF$. Within the second they
project to $C_3$. Every mixed weak triple uses two words from the first
block. Therefore

$$
C^3\ge S(2C,g).
$$

Here $2C\ge g$ follows from $C^3\ge4$ and $g\le3$. Raising the second
weight to $2C$ increases the value by at most $2C-g$. Homogeneity gives
$C^3\ge g+2C(S(1,1)-1)$, proving the cubic.

For the [twelve-word construction](Capflower/Quartic.lean) take
$t,z\in\mathbb F_3$ and $a=\mathbf 1_{t=1}$. The two blocks in
$CF^4$ have nine and three words, respectively.

$$
u(t,z)=(z+a+t,z+a,z+a-t-1,-z+a),\qquad v(z)=(z,z,z,-z).
$$

Within either block a weak triple forces the indices to sum to zero.
Every mixed weak triple uses two words from the first block.
Thus $C^4\ge S(g^2,g)$. Raising the second weight to $g^2$ as above
proves $C^4\ge g+g^2(S(1,1)-1)$. Taking the same valuation on
$C_3\boxtimes S_2$ gives

$$
\Gamma\Theta(S_2;\Gamma,1)\le P(\Gamma,1)
\le gS(\Gamma,1)\le gS(g,1)\le C^4.
$$

The [signed comparison](Capflower/Sixth.lean) uses the two arms
$\lbrace 01,10 \rbrace$ and $\lbrace 00 \rbrace$ opposite the center $11$ in $S_2^2$. At binary weights
$(2C,\Gamma)$ their weights are $4C\Gamma$ and $4C^2$, and the
center has weight $\Gamma^2$. Apply the cube twice.

## A strict square bound

Here is how the quartic strengthens the reflected-line inequality
$\Gamma\le C^2$. Use the six-point construction of
[Abbott, Hanson and Sauer](https://www.sciencedirect.com/science/article/pii/0097316572901033).
The [ten triples](Capflower/Square.lean) are

$$
123,\ 124,\ 135,\ 245,\ 345,\ 236,\ 146,\ 346,\ 156,\ 256.
$$

They intersect pairwise and form a binary code when read as sets of
ones. Add the empty word as a separate block. A mixed weak triple
must use the empty word twice. With $F(t)=S(1,t)$ we get
$F(t)^6\ge F(10t^3)$. Three iterations and the slope bound
$F(t)\ge t+1/2$ give

$$
F(1/3)^{216}\ge F(10^{13}/3^{27})
\ge \frac12+\frac{10^{13}}{3^{27}}
\gt \left(\frac{729}{728}\right)^{432}.
$$

This holds for every valuation. Choosing one attaining the weighted
binary capacity and using $1/\Gamma\ge1/3$ gives
$\Theta(S_2;\Gamma,1)>(729/728)^2\Gamma$. Multiplying by $\Gamma$
and using the quartic proves $729\Gamma<728C^2$.

## From the cube to the rational lower bound

Put $d=(2866+1/g)/4613$. If $dC\le1$, monotonicity and
homogeneity give

$$
S(2d^2,gd^3)\le C^{-3}S(2C,g)\le1.
$$

[Normalization](Capflower/Normalization.lean) proves this reduction.
[The finite certificate](Capflower/Certificate.lean) excludes the last
inequality. It uses the same valuation throughout. In particular, no
step assumes that $V$ attains the capacities of $C_3$ or $S_2$.

The [proof guide](Certificate.md) gives the two product constructions,
the recurrence for the parity classes and the final integer check.
The proof uses 20 binary and 12 ternary contact points. The 48 inequalities
combine these lines so that every unknown cancels up to a bounded
remainder. The strict margin exceeds that remainder after rounding.
Thus $C>1/d\ge4613\Gamma/(2866\Gamma+1)$.

To eliminate the input, combine the first bound with the parabolic
lift and cancel the positive factor $\Gamma$. This gives

$$
3\cdot4613<\Gamma(2866\Gamma+1).
$$

At $2.19725$ the right side is less than $3\cdot4613$.
Thus $\Gamma>2.19725$ and substituting this value into the first
fraction proves `capflower_unconditional`.

## A fourth root bound by AM–GM

Here is a separate short proof of $29C^4>85\Gamma$. Put
$w=1/\lambda$, where $\lambda$ is the right derivative of $S(t,1)$
at $t=0$. We use $S(a,b)\ge b+a/w$.

Consider [three binary positions](Capflower/Triangle.lean) of weights
$(t,1)$, where zero means present. The nonempty even supports form a
triangle of value $gt^2$. The odd supports have value at least
$S(t^3,3t)$ by grouping the full support separately from the singletons.
Any weak triple with one empty support has its other two supports equal.
As in the [parity argument](Certificate.md#the-three-parity-inequalities),
the signed estimate therefore gives

$$
2 S(t,1)^3\ge w+3t+t^3/w+gt^2.
$$

Set $t=2C/g$, $z=w/t$, $D=C^4/g$. The inequality
$g S(t,1)\le C^3$ and the slope estimate give the first inequality
below. The display above gives the second.

$$
C+C/z\le D,\qquad 3+2C+z+2D/(C^3 z)\le D^2.
$$

Suppose $D\le q=85/29$. Both inequalities still hold with $D$
replaced by $q$, as one sees by dividing the second by $D^2$.
Put $y=2q/(C^3z)$. Then $C^3zy=2q$ and

$$
3+2C+z+y+0.065(C+C/z)\le q^2+0.065q.
$$

Apply [AM–GM](Capflower/Power.lean) to each row of the following table.
The products are constant multiples of $C^3zy$, so the last column
can be checked by raising to the fifth and sixth powers, respectively.

| Terms | Lower bound on their mean |
|---|---|
| $0.653C$ three times, $0.86z$, $0.925y$ | $>1.05362$ |
| $0.053C$ twice, $0.07z$ twice, $0.065C/z$, $0.075y$ | $>0.08559$ |

The left side therefore exceeds $3+5(1.05362)+6(0.08559)$, which
is greater than $q^2+0.065q$. This proves $C^4/g>85/29$.

## Two product capacities

The [additive shear](Capflower/Shear.lean) labels a capset letter and a
bit by their sum modulo three. With binary weights $x,y$ this gives
$(x+y)V(CF)\le V(C_3)S(x,y)$. In particular $2C\le P$. A valuation
attaining $P$ also gives $P\ge\Gamma\sigma$.

To see the refinement of the cubic, take a valuation attaining $C$
and put $s=S(1,1)$. We have $P\le gs$ and

$$
\sigma(g+2C(s-1))=gs+2C\sigma(\sigma-1)+(s-\sigma)(2C\sigma-g).
$$

The last term is nonnegative, which proves the refined inequality.
It gives the original cubic on using $P\ge\Gamma\sigma$.

For $J$, replace the bit by a [cyclic letter](Capflower/Cycle.lean).
Addition gives three independent representatives per label. In the
other direction, take three disjoint copies of the binary alphabet
with weights $x,y$. In copy $i$ label the two letters $i,i+1$ modulo
three. Each label receives both weights. Every proper weak triple
projects to a cyclic triple. Hence $(x+y)V(D)\le 3S(x,y)$ for
every valuation.

Choose a valuation attaining $P(x,y)$. Multiply this last inequality
by its capset value and use $J\le V(C_3)V(D)$. Choosing a valuation
attaining $\Gamma$ gives $P(2,1)\le\Gamma^2$, since grouping two of
the three capset letters gives the weighted binary alphabet $(2,1)$.
In particular

$$
3C\le J\le P(2,1)\le\Gamma^2.
$$

On a code for $D$, the matrix with entries
$\prod_j(1+x_j-y_j)$ over $\mathbb F_3$ is the identity. It has rank
at most $2^n$ by expansion, giving $\Theta(D)\le2$. When
$464\Gamma^3\le6885$ the fourth root bound gives
$3C>2\Gamma\ge\Gamma\Theta(D)$. Thus $J$ is strictly larger than the
product of the separate capacities throughout this range.

## Upper bounds

The [parabolic lift](Capflower/Comparisons.lean) replaces a letter $a$
by the three points $(x,a+x^2)$. In a zero-sum triple the first
coordinates are equal or all distinct. Their squares sum to $0$ or $2$,
respectively. Thus the labels sum to $0$ or $1$, and within one label
the points must coincide. This gives $3C\le\Gamma^2$.

The [additive shear](Capflower/Shear.lean) shows that equality would
force $S(2,1)=\Gamma$ for every valuation attaining $\Gamma$. It
would also force $J=P(2,1)=\Gamma^2$. The
polynomial bound below gives strict inequality if $4\Gamma^6>729$.
The unconditional parabolic comparison remains non-strict.

The [polynomial proof](Capflower/Polynomial.lean) uses
$\prod_i(1+x_i+y_i+z_i)$ over $\mathbb F_3$. On a code this is the
diagonal tensor. Every monomial has degree at most $\lfloor n/3\rfloor$
in at least one of the three words. [Two disjoint interpolation sets](Capflower/Interpolation.lean)
then bound the code size by $2\sum_{j\le n/3}\binom nj$.
[Taking powers](Capflower/Upper.lean) removes the factor two.

### Why the finite comparison is strict

The [finite theorem](Capflower/Finite.lean) gives a number $0<r<1$,
independent of $n$, such that every length-$`n`$ capflower code $A$ satisfies

$$
3^n |A|\le r\thinspace\Gamma^{2n}.
$$

In particular `capflower_rate` gives $3|A|^{1/n}<\Gamma^2$. The factor
$r^{1/n}$ tends to one, so this does not establish strictness at the
supremum.

Here is the argument when $3C=\Gamma^2$, the only case that needs work.
Then $\Gamma<3$ since $C<\Gamma$. Fix a valuation attaining $\Gamma$.
Its weighted capset value satisfies $K(a,b,c)\ge a+b+dc$ for some $d>0$
by the [supporting line at zero](Capflower/Gain.lean). Choose $k\ge1$
with $(\Gamma/3)^k<d$.

For $n\ge k$, group the lifted points by their first $k$ free parabola
coordinates. Each prefix has $3^{n-k}|A|$ points. Replace the zero
fiber by the full remaining product $Y$. Split all nonzero prefixes
into two classes with $p$ and $-p$ in different classes. The original
lift was a capset, so every mixed line now meets the zero fiber and
two opposite prefixes. Applying the supporting line gives

$$
(3^k-1)3^{n-k}|A|\le(\Gamma^k-d)V(Y)
\le(\Gamma^k-d)\Gamma^{2n-k}.
$$

The ratio $3^n|A|/\Gamma^{2n}$ is therefore at most
$(1-d/\Gamma^k)/(1-3^{-k})<1$. Apply this to $k$ concatenated copies
and take a $k$-th root to cover all positive lengths.

## Checking the proof

The Lake manifest pins the shared `Shannon` library to
[`1e7bc01`](https://github.com/enaslund/shannon-capacity-of-hypergraphs/tree/1e7bc01807d43ca7062c0b134398aefc1b3e1aaf/formalizations/2026-12-30-capset-sunflower-bound).
The solution imports the valuation and certificate lemmas from that
revision. It does not import the numerical capset or sunflower theorems.
From the repository root with Elan installed, run

```sh
cd formalizations/capflower
lake exe cache get
lake build
lake comparator
lake comparator --paranoid
```

Comparator checks the 36 theorems listed in [comparator.json](comparator.json).
There are no definition holes. Every definition used by the statements,
directly or through other definitions, must have the same body in the
template and the solution. It uses Bubblewrap on Linux. The independent statement template
`Capflower.Challenge` contains the expected `sorry` placeholders.
`Capflower.Solution` proves every listed statement. Its public proofs use
only `propext`, `Classical.choice` and `Quot.sound`.

For [Palomar](https://palomar-registry.org/how-to-submit) the project
directory is `formalizations/capflower`. It contains
[comparator.json](comparator.json) and [formalization.yaml](formalization.yaml).

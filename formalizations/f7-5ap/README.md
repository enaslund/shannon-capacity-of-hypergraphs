# Five-term progression-free sets over $\mathbb F_7$

Let $r_5(n)$ be the largest size of a subset of $K^n$, $K=\mathbb F_7$,
containing no progression $a,a+d,a+2d,a+3d,a+4d$ with $d\ne 0$.
This Lean 4 project proves

$$
\lim_{n\to\infty}r_5(n)^{1/n}
=\Theta(P_{7,5})>5.767241112198>5.767117060902.
$$

The first decimal comes from a symmetric variant of the supplied
construction. The second is the bound in the 1 January 2027 findings.
Both are exact rationals. Write $x=\Theta(P_{7,5})$ and let $t$ be the
capacity of the induced relation on $K^\times$. We also prove

$$
t\ge \sqrt[3]{169},\qquad
x^{13}\ge (7^9-21\cdot 7^5)x^3+310\cdot21\cdot 7^5,\qquad
x>5.76530.
$$

## Statements

[Challenge.lean](F7AP/Challenge.lean) gives the definitions and eight
statements using only Mathlib. [Solution.lean](F7AP/Solution.lean)
proves them independently. The theorem names below are in `Shannon`.

| Theorem | Conclusion |
| --- | --- |
| `f7_5ap_record` | $x>5.767117060902$ |
| `f7_5ap_improved` | $x>5.767241112198$ |
| `f7_5ap_growth` | The limit for $r_5(n)$ equals $x$. |
| `large_f7_5ap_free` | Every sufficiently large dimension admits a set of size greater than $5.767117060902^n$. |
| `f7_5ap_quartic` | The displayed single-block inequality holds. |
| `f7_5ap_quartic_bound` | The single block gives $x>5.76530$. |
| `f7_5ap_nonzero` | $t\ge\sqrt[3]{169}$ |
| `f7_5ap_nonzero_growth` | The analogous limit for subsets of $(K^\times)^n$ equals $t$. |

A reading tests the same five words in the same order in every
coordinate. The test admits repeated words and constant progressions.
A code requires that any reading passing all coordinate tests have
all five indices equal. Capacity is the supremum of $|C|^{1/n}$ over
finite codes of positive length $n$. [Growth](F7AP/Growth.lean)
passes in both directions between these codes and sets in the field.
For the punctured cube **every coordinate** of each vector must be
nonzero.

## Proof guide

### Scores and linear labels

For two scores $u,v$ on letters, the cost of a reading $a_0,\ldots,a_4$ is

$$
u(a_0)+u(a_4)+v(a_1)+v(a_3)-2(u(a_2)+v(a_2)).
$$

If all costs are nonnegative, group the codewords by the two score
totals. In each group every reading has total cost zero, so each
coordinate has cost zero. The number of groups grows at most
quadratically in the length. [Capacity](F7AP/Capacity.lean) and
[Score](F7AP/Score.lean) prove that this loss disappears at capacity.
[Operations](F7AP/Operations.lean) gives substitution, products,
powers and addition of capacities for separated pieces.

[Progressions](F7AP/Progressions.lean) proves a second way to refine
a test. Suppose a $d$-coordinate label reads a progression on every
edge. If the capacity after requiring a constant label is $c$, the
original capacity is at least $(x/7)^d c$. To see this, take an outer
code in $K^d$ and an inner code for the refined test. Group the resulting
words by the difference between the label word and the outer word.

### Two ways to mark a quartic block

Split ten coordinates as $(u,v,w,s)$ of dimensions $(4,3,2,1)$, with
$u=(A,B)$ a pair of plane vectors. Put

$$
\begin{aligned}
q(a,b)&=a^2+b^2,& Q(A,B)&=(q(A),q(B)),\cr
N(a,b,c)&=a^3+2b^3+4c^3-6abc,&
F(u,v,w,s)&=q(w+Q(u))+N(v)+s .
\end{aligned}
$$

Allow $F=-3e$ for a flag $e\in\lbrace 0,1 \rbrace$, with $e=1$ allowed only
at marked values of $u$. On a progression the fourth difference gives

$$
q(Q(d_u))+e_0+3e_1-e_2+3e_3+e_4=0.
$$

[Forms](F7AP/Forms.lean) shows that a fixed level of $F$ forces a
constant reading by testing the four leading coefficients in turn.
For readings that use both levels, we give two ways to fix $u$.

* [Plane](F7AP/Plane.lean) marks the 21 points with $B=0$ and $A$
  marked in `plane.txt`. If $B$ moves, exactly one flag is high and
  the score on $q(B)$ gives strict cost. With $B$ fixed, the scores
  on $(A,e)$ from the table force $A$ to be fixed too.
* [Radial](F7AP/Radial.lean) marks $u$ when $(q(A)^2,q(B)^2)$ is
  $(0,0)$, $(2,0)$ or $(0,4)$. This gives $1+16+16=33$ marks and a
  table of just 16 score triples. The check takes a high position as
  origin, where one plane vector vanishes. For the other plane, if the
  norm along the line is $a+bt+ct^2$, then $4ac-b^2$ is a square.
  It is the square of twice the determinant of the point and the step.
  This reduces the number of possible readings to test.

For the symmetric table the low and high scores have the form
$(u,v)$ and $(u-2z,v+z)$ within each squared-norm pair. To find them,
we required nonnegative cost on every allowed reading and cost at
least one when the four-vector moves. These are linear inequalities.
Lean checks the integer solution directly.

Add three padding coordinates. Away from the chosen marks the padding
is free. At a chosen mark its color determines the flag, and a further
score fixes the padding as soon as the fourth difference of the flags
vanishes. Solving for $s$ leaves $7^5$ choices for $(v,w)$.
[Block](F7AP/Block.lean) proves that the padded block has capacity at least

$$
A_m(x)=(7^9-m\cdot 7^5)x^3+310m\cdot 7^5
\qquad(m=21\text{ or }33).
$$

The ambient space has capacity $x^{13}$. The first choice gives the
requested single-block inequality. The lift uses the second.

### One scalar for many blocks

Use $k$ padded blocks, one scalar $z$ and six auxiliary coordinates.
Set $J(a,b)=(-b,a)$. At $z\ne0$ use the high level $-3$ if
$z^3=1$ and $-5$ otherwise. In the latter case first apply

$$
(u,(a,b,c),w,s)\mapsto (3u,(2b,2c,a),2w,4s).
$$

This invertible linear transformation multiplies $F$ by four.
In both cases apply the inverse of $I-z^{-1}J$ to each $w$, then
multiply the ten block coordinates by $z$. Leave the padding unchanged
and allow all six auxiliary coordinates.

At $z=0$ require at least one block $b$ with
$Q(b_u)-Jb_w=0$, both plane components of $b_u$ nonzero, and
$N(b_v)\in\lbrace 1,4,5 \rbrace$. [Scalar](F7AP/Scalar.lean) checks the scalar
scores. In each of six exceptional mixed readings the physical
block has the form $b+zc$. In the variable $r=z^{-1}$ the expression
inside $q$ has zero quadratic coefficient. The normalized form is
therefore cubic with leading coefficient $N(b_v)$. There can be at
most two high flags, since each requires one of two affine plane
vectors to vanish. [Twist](F7AP/Twist.lean) interpolates the four
values at a common cube-root-of-unity multiple of $(6,1,4,5)$.
The weights $(5,5,6,5)$ give contributions $(3,6,3,3)$ at high flags.
Any sum of at most two of them lies in $\lbrace 0,2,3,6 \rbrace$, contradicting the
choice of $b$. This separates the two pieces.

For the zero piece use an auxiliary pair $(u_\ast,w_\ast)$ and write
$g_i=Q(u_i)-Jw_i$ and $g_\ast=Q(u_\ast)-Jw_\ast$. First fix the $4k$ labels
$u_i-u_\ast$. The $g_i$ and $g_\ast$ now have the same quadratic coefficient,
so the $6k$ labels $(v_i,g_\ast-g_i,s_i)$ are linear. Fix them too.
[Address](F7AP/Address.lean) supplies ten choices of $g_\ast$ with strict
scores on every proper quadratic reading. A constant address forces
the $u_\ast$ step to vanish, fixing the whole letter.

For each address $g_\ast$, a block qualifies when its label
$y_i=g_\ast-g_i$ equals $g_\ast$ and $N(v_i)\in\lbrace 1,4,5 \rbrace$.
The fraction of labels that qualify is
$171/(49\cdot343)$. Whenever at least one block qualifies, select
one from the label word and allow $48^2$ choices for its plane pair.
[Zero](F7AP/Zero.lean) counts these choices. The two projections in
[Projection](F7AP/Projection.lean) replace the factor $7^{10k}$ in the
count by $x^{10k}$. Including the free padding gives a further factor
$x^{3k}$. The nonzero piece contributes at least $t A_{33}(x)^k x^6$.
Adding the contributions and dividing by $x^{13k+6}$ gives the
[inequality in Lift](F7AP/Lift.lean) for every $k>0$,

$$
x\ \ge\
t\left(\frac{A_{33}(x)}{x^{13}}\right)^k+
\frac{23040}{x^6}\left(1-\left(\frac{16636}{16807}\right)^k\right).
$$

The right side decreases in $x>0$. [Bounds](F7AP/Bounds.lean) tests
$k=131$ at $R=5.767241112198$. Even using the smaller rational values
$5.528774813678$ for $t$ and $0.999684808896$ for $A_{33}(R)/R^{13}$,
the right side exceeds $R$. Thus $x\le R$ is impossible.

## Finite data and provenance

The source is `enaslund/lower-bounds-shannon-capacity`, worktree
`recursion-web-codex-f7-5ap`, findings `2027-01-01-f7-five.md` and
`data/constructions/2027-01-01-f7-five/`. These files were uncommitted
when transcribed. The table fingerprints below identify the inputs.

| Source | Data used in Lean | SHA-256 of the complete file |
| --- | --- | --- |
| `punctured.txt` | All 169 rows | `ad8c59c680189d171bf2a95a6304d9b68206046e8f622cafdce8c505f6773f2b` |
| `plane.txt` | All 49 rows | `1e5ca3af315e35959ef67cfcbdab79ea02e0768f1f19372fff6e7725d77af2f7` |
| `colors.txt` | All 310 rows | `0d79271645803daaa73dda74582f19ef60b8d2a6c11dca6a9aae7163128c9441` |
| `quadratic.txt` | Row `01679FGHST` | `7dbcd59e699b96e36b17ddfb167cf29b36dce0ee46b08e509da23fcb694ca96d` |

[Tables](F7AP/Tables.lean) embeds the two tables of triples.
The punctured table gives $t^3\ge169$ by strict cost on every proper
reading. For the colors it suffices to test proper readings whose
flags have fourth difference zero.
[Packed](F7AP/Packed.lean) proves and evaluates a simultaneous test
of all 343 starting triples per step. Three low bits in each field
absorb all possible carries from the preceding field.

The single-block proof uses the source plane and colors. For the
stronger bound, the symmetric marks, fixed ten-address set and larger
block count avoid the weighted estimates in `weights.txt` and the
enumeration of affine orbits in `planes.cpp`. Those auxiliary computations
are outside the Lean proof. Verification needs no external data files,
optimizer, native evaluation or research checkout.

## Reproducing the checks

The Palomar project directory is `formalizations/f7-5ap`. From the
repository root with Elan installed, run

```sh
cd formalizations/f7-5ap
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
lake comparator --paranoid
```

The cache command is optional with precompiled Mathlib files. The
sandboxed comparator uses Bubblewrap on Linux. The last command adds
the checkers bundled with Lean. [comparator.json](comparator.json)
lists all eight theorems, no definition holes and only `propext`,
`Classical.choice` and `Quot.sound`. The default build imports the
solution. The separate challenge contains the eight statement
placeholders. See [formalization.yaml](formalization.yaml) for the
alignment with the sources.

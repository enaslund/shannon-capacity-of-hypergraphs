# Proof and certificate guide

[The theorem index](README.md) lists the end results. All files below
are part of the Lean project. Search programs helped choose the data.
The proofs only use the inequalities that Lean checks on those data.

## From families to capacities and back

A code of length $d$ consists of indexed words $w_i$. A triple that
reads a weak letter triple in every coordinate must have all three
indices equal. For $K_n^{(3)}$ the weak triples are the constant and the
pairwise distinct triples. Repeated indices force injectivity and impose
no further restriction on sets of distinct words. See
[FiniteWords](CompleteGraph/FiniteWords.lean).

For the binary relation $S_2$, two ones and a zero are forbidden in a
weak triple. Reading characteristic vectors therefore tests equality of
the three pairwise intersections. Repeated indices also prohibit strict
containment. Distinct sets of equal size automatically meet this last
condition. The code of a uniform family can consequently be used as a
binary code with no loss in size.

* A word $w$ corresponds to the $d$-set $\{(i,w_i):i<d\}$. Its
  intersection with a second such set records exactly the coordinates
  of agreement. This proves $\alpha_d(n)\le M_3(d)$.
* Conversely take a sunflower-free family of $M$ distinct $r$-sets on
  $D$ points, $1\le r\le D$. To add a new greatest letter to an ordered
  code of length $m$ and size $N$, make $m$ blocks of length $D$. In
  each block use one member of the family as the support of the new
  greatest letter. Fill the $D-r$ remaining places from $D-r$ independent
  copies of the old code. In any weak ordered triple the three supports
  must agree, after which the old words are recovered.
* The new size is $M^mN^{D-r}$. Starting with one letter and taking $j$
  steps gives length $D^j$, alphabet size $j+1$ and size
  $M^{(D^j-(D-r)^j)/r}$. [Blocks](CompleteGraph/Blocks.lean) constructs
  the code and proves the integer exponent identity.

[Uniform](CompleteGraph/Uniform.lean), [Constant](CompleteGraph/Constant.lean)
and [Ordered](CompleteGraph/Ordered.lean) also prove the equality of
suprema through the binary recurrence. The weight of a word is the
product of its letter weights. The mass of a code is the sum of these
weights. Put $F(t)=\Theta(S_2;t,1)$. The function $F(t)-t$ is
nonnegative and nonincreasing for $t\ge0$. Grouping the old letters
against a singleton gives $k_{n+1}\ge F(k_n)$ and $o_{n+1}\ge F(o_n)$.
If either sequence is bounded above by $b$, any excess $F(b)-b>0$
would give a positive increment at every step. Conversely a uniform
family used with binary weight $b$ has mass $M b^{D-r}\le F(b)^D$.
This gives the fixed point description in [Threshold](CompleteGraph/Threshold.lean).

The secant inequality gives $F(x)\ge1+qx$ for $x\ge1$ with
$q=F(1)-1\ge0$. Iteration from $k_2=2$ proves

$$
 k_n \ge \sum_{i=0}^{n-3}q^i+2q^{n-2}\quad(n\ge2).
$$

At four letters the right hand side is increasing in $q$. Thus a strict
ceiling $k_4<1+Q+2Q^2$ with $Q\ge0$ implies $F(1)<1+Q$. See
[`geometric` and `sunflower_of_four`](CompleteGraph/Solution.lean).

[FiniteBase](CompleteGraph/FiniteBase.lean) relates the indexed families
to finite collections of finite sets. In one direction take the image
of the indexing type, using injectivity to preserve cardinality. In the
other direction enumerate the finite union of the family. Pulling each
member back along this enumeration preserves sizes, equality and
intersections. If $r=0$ there is at most one distinct member. Thus the
threshold for forcing an ordinary three-petal sunflower agrees exactly
with the common upper bound for all the capacities, with no restriction
on the ambient type. When such a finite bound is given, monotonicity
identifies the real supremum with the limit.

### The finite gap

[Gap](CompleteGraph/Gap.lean) uses a single block of length $n+1$.
For the first class use the empty support. For the second use the
full initial $n$-set and the $n$ pairs consisting of an initial
position and the last position. The pairs read as $K_n^{(3)}$.
The two parts of the second class contribute additively. Writing
$A=b^{n-1}k_n+b$, the resulting inequality is

$$
 A\, F\!\left(\frac{b^{n+1}}{A}\right)\le F(b)^{n+1}.
$$

At a finite least fixed point $b=c_3$, the argument of $F$ on the left
must also be a fixed point. It is at least $b$, giving
$k_n+b^{2-n}\le b$. The extended-real version includes $c_3=+\infty$.
Strict growth follows from $k_n<c_3$ and $F(k_n)>k_n$.

### Finite maxima and joint limits

[UniformMaximum](CompleteGraph/UniformMaximum.lean) bounds the size of
every $r$-uniform sunflower-free family by $2^r r!$. At most two
pairwise disjoint members form a maximal disjoint subfamily. Their
union meets every member. Delete a point from the members containing
it and induct on uniformity.

[UniformLimit](CompleteGraph/UniformLimit.lean) and
[JointLimit](CompleteGraph/JointLimit.lean) use the same lower
approximation. For any level strictly below $c_3$ choose one alphabet
whose capacity exceeds the level. At every sufficiently large length
$d$ this alphabet already suffices. The maximum only increases when
more letters are allowed. This proves the joint limit and hence the
diagonal case. At fixed length $d$ one may relabel the letters of each
coordinate using at most $M_3(d)$ symbols.

[Extremal](CompleteGraph/Extremal.lean) proves
$k_n=\sup_{d\ge1}\alpha_d(n)^{1/d}$ for $n\ge1$. All binary words form
a code. For $n\ge2$ the binary lower bounds are sharp at lengths one
and two. At length one $\alpha_1(n)\le M_3(1)\le 2$.
At length two [LengthTwo](CompleteGraph/LengthTwo.lean) regards each
word as a marked cell of a grid. A row or column with three marks
would give a weak triple. If there were five marks, some row would have
exactly one mark $p$ by parity. Outside the column of $p$ there are at
least three marks. Each pair of them must agree in a coordinate to
separate the pair from $p$. Three pairwise aligned cells lie in a
single row or column, a contradiction.

## Three letters

Over the field of three elements, $x+y+z=0$ means that the letters are
constant or pairwise distinct. [Ternary](CompleteGraph/Ternary.lean)
uses the [Ellenberg–Gijswijt bound](https://arxiv.org/abs/1605.09223)
in [Tao's symmetric formulation](https://terrytao.wordpress.com/2016/05/18/a-symmetric-formulation-of-the-croot-lev-pach-ellenberg-gijswijt-capset-bound/).
The polynomial $1-(x+y+z)^2$ is the indicator of this relation. For
$0<t\le1$ assign each of the three slots share $1/3$ and give the
monomial of degree $i$ price $(i-2/3)\log t$. Each supported triple
of monomials has total degree at most two, so its total price is
nonnegative. The [price estimate](CompleteGraph/Arms/Prices.lean)
gives $k_3\le (1+t+t^2)t^{-2/3}$. For $t\ge1$ the same inequality
follows from $k_3\le3$ and $3t\le1+t+t^2$. At $t=(\sqrt{33}-1)/8$,

$$
 k_3^3\le(5589+891\sqrt{33})/512,\qquad k_3<2.755104613023633001.
$$

## Four and five letters

The pinned Shannon library supplies a multiplicative valuation $V$
which is exact at a chosen target. It dominates the capacity on other
inputs. With the four-letter target let $S(x,y)=V(S_2;x,y)$.
[Return](CompleteGraph/Return.lean) checks the following words on
$K_4^{(3)}\times K_4^{(3)}\times S_2$.

| Group | Words | Total weight |
|---|---|---|
| First | `010 100 120 310` | $4x$ |
| Second | `031 110 201 221 230 331` | $2x+4y$ |
| Third | `130 210 231` | $2x+y$ |

They give the following comparison in the **same** valuation throughout.

$$
 S\bigl(S(4x,2x+4y),\,2x+y\bigr)\le k_4^2 S(x,y).
$$

[Four](CompleteGraph/Four.lean) uses a secant inequality. For $0<u\le
4t/(2t+4)$ and $f\le F(u)$,

$$
 S(4t,2t+4)\ge 2t+4+\frac{4t(f-1)}{u}.
$$

If the right side is at least $t(2t+1)$, monotonicity and homogeneity
let us cancel the positive $S(t,1)$ to obtain $k_4^2\ge2t+1$.

The unit-weight corollary takes $q=4F(1)-3$ and proves
$k_4^2\ge1+(q+\sqrt{q^2+32})/2$. The stronger
[SmallBounds](CompleteGraph/SmallBounds.lean) uses
$u=1.04745$, $f=1.614515114$ and $t=2.4798537333$. The input comes from
the following estimate for every $1\le x\le2$.

$$
 \log F(x)\ge 0.4613896909929+0.380619064851924807\log x.
$$

[Tilt](CompleteGraph/Tilt/Certificate.lean) reuses the Solstice
constructions from the pinned dependency. [Frame](CompleteGraph/Tilt/Frame.lean)
introduces the variable weight.
[Run](CompleteGraph/Tilt/Run.lean) computes each contribution to the
logarithmic inequality with that weight. [Bound](CompleteGraph/Tilt/Bound.lean)
cancels the auxiliary columns, retains the coefficients of $\log F(x)$
and $\log x$, and pays for any remaining discrepancy using a uniform
bound on the absolute logarithms.

### A second binary weight

Evaluate the tilted estimate at $u=1.04576076$ to obtain
$f=1.613523580047137<F(u)$. Put $w=1.1071233555974$ and
$g=1.649559634484861$. To prove $F(w)>g$, suppose $F(w)\le g$ and fix
a valuation exact at this new binary target.

At a normalized contact $(x,y)$ of this valuation we have $S(x,y)=1$.
If $yf>1$, then $x<uy$ by monotonicity. Now

$$
 (wy-x)(u,1)=(w-u)(x,y)+(uy-x)(w,1).
$$

Convexity and homogeneity, with $f\le S(u,1)$ and $S(w,1)\le g$, give

$$
 (g-f)x+(fw-ug)y\le w-u.
$$

[Section](CompleteGraph/Feedback/Section.lean) proves this inequality.
After dividing by $w-u$ and rounding both coefficients down,
[Checker](CompleteGraph/Feedback/Checker.lean) uses
$0.587264180840x+0.999385743971y\le1$ at contacts with $y\ge0.628$.
The frequency of the second letter is a certified lower bound on $y$.

There is also an unconditional signed comparison. With zero weight on
the central letter, every triple of the two remaining signs is weak.
[Opposite](CompleteGraph/Feedback/Opposite.lean) proves $V(A;0,1,1)\le1$.
[Data](CompleteGraph/Feedback/Data.lean) combines these inequalities
with comparison trees to contradict $F(w)\le g$. For the largest
tree, [Split](CompleteGraph/Feedback/Split.lean) groups 228 masks by
their last three bits. Any weak triple of masks still reads weakly on
these bits, so the full test need only inspect surviving groups.

With the cut above, the same list of multipliers works whenever

$$
 \log g<0.458929387579599+0.4085780365967258\log w.
$$

[PreciseLog](CompleteGraph/PreciseLog.lean) checks the logarithms by
inverting rational bounds on the exponential.
[Feedback](CompleteGraph/Feedback.lean) uses $t=2.4799021511828$ in
the thirteen-word comparison with $(w,g)$ as the binary input.
This gives $k_4>2.441271042380505$. The choice of $w$ is close to
$4t/(2t+4)$, the largest weight permitted by that comparison. The
proof checks both required inequalities directly.

At five letters, [P2441](CompleteGraph/Lines/P2441.lean) proves

$$
 \log F(x)\ge0.2866622895899285+0.7266827206288393\log x\qquad(x>0).
$$

Hence $F(2.441271042380505)>2.547825616157385$. Monotonicity and the
alphabet recurrence finish the proof. The valuation used to prove the
binary lower bound can differ from the one at four letters.
The earlier estimates `four` and `five` use $w=1.1071233554122$,
$g=1.6495596336947$ and $t=2.4799021502539$.

## Lower bounds over many alphabet sizes

The ten triples in [Design](CompleteGraph/Design.lean) are

```text
124 126 134 135 156 235 236 245 346 456
```

Use them as binary supports together with the empty set. The two classes
have total weights $10t^3$ and $t^6$. Their quotient gives
$10t^3F(t^3/10)\le F(t)^6$. Define

$$
 c=\tfrac12\log 10,\qquad
 G(x)=\log F(e^{c-x})-(c-x),\qquad
 D_n=c-\log k_n.
$$

[Growth](CompleteGraph/Growth.lean) and [Advance](CompleteGraph/Advance.lean)
prove $G(3x)\le6G(x)$ and $G(D_n)\le D_n-D_{n+1}$. The proof of
[Phase](CompleteGraph/Phase.lean) also shows that $G$ is nondecreasing.
The same deficit inequality holds for $c-\log o_n$.

### Supporting lines and the finite table

A [profile](CompleteGraph/Profiles.lean) is the assertion
$h+q\log t\le\log F(t)$ for **every** $t>0$. The [25 certificates](CompleteGraph/Lines)
use binary and signed comparisons. They are sparse lists of nonnegative
integer multipliers, with laws for the argument at which a valuation
has a prescribed supporting functional. The comparison trees are in
[Plans](CompleteGraph/Lines/Plans.lean).
[ProfileBound](CompleteGraph/ProfileBound.lean) checks the final combination,
including a bound on the uncancelled coefficients. The weight of a
single test point would be insufficient for this step.

At depth $j$ a profile gives

$$
 G(x)\ge\frac{h+(1-q)(3^j x-c)}{6^j}.
$$

Equivalently, from $\ell\le\log k_n$ one obtains

$$
 \log k_{n+1}\ge
 \left(1-\frac{1-q}{2^j}\right)\ell
 +\frac{h+(1-q)(3^j-1)c}{6^j}.
$$

[Ladder](CompleteGraph/Ladder.lean) proves this step with directed rounding.
[CheckedTable](CompleteGraph/CheckedTable.lean) supplies 508 choices of
profile and depth. [Range](CompleteGraph/Range.lean) verifies the
original logarithms in units of $10^{-15}$ and strict lower endpoints
in units of $10^{-9}$. The profile label in [bounds.csv](bounds.csv)
names the corresponding file in `CompleteGraph/Lines`.

[PreciseTable](CompleteGraph/PreciseTable.lean) uses those same choices
with the refined four-letter input. Set $S=10^{17}$, $A=230258509299404565$
and $x_4=89251882268230739$. The logarithm bounds are $A/S\le\log 10$
and $x_4/S\le\log k_4$. For a profile with $q=P/(P+Q)$ and
$h=H/(P+Q)$ put $C=6^j(P+Q)$ and $D=3^jQ$. The integer recurrence

$$
 x_{n+1}=\left\lfloor
 \frac{2(C-D)x_n+2HS+(D-Q)A}{2C}\right\rfloor
$$

preserves $x_n/S\le\log k_n$. To print the result, take
$y=\min(x_n,4S)$ and use the [Taylor estimate](CompleteGraph/Arms/Exponential.lean)
$L(y)/10^{80}\le\exp(y/S)$. For $n>4$ the strict lower numerator
at scale $10^{15}$ is $\lfloor(10^{15}L(y)-1)/10^{80}\rfloor$.
Subtracting one preserves strictness even at an exact division.
The first row uses the four-letter bound directly. The proof applies
also for $n>512$, since one may stop after the last available move
and use monotonicity. `precise_improves` checks all 509 strict improvements
in one pass through the moves. [Selected](CompleteGraph/Selected.lean) proves
explicit examples and a common threshold in $d$ for the corresponding
bounds on $\alpha_d(n)$.

### Two proofs of the power law

Put $p=\log 3/\log 2$, $\delta=1/p$ and $\beta=1+\delta=\log_3 6$.
One proof uses six lines. [Envelope](CompleteGraph/Envelope.lean) proves
$G(x)\ge0.38027x^\beta$ on $[0.105,0.315]$ by convexity of the power
and endpoint checks. Scaling extends this to $0<x\le0.315$.
When the next deficit stays positive, $D_n^{-\delta}$ then increases
by at least $0.38027\delta$. This yields the coefficient $9.6065$ and
the continuation theorem in [Restart](CompleteGraph/Restart.lean).
If the deficit becomes nonpositive, the desired lower bound holds
immediately.

The sharper proof preserves variation in the gain. It constructs a
decreasing function $f$ so that for $0<y\le x$ in its domain

$$
 x-y\le G(x)\bigl(f(y)-f(x)\bigr),\qquad x f(x)^p<9.36.
$$

Thus $f(D_n)$ increases by at least one at each step while $D_n>0$.
The proof uses the following four facts.

1. On $[a,b]$ take an affine lower bound $L$ for $G$ from one profile
   at one depth. Choose $r\ge s>0$ with $rL(a)\ge1$ and $sL(b)\ge1$.
   With $z=(x-a)/(b-a)$, the product
   $L(x)((1-z)r+zs)$ is at least one. Integration of this linear
   interpolation suggests the quadratic

   $$
   f(x)=v+(b-a)\left((1-z)s+(1-z)^2(r-s)/2\right).
   $$

   [Segment](CompleteGraph/Progress/Segment.lean) checks the formula
   for differences of this quadratic by expanding the square.
2. The quadratic lies below its endpoint chord. To bound
   $\log x+p\log f(x)$ use the tangent of each logarithm at the
   corresponding midpoint. Two rational comparisons then suffice.
   [Price](CompleteGraph/Progress/Price.lean) proves the argument,
   [Numbers](CompleteGraph/Progress/Numbers.lean) clears denominators,
   and [Check](CompleteGraph/Progress/Check.lean) proves the checker sound.
3. [Data](CompleteGraph/Progress/Data.lean) joins 72 pieces on
   $[0.047,0.141]$ with $f(0.141)\ge14.1$ and
   $f(0.047)=2f(0.141)$. Because $G(3x)\le6G(x)$ and $2^p=3$,
   replacing $f(x)$ by $2f(3x)$ on the next smaller interval preserves
   both inequalities. [Scale](CompleteGraph/Progress/Scale.lean) proves
   that adjoining any finite number of these copies works. For a
   particular positive final deficit only finitely many copies are needed.
4. [Seeds](CompleteGraph/Progress/Seeds.lean) proves $D_8\le0.141$.
   Hence $f(D_n)\ge14.1+n-8=n+6.1$ whenever $n\ge8$ and $D_n>0$.
   [Curve](CompleteGraph/Curve.lean) handles the earlier indices separately
   and also gives the ordered result using a ten-letter seed.

### The extra gain at integer steps

Let $q(z)$ denote the linear interpolation of $r$ and $s$ on one
segment $[a,b]$. The numerical tests also verify $3br\le2v$ and
$3\le2zq(z)L'$ at both endpoints. Concavity of $zq(z)$ gives the
second inequality throughout the segment. Since $G(z)q(z)\ge1$ and
$f(z)\ge v$, these tests imply

$$
 3z\le2f(z)G(z),\qquad
 2x+3(x-z)\le 2xG(x)q(z)\quad (x\ge z).
$$

The second estimate uses $G(x)\ge L(z)+(x-z)L'$, valid even if
$x$ is outside this segment. For $y\le z\le x$, evaluating at the
midpoint of $[y,z]$ gives

$$
 (z-y)\bigl(4x+3(2x-y-z)\bigr)\le4xG(x)\bigl(f(y)-f(z)\bigr).
$$

Both sides add over adjacent intervals with the same outer $x$.
The estimate therefore applies across segment boundaries. It also
survives scaling. Setting $z=x$ and $y\le x-G(x)$ gives

$$
 f(y)-f(x)\ge1+\frac{3G(x)}{4x}\ge 1+\frac{9}{8f(x)}.
$$

[Rate](CompleteGraph/Progress/Rate.lean) shows that
$t-\frac98\log(t+\frac98)$ increases by at least one when $t=f(D_n)$
advances by this amount. If $f(D_m)\ge m+s$, the resulting estimate is

$$
 f(D_n)\ge n+s+\frac98\log\!\left(\frac{n+s+9/8}{m+s+9/8}\right).
$$

Taking $(m,s)=(8,6.1)$ gives `lower_log`. A direct verification for
four through seven letters and a weaker logarithm thereafter give
`lower_all_log`. For [Tail](CompleteGraph/Progress/Tail.lean), the
57th segment ends at $0.111535$. Scale the remaining 15 segments
once and put them before the first 57. Five further scalings give a
period ending at $0.111535/243$ with terminal time exceeding $522.9$.
The last table entry certifies $D_{512}\le0.111535/243$. This proves
the continuation with $(m,s)=(512,10.9)$.

## Upper bounds by tests on finite codes

### Charging a list of functions

[Pivots](CompleteGraph/Pivots.lean) starts with functions on a finite
code, with a nonnegative price for each function. At $x$ take the
highest price at which the functions of at least that price still span
the point mass at $x$. Pay zero if no such price exists. Hall's theorem
assigns distinct generators to the points with positive payments.
Consequently the total paid is bounded by the sum of the list prices.

There is a functional taking value one on the point mass and killing
the span of functions priced strictly above the payment. Products of
local tests restrict to a point mass on the code. Applying the
functionals to their expansion detects a term all of whose prices fit
under the corresponding payments. [WordLists](CompleteGraph/WordLists.lean)
and [Tests](CompleteGraph/Tests.lean) give the two- and three-variable
forms used below.

### Inversion and the square root

Fix an anchor $z$ and an injection $f$ of the alphabet into a finite
field. Pair $f$ with $g(i)=f(z)+(f(i)-f(z))^{-1}$, using $0^{-1}=0$.
This pairing is an involution. The local test is

$$
 [x=z]+[y=z]-1+(f(x)-f(z))(g(y)-g(z)).
$$

It equals one at $x=y=z$ and vanishes when exactly two of $x,y,z$
agree. Use a constant function, the injection, and the point indicators
of all letters except the two lightest. Interpolation recovers the two
omitted point masses. With $R^2=\sum_{i=3}^n w_i^2>0$ and the weights
sorted increasingly, charge $R,w_n,w_i^2/R$ respectively.
[Inversion](CompleteGraph/Inversion.lean) bounds the code mass in length
$d$ by $(R+w_n+R^2/R)^d$ and treats zero weights as well. At unit weights
the sum of the prices is $1+2\sqrt{n-2}$.

### The cube root

[FourField](CompleteGraph/FourField.lean) defines a field of four elements
and the three bilinear pairings. A trial gives two lists of short
vectors and one of long vectors. With the trial's anchor $z$, the test
in [ColorTest](CompleteGraph/ColorTest.lean) is

$$
 [i=z]B_{23}(q_j,r_k)+[j=z]B_{13}(p_i,r_k)+[k=z]B_{12}(p_i,q_j).
$$

All three pairings at the anchor are one. Six identities on each
ordinary row ensure vanishing when exactly two letters agree. For a
diagonal input the only nonzero value is at the anchor. The field has
characteristic two.

[Compression](CompleteGraph/Compression.lean) keeps a basis of the
coordinate functions at price one, then extends the basis with point
indicators at price $t$. Its cost is bounded using the rank and the
number of active letters. Each slot has a reference distribution of
lists and a trial factor $D_i$. The marginal law of the list, divided
by its factor, is dominated by that reference distribution. This holds
for independent products by [Marginal](CompleteGraph/Marginal.lean).
The three slots in a single trial can be correlated.

If the reference costs sum to at most three and
$\mathbb E[D_1D_2D_3]\le m$, the weighted arithmetic-geometric mean
inequality in [Mean](CompleteGraph/Mean.lean) and
[Transfer](CompleteGraph/Transfer.lean) implies $k_n^3\le m/t$.
The finite calculation uses

$$
 z_0=1.23458313,\qquad t=\frac{z_0}{n-2.4691662611},\qquad
 m=42.106768139\,z_0.
$$

[CubeData](CompleteGraph/CubeData.lean) contains 374 trials on 22
shapes. They arise by splitting 51 patterns and interchanging the two
short roles. The ordinary draw has 30 equally weighted outcomes.
[CubeTable](CompleteGraph/CubeTable.lean), [CubeLaw](CompleteGraph/CubeLaw.lean)
and [CubeCost](CompleteGraph/CubeCost.lean) prove the row, marginal,
cost and moment checks. Substituting in [Cube](CompleteGraph/Cube.lean)
and [Precision](CompleteGraph/Precision.lean) gives the two forms of
the affine bound.

[Discounts](CompleteGraph/Discounts.lean) keeps the change in rank
when each letter is added. For nondecreasing weights the unsaturated
indicator prices form an initial segment. [Cuts](CompleteGraph/Cuts.lean)
takes the maximum over the $n+1$ candidate segments.
[WeightedCube](CompleteGraph/WeightedCube.lean) retains the first three
corrections for the simpler weighted statement.

For the limiting coefficient, [SkewPrices](CompleteGraph/SkewPrices.lean)
and [Skew](CompleteGraph/Skew.lean) use different short and long prices,
with exponents $a,a,b$ satisfying $2a+b=3$. All three exponents tend
to one. [Limit](CompleteGraph/Limit.lean) proves convergence of the
explicit coefficient and bounds its limit by a strict rational
comparison. It makes no claim about a positive limiting value for
$k_n^3/n$.

### Finite bounds from unequal prices

The same column patterns also give bounds for every $n\ge4$ of the form

$$
 k_n^3 < m\left(A+\frac{B}{\log m-c}\right),\qquad m=n-r.
$$

The seven choices of constants are listed below. Each file verifies its
trial distribution and all estimates used to round the constants.

| Trial | $r$ | $A$ | $B$ | $c$ |
|---|---:|---:|---:|---:|
| [At26](CompleteGraph/Explicit/At26.lean) | 2.4722 | 42.074323237 | 0.105507476 | 0.219904 |
| [At60](CompleteGraph/Explicit/At60.lean) | 2.4772 | 41.996005559 | 0.384393605 | 0.240988 |
| [At150](CompleteGraph/Explicit/At150.lean) | 2.481 | 41.950011975 | 0.585021567 | 0.256392 |
| [At450](CompleteGraph/Explicit/At450.lean) | 2.4842 | 41.918518741 | 0.751280304 | 0.269218 |
| [At2400](CompleteGraph/Explicit/At2400.lean) | 2.4876 | 41.892994343 | 0.918365576 | 0.282102 |
| [Mixed](CompleteGraph/Explicit/Mixed.lean) | 2.489 | 41.883706775 | 0.992067381 | 0.287771 |
| [Tail](CompleteGraph/Explicit/Tail.lean) | 2.4999 | 41.852738837631 | 1.518773872 | 0.327708 |

Use prices $u/m,u/m,v/m$, with $u\le v$. The reference costs are at
most $1+s/m,1+s/m,1-2s/m$ for some $s\ge0$. Multiplying each reference
distribution by $e^{-t}$ for the corresponding excess $t$ restores the
unit budget because $1+t\le e^t$. This adds $t$ to the mean log cost.
With shares $a,a,b$ and $a\le b$ the total change is nonpositive.
[Rescale](CompleteGraph/Explicit/Rescale.lean) justifies this adjustment.

Let $X\le\log u$, $Y\le\log v$, $X\le Y$. Here $p$ bounds the sum of
the two mean short log costs and $q$ bounds the long one. Choose

$$
 \beta=(X+2Y)/3,\quad
 \delta=\frac{Y-X}{3(\log m-\beta)},\quad
 a=\frac{1-\delta}{3},\quad b=\frac{1+2\delta}{3}.
$$

Then $a(\log m-X)=b(\log m-Y)$, so one common bound works for all
indicator costs. The estimate in [Formula](CompleteGraph/Explicit/Formula.lean)
becomes

$$
 k_n^3\le m\exp\!\left(A_0+\frac{B_0}{\log m-\beta}\right),
 \quad A_0=p+q-\frac{2X+Y}{3},\quad
 B_0=\left(2q-p-\frac{2(Y-X)}{3}\right)\frac{Y-X}{3}.
$$

[Rate](CompleteGraph/Explicit/Rate.lean) uses
$e^x\le1+x/(1-x/2)$ for $0\le x\le1$. It checks the range and uses
$A>e^{A_0}$, $B\ge AB_0$ and $c\ge\beta+B_0/2$.

To derive $k_n^3<Ln-I$, put $D=L-A>0$ and $z=\log m-c$. When
$z\ge2$, [Tangent](CompleteGraph/Explicit/Tangent.lean) gives

$$
 q^2-(q-1)z\le z e^{q-z}\qquad(q\ge4).
$$

Here $q$ is a tangent point. It suffices to check
$B(q-1)\le Dq^2$ and $De^{q+c}\le(Lr-I)(q-1)$.
[Affine](CompleteGraph/Explicit/Affine.lean) uses the earlier affine
estimate for $n\le20$ and verifies $z\ge2$ thereafter.
[Explicit](CompleteGraph/Explicit.lean) proves six choices of $(L,I)$.

For the table, [Digits](CompleteGraph/Explicit/Digits.lean) bounds the
denominator below by a rational number and takes the integer cube root
after scaling by $10^{45}$. Adding one gives a strict upper endpoint
in units of $10^{-15}$. [Candidates](CompleteGraph/Explicit/Candidates.lean)
takes the minimum with the earlier affine estimate. Between 26 and 512
the selected rows are At26 for 26–37, At60 for 38–90, At150 for 91–247
and At450 for 248–512.

### Smaller alphabets

For $4\le n\le9$ the arithmetic in [Clifford](CompleteGraph/Clifford.lean)
specializes a matrix construction that works for all $n\ge4$.
[Generators](CompleteGraph/Arms/Generators.lean) constructs the matrices
by doubling, and [Frame](CompleteGraph/Arms/Frame.lean) names the letters.
In a power restricted to an independent code, the diagonal blocks are
identities. [Diagonal](CompleteGraph/Arms/Diagonal.lean) contracts the
first list and bounds the rank by the remaining expensive indices.
[Capacity](CompleteGraph/Arms/Capacity.lean) turns the count into the
two-parameter estimate. [Exponential](CompleteGraph/Arms/Exponential.lean)
bounds $\exp(x)$ with a Taylor estimate at $x/4$ followed by a fourth
power, including all division errors and the analytic tail.

For $10\le n\le25$ the [finite-column proof](CompleteGraph/Finite/Sound.lean)
uses a random permutation of the letters. It keeps the individual
slot shares and charges log prices. [Entropy](CompleteGraph/Finite/Entropy.lean)
uses $\log y\le y-1$ to compare payments with the factors. Each
[certificate](CompleteGraph/Finite) includes the palette, the three
lists of prices, the correlated choices, and the integer checks. The
checker permits all six assignments of the three roles to the slots.
Size 16 uses the separate entropy calculation with the long share
chosen to bring the three indicator costs together.

## Exact arithmetic and reproduction

For logarithms, [LogBounds](CompleteGraph/LogBounds.lean) uses the
directed integer estimates in the pinned `Shannon.FlowerLog`.
Reversing a ratio gives the upper direction. The exponential comparisons
and [higher-precision logarithms](CompleteGraph/PreciseLog.lean) use
[Exponential](CompleteGraph/Arms/Exponential.lean).
The generated files prove their tests with `decide +kernel`.
Some large sums use `eval%` to propose the encoded subtotal.
[`Proved.freeze`](CompleteGraph/Tilt/Run.lean) requires a separate proof
that the proposed subtotal agrees with the specified computation.

The generators can be run without touching the supplied files using
[`scripts/check_tables.sh`](scripts/check_tables.sh). For a direct
regeneration run these commands from the project directory after
installing the pinned dependencies.

```sh
export LEAN_NUM_THREADS=2
python3 -ISB scripts/make_cube.py
python3 -ISB scripts/make_skew.py
python3 -ISB scripts/make_explicit.py
python3 -ISB scripts/make_finite.py
python3 -ISB scripts/make_ladder.py
python3 -ISB scripts/make_curve.py
python3 -ISB scripts/tilt_payments.py
lake build
lake env lean --run scripts/export_table.lean > bounds.csv
```

| Generator | Derived files |
|---|---|
| [make_cube.py](scripts/make_cube.py) | [CubeData](CompleteGraph/CubeData.lean), the normalized colors, matrices and split trials |
| [make_skew.py](scripts/make_skew.py) | [SkewData](CompleteGraph/SkewData.lean), the prices for the limiting coefficient |
| [make_explicit.py](scripts/make_explicit.py) | [Explicit](CompleteGraph/Explicit), the seven choices of unequal prices |
| [make_finite.py](scripts/make_finite.py) | `Finite/K10.lean` through `Finite/K25.lean` and [FiniteColumns](CompleteGraph/FiniteColumns.lean) |
| [make_ladder.py](scripts/make_ladder.py) | [CheckedTable](CompleteGraph/CheckedTable.lean), the lower-bound steps |
| [make_curve.py](scripts/make_curve.py) | [Progress/Data](CompleteGraph/Progress/Data.lean), the endpoints and interpolation parameters |
| [tilt_payments.py](scripts/tilt_payments.py) | [Tilt](CompleteGraph/Tilt) modules referring to the original Solstice payments |
| [export_table.lean](scripts/export_table.lean) | [bounds.csv](bounds.csv) from `preciseDigits` and `upperDigits` |

The sparse multipliers in `Lines` and `Feedback`, the matrix parameters in
`Clifford.lean` and the rows in the column generators are supplied
witnesses. Reproduction starts with those witnesses. The generators
do not repeat the original optimization. Their output can be rejected
by Lean if a number, direction of rounding or combinatorial test is
wrong.

For Palomar, `lake comparator` checks 97 theorems against the
[Mathlib-only challenge](CompleteGraph/Challenge.lean), including the
definitions they use. The [solution](CompleteGraph/Solution.lean)
has no dependency on the challenge. The comparison includes the
explicit rows for 4 through 26, 30, 32, 40, 48, 50, 64, 100, 128, 256
and 512.

[`scripts/check_proofs.sh`](scripts/check_proofs.sh) first runs the build
and [Audit.lean](Audit.lean). The audit checks the axiom dependencies of
all declarations in the local solution modules. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The script then exports
the 253 named results and their dependencies for a separate replay by
the default Lean kernel. This temporary export includes the general
table theorem and the original results as well as the challenge list.

## Source map

The local research guide `findings/2026-12-30-complete-triples.md`
summarizes the snapshot at `f4d13055e7aa335bf7c831956a20be5887f45255`.
The following links point to the underlying inputs at that commit.
The Lean build is independent of the research repository.

| Input | Use here |
|---|---|
| [Ordered splitting](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/findings/2026-12-29-ordered-sunflower.md), [projective comparison](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/findings/2026-12-29-projective-bridges.md) | The geometric lower bound and the sign lift $2k_4\le k_3^2$ |
| [Thirteen-word cycle](https://github.com/enaslund/lower-bounds-shannon-capacity/tree/f4d13055e7aa335bf7c831956a20be5887f45255/data/constructions/2026-12-30-k4-thirteen-cycle) | The literal words, the original unit-weight return and the six-coordinate construction |
| [Binary profiles](https://github.com/enaslund/lower-bounds-shannon-capacity/tree/f4d13055e7aa335bf7c831956a20be5887f45255/data/constructions/2026-12-30-weighted-sunflower-and-shells/s3/verified), [research overview](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/findings/2026-12-30-sunflower-catalysts-and-k4-recursions.md) | Starting comparisons for the sparse lower bounds and the earlier $9.618$ rate |
| [Stopping construction](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/code/upper_bounds/k16_and_activation/stop.py) | Finite gap, proved here by one substitution |
| [Two-slot test](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/findings/2026-12-30-complete-activation.md) | The inversion argument for the square-root estimate |
| [Mixed columns](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/findings/2026-12-30-mixed-columns.md), [rank corrections](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/findings/2026-12-30-rank-discounts.md), [rational witness](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/code/upper_bounds/verify_rank_discounts.py) | The cube-root estimates and limiting construction |
| [Clifford matrices](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/findings/2026-12-30-clifford-arms.md), [small-alphabet parameters](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/code/upper_bounds/verify_clifford_arms.py) | The matrix estimate and numerical choices for 4–9 |
| [Oriented columns](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/code/upper_bounds/verify_oriented_columns.py), [size 16](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/code/upper_bounds/k16_and_activation/entropy_tags.py), [finite columns](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/f4d13055e7aa335bf7c831956a20be5887f45255/code/upper_bounds/verify_finite_columns.py) | Input rows for 10–25 |

The [pinned Shannon project](https://github.com/enaslund/shannon-capacity-of-hypergraphs/tree/1e7bc01807d43ca7062c0b134398aefc1b3e1aaf/formalizations/2026-12-30-capset-sunflower-bound)
supplies the capacity and valuation machinery, contact estimates,
Solstice tables and unit-weight theorem. The present project proves
the new weighted estimate and its consequences. The separate numerical
capset theorem is not an input.

### Later scalar bounds

Two December 31 reports in the companion repository concern unit
weights. Neither report is a premise of the Lean proofs.

* The [cap-union report](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/5fdc8194dfc481c3eda4ed72845b81ee372cce30/data/certificates/2026-12-31-cap-union-independent-audit/REPORT.md)
  gives a lower bound for $\Theta(C_3)$. Any such bound transfers
  unchanged to $k_3$ by [`k_three`](CompleteGraph/Basic.lean).
  The numerical cap-set certificate is a separate problem.
* The [Parhelion report](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/5fdc8194dfc481c3eda4ed72845b81ee372cce30/data/certificates/2026-12-31-parhelion-sunflower-independent-audit/REPORT.md)
  gives $F(1)>f$ for $f=1.58628737479710112877807538920784$.
  Substituting this floor in [`four_closed`](CompleteGraph/Four.lean)
  gives a lower endpoint between $2.441010$ and $2.441011$. To check
  the rounding, put $q=4f-3$ and square the bounds
  $6.5719118<\sqrt{q^2+32}<6.5719119$. The stronger
  [`four_refined`](CompleteGraph/Feedback.lean) uses the estimate at
  $w=1.1071233555974$ proved here.

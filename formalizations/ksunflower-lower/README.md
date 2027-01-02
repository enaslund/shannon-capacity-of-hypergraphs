# Lower bounds for binary sunflower capacities

For every positive integer $k$ the Lean proofs give

$$
2-\frac1k-\frac{1000}{k^{3/2}}
\ \le\ \Theta^{\rm frac}(SF_k)
\ \le\ \Theta(SF_k),
\qquad
S^{\rm frac}_k(u,v)\le \max\lbrace u,u+v-u/k\rbrace
\quad (u,v\ge0).
$$

In particular,

$$
\lim_{k\to\infty} k(2-\Theta^{\rm frac}(SF_k))=1,
\qquad
\limsup_{k\to\infty} k(2-\Theta(SF_k))\le1.
$$

The finite bounds use exact rational comparisons.

| Petals | Requested strict lower bound | Proved strict lower bound | Construction |
| --- | ---: | ---: | --- |
| 4 | 1.653683187194 | **1.65372** | Signed ten-site layers and 108 marks |
| 5 | 1.726421969008 | **1.72643** | A three-state walk with period 45 |

## Checking the project

Use Lean 4.35.0-rc3 from [lean-toolchain](lean-toolchain) in this directory.

~~~sh
export LEAN_NUM_THREADS=2
lake build
lake comparator
~~~

[Challenge.lean](Petals/Challenge.lean) states the problem using only Mathlib.
[Solution.lean](Petals/Solution.lean) imports the proofs. The solution uses the same
definitions as the challenge. They come from
[Defs.lean](Petals/Defs.lean), [Families.lean](Petals/Families.lean)
or the pinned ternary capacity library. [comparator.json](comparator.json) names
the fourteen theorems below, with no definition holes. Its permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. The only
placeholders are in the challenge.

All names in this table are in namespace `Shannon`.

| Theorem | Content |
| --- | --- |
| `sf_three` | $\Theta(SF_3)=\Theta(S_2)$ |
| `sf_growth` | The growth rate for the distinct-set problem |
| `sf_fractional_le` | The fractional bound transfers to ordinary codes |
| `sf_fractional_weight` | The weighted inequality in each finite length |
| `sf_fractional_upper` | The weighted capacity inequality |
| `sf_geometric` | The lower bound $2-2/k$ for fractional capacity |
| `sf_fractional_lower` | The explicit block estimate for fractional codes |
| `sf_lower` | The explicit block estimate for ordinary codes |
| `sf_fractional_limit` | The limit for fractional codes |
| `sf_limsup` | The limsup for ordinary codes |
| `sf4_marked`, `sf4_lower` | The stronger and requested four-petal bounds |
| `sf5_periodic`, `sf5_lower` | The stronger and requested five-petal bounds |

The [Lake manifest](lake-manifest.json) pins Mathlib and the
[earlier admissible-code proof](https://github.com/enaslund/shannon-capacity-of-hypergraphs/blob/1e7bc01807d43ca7062c0b134398aefc1b3e1aaf/formalizations/2026-12-28-capset-sunflower-bound/Shannon/AdmCertificate.lean).
This dependency provides the ternary definitions used in `sf_three`
and the admissible-code lower bound used for four petals. A first
build includes its arithmetic certificates and can take substantially
longer than subsequent builds. The binary masks and routes are Lean literals.
No program or data file from the research workspace is needed to run
the proofs. [formalization.yaml](formalization.yaml) identifies the
sources, their hashes and the correspondence with the theorems.

## Which families are counted?

A word is a function from $n$ sites to Booleans, with true meaning
membership. A weak column has zero, one or $k$ ones. The same $k$ rows
are read in every column. A code requires every weak reading to be
constant, including readings with repetitions. [Three.lean](Petals/Three.lean)
identifies $SF_3$ with the repository's $S_2$ and proves equality of
the capacities, including the change from Boolean words to indexed
words over `Fin 2`.

Capacity is the supremum of the $n$-th roots of code sizes for $n>0$.
Let $f_k(n)$ be the largest size of a family on $n$ sites with no $k$
distinct sets having a common pairwise intersection. For $k\ge2$,
[Families.lean](Petals/Families.lean) proves

$$
|A|^{\lfloor n/m\rfloor}\le f_k(n)\le(n+1)\Theta(SF_k)^n
\quad\text{and}\quad
\lim_{n\to\infty} f_k(n)^{1/n}=\Theta(SF_k)
$$

for every code $A$ of length $m>0$ and every $n>0$. The lower estimate
puts copies of $A$ on disjoint blocks. For the upper estimate, weak
readings are exactly tuples with a common pairwise intersection.
A repeated set in such a tuple equals the core, so equal sizes force
every row to be the core. Thus each size layer is a code. The $n+1$
layers have no effect on the root limit.

For example, the four-petal bound supplies families in every sufficiently
large dimension.

~~~lean
import Petals

open Shannon Filter

example : ∀ᶠ n : ℕ in atTop, (1.65372 : ℝ)^n < sfNumber 4 n := by
  have h := sf_growth (by decide : 2 ≤ 4)
  filter_upwards [eventually_gt_atTop 0, h.eventually (lt_mem_nhds sf4_marked)] with n hn hr
  have hp := pow_lt_pow_left₀ hr (by norm_num) hn.ne'
  rwa [Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at hp
~~~

For a fractional reading, give the rows arbitrary positive real masses
$\mu_i$ of total $k$. Each column consists entirely of ones or has mass
of ones at most one. The number of rows can be any finite number.
Taking $k$ unit masses recovers ordinary weak readings.
At prices $(u,v)$ a word has weight $u$ per zero and $v$ per one,
multiplied over its sites. The fractional capacity takes the same
supremum using sums of these weights over fractional codes. We write
$\Theta^{\rm frac}(SF_k)=S^{\rm frac}_k(1,1)$.

## Fractional upper bound

[Kraft.lean](Petals/Kraft.lean) proves
$\sum_{x\in A} k^{-|x|}\le 1$, where $|x|$ counts ones. The induction
allows any subfamily constant off a specified set of sites and counts
only ones on those sites. If the sum $M$ exceeded one, give each word
mass $k\thinspace k^{-|x|}/M$. Restricting to rows with a one at a chosen site
and deleting that site shows, by induction, that their total mass is
at most $1/M$. The reading is fractional, so the family has at most
one member, a contradiction.

At each one, expand its price using $v\le u/k+\max(0,v-u/k)$.
For each choice of sites contributing the second term, restrict to
words containing them. The Kraft inequality bounds the weight on the
other sites. Summing the expansion gives
$\max(u,u+v-u/k)^n$ even when either price vanishes.

## Rank construction

All lower bounds in this section hold for fractional codes.
[Capacity.lean](Petals/Capacity.lean) converts finite counts to capacity
estimates. [Intervals.lean](Petals/Intervals.lean) proves the counting
principle used twice below. If at most $C$ intervals cover any point
of $(L,U]$, and all intervals are contained in it, their total length is
at most $C(U-L)$. The proof splits at the largest left endpoint and
uses finite induction.

### Prefix weights

Read the sites in decreasing index order, ending at zero. Site $j$
has weight $b^j$. For a reference row $z$ and competitor $w$, let
$L(z,w)$ be the weight of sites where $z$ has a zero and $w$ has a one.
In a nonconstant fractional reading choose the last differing site $j$
and a reference row $z_a$ with a one there. Then

* the sum of $L(z_a,z_i)$ with masses $\mu_i$ is at most the weight of
  the zeros of $z_a$ strictly before $j$,
* the opposite losses $L(z_i,z_a)$ contain the gains $g_i$ of weight
  $b^j$ for rows with zero at $j$ and zero otherwise, so that
  $\sum_i\mu_i g_i\ge (k-1)b^j$.

These two observations are combined in `differing` in
[Separation.lean](Petals/Separation.lean).

For $b=1-1/k$, the total weight strictly before $j$ is at most
$(k-1)b^j-kb^n$. Use the sum of the zero weights as the rank.
If all ranks are in a common half-open interval of length $b^n$,
the two opposite losses for each pair differ by less than $b^n$.
The two estimates above contradict each other. Equivalently, the
words whose rank intervals $(R,R+b^n]$ cover a point form a code.
Summing lengths over all words gives $(2b)^n$ in a region of length
at most $k+1$. This proves the geometric bound in
[Linear.lean](Petals/Linear.lean).

### An update using the whole block

For $k\ge10^6$ put $h=\lfloor k/4\rfloor$, $m=2h$, $b=1-1/(2k)$
and $q=b^m$. Then $3/4\le q\le4/5$. Bernoulli's inequality gives
the lower bound. For the upper bound use $h\ge6k/25$ to obtain
$b^h\le(1+h/(2k))^{-1}\le25/28$, and square. For an $m$-bit block $z$
let

$$
Y_i(z)=\sum_{j\ge i} b^j \left(\mathbf{1}_{z_j=0}-\tfrac12\right),
\quad D(z)=\max_i|Y_i(z)|,\quad M(z)=D(z)+3\sqrt{k}.
$$

[Prefix.lean](Petals/Prefix.lean) proves $\mathbb E D^2\le m$ for
uniform bits. The potential $4y^2+2d^2-4d|y|$ dominates $d^2$.
Replacing $d$ by $\max(d,|y|)$ decreases it weakly. Scaling the old
pair by $b$ and then adding a fair $\pm1/2$ to the first component
increases its expectation by at most one.

For each block [Rank.lean](Petals/Rank.lean) defines the factor

$$
f(z)=\max\left(0,q-\frac{144D(z)+6M(z)}{k}\right).
$$

Keep blocks with $f(z)>0$. Allow any initial rank in $[0,1/500]$ and
update it by

$$
F_z(r)=\left(q-\frac{M(z)+2|r|}{k}\right)r+Y_0(z).
$$

For $|r|\le a\le k/36$ we have
$|F_z(r)|\le qa+D(z)\le k/36$. For $t<r$ with $|t|,|r|\le a$, the
slope between $t$ and $r$ lies between $q-(M(z)+4a)/k$ and
$s=q-(M(z)+3|r|/2)/k$. The lower bound is at least $1/2$, so the map
is strictly increasing.

### Separation of ranks

[Capped.lean](Petals/Capped.lean) propagates an estimate at every
discount $0\le\ell\le1$. Write $c_\ell(x)=\min(1,\ell^2\max(x,0))$.
For each reference rank $r=r_a$ the invariant is

$$
\sum_i\mu_i c_\ell(r-r_i)\ \le\ \ell^2 k+2\ell\sqrt{k}.
$$

Write $z=z_a$, $w=z_i$, $L_i=L(z,w)$ and choose any gain
$0\le g_i\le L(w,z)$. Each prefix changes by at most $L_i+L(w,z)$
when the block changes from $z$ to $w$. Hence the same bound holds
for $|M(z)-M(w)|$. Using the upper slope $s$ at $r$ and putting
$`x=\max(r-r_i,0)`$, $`r'_i=F_{z_i}(r_i)`$, we get

$$
r'_a-r'_i+(1-|r|/k)g_i
\le sx+(1+|r|/k)L_i+\frac{x}{k}(L_i+g_i).
$$

Apply $c_\ell$ and use the old invariant at $\ell\sqrt{s}$. If the
first term already saturates the cap, the remaining terms can be
ignored. Otherwise $\ell^2sx\le1$ and $x\le k/18$, which give
$\ell^2x/k\le\ell/(3\sqrt{k})$. Write $L=\sum_i\mu_i L_i$ and
$G=\sum_i\mu_i g_i$. Using $L\le m\le k/2$ and $\sqrt{s}\le9/10$
to absorb the error terms, we obtain

$$
\sum_i\mu_i c_\ell\left(r'_a-r'_i+(1-|r|/k)g_i\right)
\le \ell^2(qk-M(z_a)-|r|+L)
     +2\ell\sqrt{k}+\frac{\ell G}{3\sqrt{k}}.
$$

With zero gains, $qk+L\le k+Y_0(z)$ gives the invariant for the
next block. Suppose the output ranks agree but the blocks differ.
Take $\ell=1$ and use
the gains at the last differing site. The left side is at least
$kb^j-1-|r|$. The prefix bound gives $qk+L\le kb^j+D(z_a)$, making
the right side strictly smaller since $G\le k$ and $M=D+3\sqrt{k}$.
Thus the blocks agree. Strict monotonicity now forces the preceding
ranks to agree too.
[Trace.lean](Petals/Trace.lean) iterates this argument to obtain a code
from every common final rank.

### Counting surviving intervals

[Width.lean](Petals/Width.lean) follows an interval of attainable
ranks in $[-a,a]$ and credits its length times $k-30a$. For a retained
block take $a'=qa+D(z)$. The lower slope bound shows that at least
the fraction $f(z)$ of the credit survives. The key inequality is

$$
f(z)(k-30a)\le
\left(q-\frac{M(z)+4a}{k}\right)(k-30a').
$$

A discarded block has $f(z)=0$ and can use an empty interval. The
intermediate value theorem puts every point of the new interval in
the image. The initial credit is at least $1/1000$, so the interval
for $N$ blocks has length at least $\prod_i f(z_i)/(1000k)$.
Summing over all block strings gives at least $(\sum_z f(z))^N/(1000k)$.
At any point, the covering strings form a fractional code of length
$mN$. All intervals lie in $[-k/36,k/36]$. The fixed multiplicative
loss disappears as $N$ grows, giving
$\sum_z f(z)\le \Theta^{\rm frac}(SF_k)^m$.

[Estimate.lean](Petals/Estimate.lean) uses
$2\sqrt{k}\thinspace D\le k+D^2$ to obtain
$\mathbb E D\le 3\sqrt{k}/4$ and hence
$\sum_z f(z)\ge 2^m(q-132/\sqrt{k})$.
Put $r=b-500/k^{3/2}$. Then $r\ge1-1/k$, so $r^h\ge3/4$ and
$r^m\ge9/16$. Since $m\ge12k/25$,

$$
b^m-r^m\ \ge\ m(b-r)r^m\ \ge\ 135/\sqrt{k}.
$$

This proves the lower bound $2r$. For $k\le10^6$ the geometric
bound suffices. [Limits.lean](Petals/Limits.lean) squeezes the
fractional deficit between $1/k$ and $1/k+1000/k^{3/2}$
and transfers the appropriate side to the ordinary limsup.

## Finite witnesses

The signed layers of sizes five and seven come from the supplied
mask lists. The four-petal proof uses the ten-site layers and a mark
on a group of four positions. The five-petal proof adds two size-eight layers
and changes both route tables. All checks use kernel reduction and
integer or rational arithmetic.

### Zero masks

A mask records the sites with bit zero. Write $U$ for the union of
the masks $Z_i$ in a weak tuple. Every two distinct slots cover $U$,
so a repeated mask equals $U$. Also, for any nonempty set of rows $I$,

$$
(|I|-1)|U|\le\sum_{i\in I}|Z_i|.
$$

Consequently a nonconstant tuple in a uniform layer of size
$r<2(k-1)$ uses $k$ distinct masks contained in an $(r+1)$-set.
[Mask.lean](Petals/Mask.lean) proves the reduction.
[Pack.lean](Petals/Pack.lean) checks such sets by adjoining one site
to each listed mask. [Layers.lean](Petals/Layers.lean) contains all
the integer masks and the kernel checks of size, disjointness and
independence. The least significant bit represents site zero.

### Four petals

A regular ten-site position uses one of three symbols. The center
allows all 45 masks of size two. Each arm allows 116 masks of size
five, with the two lists disjoint. If a weak quadruple mixes sizes,
there is only one size-two mask, since two would cover at most four
sites. The union has size at most $\lfloor(2+3\cdot5)/3\rfloor=5$,
so the three size-five masks agree. If no center occurs, any triple
of the two arms is admissible. Thus every triple of slots projects to
the admissible relation $A_2$.

[Price.lean](Petals/Price.lean) and [Regular.lean](Petals/Regular.lean)
give a rate of $R=152.8$ per regular position. Indeed,
$(R+71)/116<\Theta(A_2)$ by the pinned theorem
`Shannon.Adm.Partition.record`. If every admissible code had
weight at most $R^n$ at prices $(45,116,116)$, expand $116=45+71$
on its centers. Choosing a set of sites for the extra 71 restricts
to words with centers there and permits deleting those sites. Summing
gives $116^n|A|\le(R+71)^n$ for every code, a contradiction.
Replacing each symbol by any allowed mask gives the desired regular
code. Repetition and padding give at least $cR^l$ choices in every
length $l$, with a single $c>0$.

Group four positions together. Leave all four regular, or choose a
source $a$, a different target, and two omitted sites. Number the
three possible targets by $t=0,1,2$ for each source. At the target
put a singleton zero mask identifying $a$. At the source divide nine
of the ten sites into three triples. Omit one site in each triple
other than $t$ from the full zero mask. This gives $4\cdot3\cdot3^2=108$
marks, each leaving two regular positions.

[Corner.lean](Petals/Corner.lean) and [Mark.lean](Petals/Mark.lean)
recover the mark. If $h>0$ rows have a source at $a$ and all $h$ types
are different, at most $3-h$ sites can be absent from the union there.
This contradicts $3|U|\le 8h+5(4-h)$. Two rows therefore repeat the
same type, giving a repeated singleton at their target. Every row
must have that singleton and hence the same source and target.
In each of the two triples, four rows choose among just three
omissions. A repeated omission is common to all rows.

[Four.lean](Petals/Four.lean) fills all the remaining positions by
one regular code for the entire string of groups. Summing over the
mark choices gives
$\Theta(SF_4)^{40}\ge R^4+108R^2>1.65372^{40}$.

### Five petals

One period has three nine-site positions followed by two more.
[Tables.lean](Petals/Tables.lean) lists 30 routes for the first phase
and 16 for the second. Each route specifies its starting and ending
states and a letter per position. The available mask counts are

| Number of zeros | One list or positive list | Negative list |
| ---: | ---: | ---: |
| 1 | 9 | |
| 2 | 36 | |
| 3 | 84 | |
| 5 | 81 | 45 |
| 7 | 18 | 18 |
| 8 | 4 | 4 |

[Column.lean](Petals/Column.lean) bounds $|U|$ below by the largest
mask size in the selected rows, adding one if both signs occur at that
size. [Search.lean](Petals/Search.lean) uses the partial-row inequality
to discard impossible choices. [Sound.lean](Petals/Sound.lean) proves
coverage of all readings with repetitions. The state counts
$(n_0,n_1,n_2)$ are stored as $n_0+6n_1+36n_2$. There are ten allowed counts before the first phase
and thirteen before the second. Every surviving reading from an allowed input
leads to an allowed output. If the ending states agree, the five
routes must agree as well.

[Walk.lean](Petals/Walk.lean) appends one final block encoding the
terminal state with a singleton. Working backwards, the route check
forces the same route at every step, and the letter codes force the
same masks. Starting all paths at state zero therefore gives a code.

The transition matrices sum products of mask counts for each ordered
pair of states. The tables give

$$
A=\begin{pmatrix}
1796256&957906&592704\cr
957906&164025&952560\cr
592704&952560&0
\end{pmatrix},
\qquad
B=\begin{pmatrix}
13932&7056&3933\cr
7056&0&3942\cr
3645&3942&648
\end{pmatrix}.
$$

[Five.lean](Petals/Five.lean) checks $ABv\ge46960000000v$ for
$v=(5000,2757,2114)^{\mathsf T}$ directly from the routes.
The three margins in this comparison are $38235534616$,
$29398982784$ and $16748380096$. Starting at the largest component
gives at least $46960000000^N$ words of length $45N+9$. Thus
$\Theta(SF_5)^{45}\ge46960000000>1.72643^{45}$.

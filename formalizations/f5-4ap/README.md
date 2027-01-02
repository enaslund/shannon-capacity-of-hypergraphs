# Four-term progression-free sets over the five-element field

Let $r_4(n)$ be the largest size of a subset of $\mathbb F_5^n$ containing
no progression $x,x+d,x+2d,x+3d$ with $d\ne 0$. We prove

$$
\lim_{n\to\infty} r_4(n)^{1/n}
= \Theta(P_{5,4}) > 3.8487917777767849051269231725 > 5^{5/6}.
$$

The four roles are fixed across coordinates. All decimal bounds are
exact. [Challenge.lean](Challenge.lean) gives the definitions and
statements using only Mathlib. [Solution.lean](Solution.lean) proves
all seven theorems.

| Theorem in `Shannon` | Conclusion |
| --- | --- |
| `f5_4ap_record` | The strict lower bound on capacity |
| `f5_4ap_growth` | The limit equals the supremum over positive dimensions |
| `large_f5_4ap_free` | For every sufficiently large $n$ there is such a set of size greater than $3.8487917777767849051269231725^n$ |
| `f5_4ap_norm_graph` | The explicit graph in dimension six is progression-free and has exactly 3125 points |
| `f5_4ap_norm_powers` | $r_4(6m)\ge 3125^m$ for all $m$, including $m=1$ |
| `f5_4ap_norm_bound` | $3.82362245665865006928133242542674692994516935672594 < 5^{5/6}\le\Theta(P_{5,4})$ |
| `f5_4ap_improvement` | The new decimal exceeds the graph rate |

## The graph and its translates

[Basic](F5Four/Basic.lean) proves the product inequality for the maxima
and applies Fekete's lemma to $-\log r_4(n)$. Internally we write a
progression in the order $(a,b,c,d)$ where the consecutive terms are
$a,b,d,c$. The opposite pairs are $(a,c)$ and $(b,d)$.

[Norm](F5Four/Norm.lean) proves the
[Führer–Taranchuk bound](https://arxiv.org/abs/2403.18611) independently
of the later construction. A site has the form
$(x,y,C(x)+Q(y)+e)$, with three cubic coordinates, two plane coordinates
and a translating tag $e$. The graph uses $e=0$. Here $C$ is the cubic
norm for $T^3+T+1$ and $Q(u,v)=u^2-2v^2$. Lean checks that both forms
vanish only at zero.

For a quadruple of scalars put $T=c-a+3(b-d)$ and $H=a+c-b-d$.
Here $T$ is twice the form $O$ in the construction notes.
If the cubic and plane steps at a site are $h$ and $k$, taking the
third difference gives $C(h)+T(e)=0$ because $6=1$ in the field.
When $h=0$, the difference of opposite sums gives $4Q(k)+H(e)=0$.
Constant tags therefore force a constant site. Since the first five
coordinates can be chosen freely, `Shannon.Four.graph_six` gives
$3125\le r_4(6)$ directly.

## How to remove labels

Write $\theta=\Theta(P_{5,4})$. A labeled code with objects $I$, words of
length $n$ and labels in $K$ must recover four identical objects whenever
the words form a progression and the labels agree within each opposite
pair. The two pairs can have different labels.

[Labels](F5Four/Labels.lean) defines $p$ as the supremum of the nonnegative
$r$ for which some such code with $|K|>1$ satisfies
$\theta^n |K|^r\le |I|$. Each fixed label gives an ordinary code, hence
$p\le 1$. Labeling the five one-letter words by themselves shows that
$p>0$ if $\theta<5$. Every labeled code satisfies $|I|\le\theta^n |K|^p$.
This defines $p$ without using the numerical value of `p` in `rates.json`.

A block with objects $J$ in length $m$ has two inputs in $U$ and an
output label in $L$. Under the same progression and output conditions
it must recover paired first inputs. Once the first inputs are common,
it must recover paired second inputs. When both inputs are common,
it must recover identical objects.

Take two copies of a labeled code and suppose $|K|\le |U|$. Embed the
old labels in a cyclic group of size $|U|$ and identify the inputs with
that group. Partition $I^2\times J$ by the two differences between
old labels and inputs. Each part is a labeled code with output in $L$.
Indeed, opposite first inputs agree, so the first old code recovers its
object, making all first inputs equal. Repeat for the second code.
Summing over the parts gives

$$
|I|^2 |J|\le |U|^2\theta^{2n+m}|L|^p.
$$

For a gain $r$ as above, use $i$ copies of the old code and $j$ of the
block, with $i=\lfloor j\log|U|/\log|K|\rfloor$. Taking $j$-th roots
and passing first to the limit in $j$ and then to the supremum over
$r$ gives

$$
|J|\le \theta^m |L|^p (|U|^2)^{1-p}.
$$

Now let each object $j$ use any label from a set of probability
$\Delta_j$ under a common distribution. Recovery must work whenever
each opposite pair shares an available label. For $p>0$,
[Cover](F5Four/Cover.lean) proves

$$
\sum_{j\in J}\Delta_j^p \le \theta^m (|U|^2)^{1-p}.
$$

For objects with common positive probability $\delta$, averaging finds a
label covering at least a $\delta$ fraction of those still uncovered.
Thus $\lceil 1/\delta\rceil$ labels suffice to cover at least half.
Assign each covered object one such label and apply the bound for
blocks with a single output per object. In the $k$-th power of the block,
group sequences by the counts of the individual objects. Within each
group the probabilities are equal. The total loss is at most
$4(k+1)^{|J|}$ and disappears on taking roots.
This argument replaces the entropy optimization and the explicit
recursion in the construction notes.

## Recovering two bits in 37 coordinates

[Arc](F5Four/Arc.lean) and [Block](F5Four/Block.lean) combine eight sites.
Three linear checks over $\mathbb F_{125}$ determine three of the $x_i$.
We put the columns for $0,1,\infty$ first. In this basis the column
for $t$ is $(1-t,t,t^2-t)$. The equation $\sum y_i=0$ determines
one plane point. This leaves $15+14=29$ free field coordinates and
eight last coordinates.

An output label consists of a shift $P$ and a plane test row at each site.
At a marked site $i$, add a nonzero scalar $a$ to $P_i$ to obtain the
tags $e$. The mode at the mark specifies the test and a sign. The two input
bits encode a nonzero scalar $A$ by its square class and membership in
$\lbrace 1,2 \rbrace$. Put $\chi(t,a)=1$ if $t=0$ or $t^2=a^2$, and $-1$ otherwise.
[Marks](F5Four/Marks.lean) shows that the key for a witness is
$A=\pm a\prod_j \chi(P_j,a)$. In the count it is convenient to use
$b=A\prod_j\chi(e_j,A)$. Both changes of sign preserve the first bit.

* Paired shifts cancel in the third difference, so the cubic step is
  supported on the marks. The column checks imply that a nonzero step
  has exactly four sites and its norms have a common square class.
  To compare two sites, use a quadratic check vanishing at the other
  two. Its two surviving coefficients have square norms. The four
  marks are distinct, and the coefficients of $T$ on the two pairs
  are $\pm1$ and $\pm3$. Thus the first bit agrees within each
  opposite pair and differs between pairs.
* With zero cubic step, a mark cannot occur alone at a site. At most
  two sites remain marked. Choose two sites containing all the marks.
  At every other site [Plane](F5Four/Plane.lean) forces equal shifts
  by testing both opposite pairs with a common center. Those sites are
  constant, so the two remaining plane steps sum to zero. Their values
  of $H(e)$ agree.
* [Local](F5Four/Local.lean) groups the two-site choices by the
  two third differences and the difference of the two opposite sums.
  It checks the compatible pairs using 625-bit sets of plane progressions,
  indexed by initial point and step. For step $k$ the distance
  $2Q(y_a-y_c)$ in the notes is $3Q(k)$ in Lean.
  [Recover](F5Four/Recover.lean) transfers recovery to all eight sites.
  Multiple witnesses for the same tags and inputs are allowed.

## Counting and exact arithmetic

[Rows](F5Four/Rows.lean) encodes the 105 test rows from `rates.json`.
Bit $u+5v$ represents the point $(u,v)$. We renumber the original modes
$0,1,2,4,5,6$ as $0,1,2,3,4,5$ and omit blank blocks.
[Law](F5Four/Law.lean) restricts the 325,089 original shifts to the
4,065 of support at most three. For support two or three it redistributes
probability among rows with the same unmarked mask. Lean checks the
probability totals and the unchanged unmarked coverage.

At site $i$ a linear change of coordinates scales $Q$ by $s_i$, and
the row family is indexed by $s_i P_i$. The notes use the inverse
scaling convention. Each nonzero scale occurs twice, and the recovery
argument checks every scale. The shift weight is the product of the
site weights times a multiplier depending on the number and set of
nonzero entries. Given the shift, the row choices are independent.

Let $M_j$ be the total weight of the successful labels for object $j$
before normalization. The normalizing sum is at most $B=1.231001$.
Since the two inputs are bits, the covering inequality gives

$$
(4/B)^p \sum_j M_j^p \le 4\theta^{37}.
$$

[Average](F5Four/Average.lean) proves joint uniformity on any seven plane
sites. [Sites](F5Four/Sites.lean), [Ordinary](F5Four/Ordinary.lean) and
[Own](F5Four/Own.lean) count objects by their tags and normalized input.
Each occurrence of $b$ in $e$ gives a candidate shift by setting that
entry to zero. These shifts are distinct and have weight zero if their
support exceeds three. If $b$ is absent, we count a mark with tag
$3b$ when the other entries include at most two nonzeros, all in
$\lbrace -b,2b \rbrace$. For a mark with tag $2b$ or $-b$ we require all other
entries to vanish.

For $k\ge 2$ occurrences of $b$ with contributions $w_i$, concavity
gives

$$
\left(\sum_i w_i\right)^p \ge
\frac{1}{k(k-1)}\sum_{i\ne j}
\left(\frac{k}{2}(w_i+w_j)\right)^p.
$$

This leaves averages over at most two distinguished plane points and
products of one-site averages. [Score](F5Four/Score.lean) obtains
$5^{29} S(p)\le 4\theta^{37}$. The function $S$ is a positive combination
of exponentials on $p>0$. [Convex](F5Four/Convex.lean) extends the two
secants **outside** their respective intervals to get $S(p)>97.484$
from the following enclosures.

| $p$ | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| $43/56$ | 97.4855 | 97.4857 |
| $10/13$ | 97.4851 | 97.4853 |
| $47/61$ | 97.4858 | 97.4860 |

Between the left and middle points, extend the right secant to the
left. Its slope is at most $0.75$. Between the middle and right points,
extend the left secant to the right. Its slope is at least $-0.5$.
For $p<43/56$ or $p>47/61$ the signs of the slopes suffice.

[Sparse](F5Four/Sparse.lean) tracks the number and set of nonzero entries
and one multiplicity. [Interval](F5Four/Interval.lean) bounds
$(x/y)^{a/b}$ by computing $m=\lfloor x^a D^b/y^a\rfloor$ with
$D=10^{14}$. It uses the interval $[r/D,(r+1)/D]$ only after checking
$r^b\le m < (r+1)^b$. [Moments](F5Four/Moments.lean) computes the
averages from the masks, sharing the root computation for equal
numerators. [Evaluate](F5Four/Evaluate.lean) proves that the integer
computations bound the real sums. [Record](F5Four/Record.lean) checks
the three intervals in the kernel. If $\theta$ were at most the proposed
bound, then $p>0$ and we would have

$$
4\theta^{37}\le 4\cdot 3.8487917777767849051269231725^{37}
<5^{29}\cdot 97.484<5^{29} S(p)\le 4\theta^{37}.
$$

## Reproducing the checks

With Elan and Bubblewrap on Linux, run these commands from the repository root.

```sh
cd formalizations/f5-4ap
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
lake comparator --paranoid
```

The cache command is optional if Mathlib is already built. The default
target is `Solution`. The comparator builds `Challenge` separately, with
seven deliberate `sorry` warnings. [comparator.json](comparator.json)
allows only `propext`, `Classical.choice` and `Quot.sound` and leaves
no definitions open. The last command runs the additional checkers
bundled with Lean. To replay the default target and all its imports
including Mathlib, run `lake check`.

The pinned [Lake manifest](lake-manifest.json) requires only Mathlib and
its dependencies. All mathematical data and checks are in Lean. The
proof builds without the research checkout or the Python verifiers.
[formalization.yaml](formalization.yaml) records the mathematical sources,
their file hashes and the theorem correspondence. The Palomar project
directory is `formalizations/f5-4ap`.

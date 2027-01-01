# Capsets and sunflower-free families via quotient recursion

How large can a set in $\mathbb F_3^n$ be if it contains no affine line?
How many subsets of an $n$-element set can we take without choosing
three distinct sets with equal pairwise intersections? The four theorems below give
lower bounds on the two exponential growth rates and on the sizes
attained in each sufficiently large dimension.

Earlier capset bounds include $2.218$ by [Tyrrell](https://arxiv.org/abs/2209.10045)
and $2.230431461$ by [Lu](https://arxiv.org/abs/2611.30110v2).

[Challenge.lean](Challenge.lean) states the results using only Mathlib.
[Solution.lean](Solution.lean) proves them in the namespace `Shannon`.
The decimals denote exact rationals.

| Theorem | Conclusion |
| --- | --- |
| `capset_record` | $\Theta(C_3)>2.24540232$ |
| `large_capsets` | For every sufficiently large $n$, some capset has size greater than $2.24540232^n$. |
| `sunflower_record` | $\Theta(S_2)>1.58629136$ |
| `large_sunflower_free_families` | Every sufficiently large $n$ admits a sunflower-free family of more than $1.58629136^n$ subsets of an $n$-element set. |

A code forbids three words from forming a weak triple in every
coordinate unless all three words coincide.

* For $C_3$, weak triples satisfy $x+y+z=0$. This is $x+z=y+y$
  in characteristic three. [CodeGrowth](Shannon/CodeGrowth.lean)
  proves the equivalence with Mathlib’s `ThreeAPFree` in
  `isCode_iff_threeAPFree`.
* For $S_2$, the test excludes sunflowers and containments. Passing to
  one layer of a sunflower-free family removes containments at a cost
  of at most a factor of $n+1$.

[RateLimit](Shannon/RateLimit.lean) identifies both capacities with the
corresponding limiting growth rates. The proofs for all sufficiently large
dimensions use concatenation and padding.

## Why one valuation suffices

For each target $T$ we need a single valuation $V$ that multiplies on
products and satisfies $V(T)=\Theta(T)$. The two targets can use
different valuations.

Start with $d$ weighted alphabets including $T$. Multiply weights along
a word and sum them over a code. Let $F(v)$ be the base-two logarithm
of the [weighted capacity](Shannon/WeightedGrowth.lean) of the product
with $v_i$ copies of alphabet $i$.

The key is to make the forward and backward increments nearly equal
for every $i$ at the same $v$. When $v_i>0$, superadditivity gives
$F(v+e_i)+F(v-e_i)\le F(2v)=2F(v)$, so

$$
F(v+e_i)-F(v)\le F(v)-F(v-e_i).
$$

The gaps telescope along each line of a lattice cube.
[Averaging](Shannon/Valuation.lean) over $N^2e_T+\{1,\ldots,N\}^d$
gives a point with all gaps small. The $N^2$ copies of $T$ force its
increment to tend to $F(e_T)$. Along a common subsequence, the limiting
increments add on products. Exponentiating and applying
[compactness](Shannon/Compact.lean) gives $V$ on all finite weighted
alphabets with at least one positive weight.

## How a quotient gives a certificate row

Map blocks $B_i$ into an alphabet $P$, preserving letter weights. The
images may overlap. Whenever three letters map to a weak triple in $P$,
their block labels must form a weak triple in the quotient $Q$. If the
labels agree, the letters must form a weak triple in that block.

An [outer code](Shannon/Quotient.lean) on the labels forces the three
label words to agree. An inner code in the resulting product of blocks
then forces the words themselves to agree. This yields the
[quotient inequality](Shannon/Global.lean)

$$
\bigl(\forall i,\ w_Q(i)\le V(B_i)\bigr)\quad\Longrightarrow\quad V(Q)\le V(P).
$$

For example, group $0,1$ together and leave $2$ alone. A zero-sum triple
in $C_3$ cannot contain exactly two copies of $2$, so $S_2$ works as the
quotient. The two blocks have values 2 and 1. Writing $S(a,b)$ for the
value of $S_2$ with weights $a,b$, [`Target.two`](Shannon/Target.lean)
gives $S(2,1)\le\Theta(C_3)$.

Choose $0<p<1$ and maximize $x^p y^{1-p}$ over $x,y\ge0$ with
$S(x,y)\le1$. From the [maximizer](Shannon/ContactLaws.lean) move along
$(x+ta,y+tb)/(1+tS(a,b))$ for $a\ge0$, $b>0$, $t\ge0$. This stays
in the unit ball. The right derivative of the log objective at zero
is nonpositive, giving the [supporting line](Shannon/Contacts.lean)
$pa/x+(1-p)b/y\le S(a,b)$. At $(2,1)$ we obtain
[`Row.cap`](Shannon/ContactRows.lean)

$$
\frac{2p/x+(1-p)/y}{\Theta(C_3)}\le1.
$$

Each `Row` pairs a formula with a proof of the comparison. For instance,
the first entry in [AxialLocal](Shannon/AxialLocal.lean) uses `.cap 242`.
Index 242 in the [binary grid](Shannon/AxialPrices.lean) means
$p=0.61492$. The integer beside the row is its multiplier in the
final sum.

## The capset construction

In [Target](Shannon/Target.lean), $S$, $A$ and $K$ denote the values
of three weighted alphabets under the same $V$. Their arguments are
the letter weights, starting with letter 0.

| Value | Alphabet | Weak triples |
| --- | --- | --- |
| $S(a,b)$ | Ordered binary $S_2$ | All except those with exactly two ones |
| $A(a,b,c)$ | Signed $A_2$ | All triples without a zero, and permutations of $(0,i,i)$ |
| $K(a,b,c)$ | Ternary $C_3$ | Triples with sum zero modulo three |

It suffices to consider $K(1,1,1)=\Theta(C_3)\le9/4$.

The [word](Shannon/AxialWords.lean), [branch](Shannon/CuspArms.lean)
and [slice](Shannon/SliceWords.lean) tables use the same
[notation](Shannon/Ternary.lean). Number six positions from 0 to 5.
In `faces [3] 4`, the mask 3 lets positions 0 and 1 vary independently
over 1 and 2. The mask 4 fixes position 2 at 1. All other letters are 0.
For `parity 2 1`, we retain words with an odd number of twos in positions
2 through 5. Lean checks the expanded lists for forbidden triples.

[AxialBase](Shannon/AxialBase.lean) starts with six
ternary positions and one ordered position. When we translate
three blocks, only the sum of their translations matters for
the zero-sum test. [AxialIteration](Shannon/AxialIteration.lean)
uses this observation to add more ordered positions.

A [second construction](Shannon/CuspArms.lean) starts with two
asymmetric branches, with twelve centers on one side and ten on the
other. [CuspPrice](Shannon/CuspPrice.lean) shows that eleven centers
remain available at every later pair of ordered positions.
[AxialTable](Shannon/AxialTable.lean) turns the finite checks in
both constructions into inequalities for $V$.

The other comparisons study words with one or two occurrences
of the letter 2. A word with one 2 defines a [flag](Shannon/Flags.lean)
of binary vector spaces $L\subset U$. The positions carrying 1 span
$L$, and adjoining the axis of the 2 gives $U$. If $L$ has dimension
$d$, a random linear form misses $U$ with probability $2^{-(d+1)}$.
We intersect both spaces with the kernel of the form.

* **Selecting flags.** [RankSelection](Shannon/RankSelection.lean)
  reduces to a plane inside a three-dimensional space. Map an adapted
  basis to three vectors sampled independently and uniformly
  in $\mathbb F_2^7$. Acceptance depends only on the span of the
  first two images and the coset of the third. Lean checks the [table](Shannon/RankTable.lean)
  and counts 764,512 accepted triples out of 2,097,152.
  [RankPlane](Shannon/RankPlane.lean) proves independence of the
  choice of basis and excludes both kinds of forbidden triples.
  Induction retains at least $(764512/2097152)(7/8)=167237/524288$
  at every rank. For the [one-tip construction](Shannon/CrownClasses.lean)
  a further split costs a factor of two.
* **Repeating a cut.** If a form misses $U$, the whole flag survives.
  [ReturnCount](Shannon/ReturnCount.lean) sums the contribution of such
  retries. If $y$ is the chance of a miss, the factor is
  $(1+y)+y^2/(1-y)=1/(1-y)$. For a joint test,
  [ReturnRetest](Shannon/ReturnRetest.lean) takes another cut. A hit on
  $L$ lets us use the estimate one rank down.
* **Combining tests.** [Two binary splits](Shannon/TagSplit.lean)
  keep a common block in full and give the three other blocks shares
  $1/2,1/4,1/4$. [TwinWords](Shannon/TwinWords.lean) applies this
  to two single tests and their joint test. In a single test we can
  randomize the unused row without changing the selected words.
  [CrossUnused](Shannon/CrossUnused.lean) shows that the row hits the
  remaining upper space with probability at least $31/32$. This raises
  the weight of a surviving flag from $x$ to $x+31(1-x)/32$, where $x$
  is the first coordinate of a binary contact.
* **Counting outside axes.** When $n$ axes lie outside $U$, a first
  thinning keeps each with probability $1/2$. Separating the event
  that all survive gives a [binomial recurrence](Shannon/ShortRecurrence.lean).
  At $n=2$ we also have a [finite split](Shannon/OrbitTable.lean) of
  84 types. Of these, 27 form one side. On the other side 45 are
  isolated and the remaining twelve form four disjoint triples.
  This gives $S(15/28+\Theta(C_3)/21,9/28)$ as an alternative lower
  bound. [ReturnFour](Shannon/ReturnFour.lean) carries the estimates
  through four ranks.
* **Projecting to points.** We usually split along a hyperplane.
  In dimension three the nonzero points form the Fano plane.
  [FanoSquare](Shannon/FanoSquare.lean) groups 38 of its 49 ordered
  pairs into five classes. If the seven points have value $P$, this
  gives $P^2\ge S(S(16,12),K(4,4,2))$. The [point recurrence](Shannon/ProjectiveTower.lean)
  takes the better of the two bounds.

Finally, [ParityProgram](Shannon/ParityProgram.lean) builds the
odd and even classes on up to 63 sites. [ParityPairs](Shannon/ParityPairs.lean)
tracks the deletion of one even word and combines the translated classes.
At elaboration [`History.inflate`](Shannon/History.lean) expands
the signed and parity programs into lists of integers. The correctness
proofs work for arbitrary lists. The kernel checks the expanded data.

The [companion calculation](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/448d7395f38d1ab2e45e783231070b02b32a50f2/data/certificates/2026-12-31-cap-union-independent-audit/REPORT.md)
reports $2.245403156133343774672189478513$. The Lean result uses a
separate finite certificate for $2.24540232$. [Source notes](formalization.yaml)
identify the revisions and explain which arguments we adapted.

### The final capset inequality

Suppose $\Theta(C_3)\le2.24540232$. Append $\Theta(C_3)/2.24540232\le1$
to the 1,007 comparisons. Write $d_i$ for the difference between a
true log price and its value at the [reference point](Shannon/AxialPoint.lean).
We know $|d_i|\le30$. The reference table puts frequently used
pairs first. Each lookup checks that the key at the requested slot
identifies the intended variable.

[LogTangent](Shannon/LogTangent.lean) bounds the logarithm of each
expression from below by an affine function of the $d_i$. Products
become sums. For an addition, it takes the tangent to
$\log(e^x+e^y)$ at the reference point. The inequality
$\log r\ge1-1/r$ gives a rational lower bound for each constant term.

[AxialDual](Shannon/AxialDual.lean) takes a nonnegative integer combination
of the inequalities. With rounding errors included in $D$, the sum is
$C+\sum_i a_i d_i\le D$. But the [final check](Shannon/AxialCertificate.lean)
verifies

$$
30\sum_i|a_i|<C-D.
$$

The left side is below $9.0\cdot10^{26}$ and the right side exceeds
$8.6\cdot10^{28}$. Even the worst choice of the $d_i$ cannot close the
gap. [Columns](Shannon/Columns.lean) proves the digit bounds
for both certificates. [Packed](Shannon/Packed.lean) handles rounding
when the capset proof takes a weighted sum.

In each of 71 batches, `eval%` proposes a subtotal. The kernel checks
the five integers against the rows with `decide +kernel`.

## The sunflower construction

Now choose $V$ so that $S(1,1)=\Theta(S_2)$. Encode a word by the mask
of its **zero** positions. Complementation turns equality of the three
pairwise intersections into equality of the three pairwise unions.
This is the test [`Reads`](Shannon/FlowerGeomMask.lean).

For example, [`p_odd`](Shannon/FlowerGeomBlocks.lean) groups 27 masks
on six positions into the six singletons, the full mask, ten triples
and their complements. Each group is a code. Lean checks which groups
can participate in a weak triple. This bounds the value of the 27 masks
from below by the value of a four-letter quotient with weights
$(6,1,10,10)$. In the [shell relation](Shannon/FlowerCube.lean), for
example, $011$ is possible because the full mask contains each singleton.
The pattern $012$ would require a singleton and a triple to cover all six
positions. This quotient can be used again in larger products.

The certificate combines layouts from [Solstice](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/b6d10751d74e1753d029918f0f865ddefcdf0d1f/data/constructions/2026-12-29-solstice/README.md)
and [Parhelion](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/ef9cb872cbd9e2cd656433977a8e67e4bced0fa7/data/constructions/2026-12-31-parhelion/README.md).
Parhelion gives $1.58628737479710112877807538920784$. We chose new
distributions and multipliers for the combined collection.

* A [layout](Shannon/FlowerProduct.lean) contains a [program](Shannon/FlowerProgram.lean)
  of products, unions and quotients. It also carries a proof that every
  quotient [excludes](Shannon/FlowerPatterns.lean) the forbidden triples
  of labels. That proof works for all positive letter weights, so
  `rows_ok` can reuse 125 layouts for 241 comparisons.
  For example, [`planA3`](Shannon/SunProductA01.lean) uses entry 3 of
  [table A](Shannon/SunLayoutsA.lean). Its factors `bin¹² × tri × trit`
  are twelve ordered positions, one signed position and one ternary
  position. [Table B](Shannon/SunLayoutsB.lean) follows the same numbering.
  [FlowerLetters](Shannon/FlowerLetters.lean) defines all six alphabets.
* Each of the 1,977 [contacts](Shannon/SunContacts.lean) gives a
  supporting linear form as in the binary example above. Evaluating one
  form at another contact of the same alphabet gives a
  [comparison](Shannon/FlowerGates.lean) with 1. These comparisons link
  the different products.
* At a sum $u+v$ used $n$ times, we [split](Shannon/FlowerQuote.lean)
  $n=m+k$ in proportion to estimates of $u$ and $v$. For positive
  $m,k$, weighted AM–GM gives
  $n\log(u+v)\ge m\log(nu/m)+k\log(nv/k)$. A term with zero
  multiplicity is omitted. The inequality holds for every split, so
  rounding the estimates cannot invalidate the proof.
* To evaluate the logarithms we use the rational estimate
  $$
  \log t\ge\frac{(t-1)(10t^2+19t+1)}{3t(t^2+6t+3)}
  \qquad (t>0).
  $$
  Both sides vanish at one. The derivative of their difference has
  the sign of $(t-1)^5$, so the error is smallest there.
  [FlowerLog](Shannon/FlowerLog.lean) uses this estimate to check a
  table of 384 logarithms. Powers of two and a table lookup reduce
  each remaining calculation to a ratio close to one.

Finally suppose $\Theta(S_2)\le 1.58629136$. Combine the resulting
inequality with all 4,020 comparisons. The
[ledger](Shannon/FlowerLedger.lean) cancels the coefficients of all
intermediate quantities. The remaining log prices have absolute value
at most 64. Their coefficients have total absolute value 900,134.
After scaling the logarithms by $10^{17}$, the constant term exceeds
$3.59\cdot10^{25}$ and the error is below $5.77\cdot10^{24}$.
[`SunCertificate`](Shannon/SunCertificate.lean) checks the strict
contradiction using 167 subtotals.

## Verification

From the repository root, with Elan on your path, run

```sh
cd formalizations/capset-sunflower
lake exe cache get
lake build
lake comparator
```

The project pins Lean `v4.35.0-rc3` and its [dependencies](lake-manifest.json).
Comparator uses Bubblewrap on Linux with user namespaces enabled. All
data are in Lean. The large batches build in sequence to limit memory use.
Each capacity proof can also be built on its own.

| Bound | Lake target |
| --- | --- |
| $\Theta(C_3)$ | `lake build Shannon.AxialCertificate` |
| $\Theta(S_2)$ | `lake build Shannon.SunCertificate` |

The four `sorry` warnings belong to the independent statement template.
To inspect the axioms in the proofs, run in the project directory

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Shannon.capset_record
#print axioms Shannon.large_capsets
#print axioms Shannon.sunflower_record
#print axioms Shannon.large_sunflower_free_families
LEAN
```

All four proofs use only `propext`, `Classical.choice` and `Quot.sound`.

For [Palomar](https://palomar-registry.org/how-to-submit), use the
40-character SHA of the public commit containing this project. The
last two paths are the defaults for this project directory.

| Field | Repository-relative path |
| --- | --- |
| Project | `formalizations/capset-sunflower` |
| [Comparator](comparator.json) | `formalizations/capset-sunflower/comparator.json` |
| [Metadata](formalization.yaml) | `formalizations/capset-sunflower/formalization.yaml` |

# Corner-free sets over the field with three elements

Write $G_n=\mathbb F_3^n$. A corner in $G_n\times G_n$ consists of
$(x,y),(x+d,y),(x,y+d)$ with $d\in G_n$ nonzero. Let $r(n)$ be the
largest size of a set with no such corner. We prove

$$
\boxed{\displaystyle X=\lim_{n\to\infty}r(n)^{1/n}>7.7945850428046.}
$$

In particular $X>7.7945842860320$. There are corner-free sets of size
greater than $7.7945842860320^n$ in **every sufficiently large dimension**.
All decimals in the statements denote exact rationals.

## Statements

[Challenge.lean](Challenge.lean) defines the field, the corner-free
condition and the maximum cardinality directly. The three proofs in
[Solution.lean](Solution.lean) are in `Shannon.TernaryCorner`.

| Theorem | Conclusion |
| --- | --- |
| `corner_record` | The limit exists and exceeds $7.7945842860320$. |
| `large_corner_free_sets` | For all sufficiently large $n$ there is a corner-free set of size greater than $7.7945842860320^n$. |
| `corner_record_improved` | The limit exceeds $7.7945850428046$. |

The step $d$ can be any nonzero vector, including one with some
coordinates zero. The limit is over all dimensions tending to infinity,
so its value is independent of the convention at $n=0$. The proof
gives no explicit starting dimension for the second theorem.

## Relation to the source

The [source references](formalization.yaml) pin commit
`500983b418e86a106b933d2214a6edb21ed0746d` of
`enaslund/lower-bounds-shannon-capacity`. The notes in
`findings/2026-12-30-f3-corners.md` link to a Lean proof of
$X>7.7945550493391$ and an integer-grid certificate for
$X>7.7945842860320$ using ordered columns of shared chains.

We adapt the code and capacity lemmas, common linear map and circle
labels from that work. Here we match triples of positions after the
circle labels have been revealed. This gives a different finite
witness and the stronger bound in the third theorem. The source's
stationary flow calculation is outside this proof. The improvement is
relative to the cited work. Its priority in the wider literature is
unknown.

## Proof guide

### Three axes

Identify a point with $(x,y,-x-y)$. For the three points in the order
$(x,y),(x,y+d),(x+d,y)$, the first two agree on axis zero, the first
and third on axis one, and the last two on axis two. Conversely, these
three equalities force the displayed pattern, with $d$ possibly zero.
[Growth](Shannon/Growth.lean) identifies the limit with the supremum
of the rates of finite codes for this relation. Concatenation and
padding turn any strict lower bound on that supremum into a bound in
all sufficiently large dimensions.

In a [program](Shannon/Program.lean) each entry has an input and a
transcript. Each step of the transcript gives three integer labels
summing to zero. Observer $j$ sees axis $j$ of the input and **all**
labels from strictly earlier steps. Its menu must cover every possible
next label for that observer consistent with what it sees. The costs
in a menu are nonnegative and sum to at most one. The full transcript
must identify the entry. If its labels have costs $p_{tj}$, the entry
earns a factor

$$
\left(\prod_{t,j}p_{tj}\right)^{2/3}.
$$

[Quotient](Shannon/Quotient.lean) proves that the sum of these earnings
on blocks of $b$ trits is at most $X^b$. Take three words with the
same entry multiplicities and rotate the axes in successive words.
At each step the product of the costs along each axis is then the
same number $R$. For $R>0$ each axis has at most $1/R$ alternatives
of at least that cost. A [common linear map](Shannon/TernaryHash.lean)
separates these alternatives on all three axes. Only two images need
to be fixed because the labels sum to zero. This retains a fraction
at least a constant times $R^2$ across three words, giving the exponent
$2/3$. The multiplicities also fix squared norms, so the three pairwise
equalities force agreement of the whole transcript, step by step.
Polynomial losses in word length disappear on taking roots.

### The first labels and the matching rule

[Circle](Shannon/Circle.lean) packs cyclic digits into integer words
using bounded carries. At each position, the digits of the first two
observers determine the visible letter. The third digit absorbs an
incoming carry of at most two. The terminal carry costs a factor of
at most nine for the whole word, which disappears on taking roots.
The [first-stage weights](Shannon/Density.lean) use degree-ten
polynomials on the three arcs of the circle. Each mass is a sixth
power, giving a fourth power in the reward. An allowance for
rounding the circle coordinate absorbs the incoming carry. This
allowance vanishes as the mesh size tends to zero.

The [geometry](Shannon/Tiles.lean) uses nine triangles in three groups
of three. Each triangle has twelve signed permutations and six lattice
offsets. [Grid](Shannon/Grid.lean) checks that the interior points can
be decoded. Points with the same grid parameters in the three triangles
of a group give three roles for a joint program.

The [matching lemma](Shannon/Matching.lean) permits each role to be used
individually or marked for joint use. Rotate the marked roles across
three copies of a fixed word type. Their counts then match exactly.
For a fixed visible word the best program earns at least the average
over possible markings, so the marks need no extra label. Let $s_j$
be the individual payoffs and $z$ the joint payoff.
Using quartics $w_j$ with $|w_j|\le 1/2$, take $w_j^2$ as the individual
fraction. For each group [Packet](Shannon/Packet.lean) proves the price

$$
\sum_{j=0}^2 w_j^2s_j+\frac56 q(5-2q),
\qquad
q=z\prod_{j=0}^2\frac65(1-w_j^2).
$$

To see the cube root behind this formula, put $\alpha_j=1-w_j^2$.
When $z\ge 0$, the joint share $c$ of each role can be chosen with
$c^3=z\prod_j\alpha_j$. The three roles contribute $3c$.
The quadratic term is a lower bound on this contribution, since
$\max(q(5-2q)/3,0)^3\le\max(q,0)$. When the lower estimate $z$ is
negative, zero joint share suffices.

### Finite witnesses

The [table checks](Shannon/Table.lean) enforce zero sums, distinct
transcripts and the information available at each step.
Each [row](Shannon/Chunks.lean) stores three eleven-bit indices into
an array of shared columns, one per observer. Each column contains a
five-bit encoding of a base-three input, three four-bit labels biased
by seven and three twelve-bit menu indices. A menu lookup uses
the stage, observer, its input and the preceding transcript. Lean
checks that each selected index belongs to that menu and gives the
prescribed label. Each [quartic](Shannon/Amplitude.lean) stores the
fifteen coefficients of total degree at most four as signed integers
with common denominator $2^{14}$.

For example, row zero of [group zero](Shannon/Data0.lean) selects
columns $0,1,2$. The inputs $20,10,0$ give the three positions
$(2,1,0),(0,0,0),(2,1,0)$ when read from the least significant trit.
The successive triples of labels are $(1,2,-3),(-1,1,0),(2,1,-3)$.
For the first observation, input $20$ on axis zero, the menu has
indices $63,64,65$ and labels $-2,1,4$. The row selects $64$.

The search built the joint table by revealing the sum of three
integer lifts, then two individual lifts in an order depending on
that sum. The individual programs use one triple and two zero triples.
A quartic amplitude $u$ assigns cost $u^6/Z$ where $Z$ sums the
sixth powers in its menu. If $Z=0$, all costs in the menu are zero.
For the nine normalizers on a row, [Payout](Shannon/Payout.lean)
justifies replacing $(\prod Z)^{-2/3}$ by $(21-2\sum Z)/3$.
It proves the resulting polynomial inequality also for vanishing
normalizers.

| Group | Joint rows | Individual rows | Certified contribution |
| --- | ---: | ---: | ---: |
| [0](Shannon/Verify0.lean) | 3,344 | 37, 36, 37 | 2.639125724327 |
| [1](Shannon/Verify1.lean) | 3,242 | 37, 37, 35 | 2.597542195583 |
| [2](Shannon/Verify2.lean) | 3,121 | 36, 35, 36 | 2.542335752024 |
| Total | 9,707 | 326 | 7.779003671934 |

[Data0](Shannon/Data0.lean), [Data1](Shannon/Data1.lean) and
[Data2](Shannon/Data2.lean) contain the packed integers. Each contribution
above is a sum of twenty lower bounds for rows of a $20\times20$ rule,
before the error and cost adjustments. The search fitted the weights
numerically, discarded entries with small estimated contributions
and refitted the remaining weights. Lean checks every inequality used
by the proof.

### From the finite sums to the limit

Let $P$ be the sum of the three group prices. On a triangular grid
with rows of lengths $1,\ldots,N$, set

$$
A_N(P)=\frac{2}{N^2}\sum_{i=1}^N\sum_{j=1}^i
P(2i/N-1,2j/i-1).
$$

There are $12\cdot6\cdot9=648$ [copies](Shannon/Alphabet.lean)
of each group per grid point. The last factor counts translations
by a zero-sum triple of trits. The first-stage list budget is
$18(N+12)B_N$, with $B_N$ tending to a number at most $0.999$.
Dividing the price bound by $324N^2$ gives

$$
A_N(P)\le (1+12/N)^2 B_N^2 X.
$$

[Mesh](Shannon/Mesh.lean) bounds the error in each monomial by
telescoping along the rows. The limiting moments of $x^i y^j$ are
$(m_i+m_{i+1})m_j$, where $m_k$ is $1/(k+1)$ for even $k$ and zero
otherwise. The [rational rule](Shannon/Quadrature.lean) checks
the even moments through degree 110. Symmetry handles odd degrees
and the bound $|x|\le1$ suffices from degree 112 onward.

For a monomial the error between the grid sum and the rule is at
most $(8/N+5\cdot10^{-17})(3/2)^{i+j}$. [Majorant](Shannon/Majorant.lean)
propagates this estimate through sums and products without expanding
the large polynomials. [Transfer](Shannon/Transfer.lean) then takes
the limit as $N$ tends to infinity.

[Ledger](Shannon/Ledger.lean) evaluates two unsigned sums per table
using factors rounded at scale $2^{72}$. To keep kernel reduction
practical, [Packing](Shannon/Packing.lean) computes a dot product by
integer multiplication and [CRT](Shannon/CRT.lean) evaluates twenty
nodes simultaneously. Lean proves both identities, checks every
projector at every modulus, and bounds both sums before recovering
them from their residues.

Each group price has majorant at most $2\cdot10^6$. The
penalty term multiplies twelve rounded factors by a sum of rounded
sixth powers. This gives thirteen steps of rounding error, and the
quadratic expression doubles that count. The sum of the node
weights is at most two, giving the factor $52$ below.
[Check](Shannon/Check.lean) and [Record](Shannon/Record.lean) combine
the rounded total, the [rounding error](Shannon/Approx.lean) and
the quadrature error to give

$$
X\ \ge\ \frac{7.779003671934-
  3\cdot 2\cdot10^6\left(52\cdot 2^{-56}+5\cdot10^{-17}\right)}
  {0.999^2}
\ >\ 7.7945850428046.
$$

## Verification

The project pins Lean `v4.35.0-rc3` and [Mathlib](lake-manifest.json).
From the repository root with Elan available, run

```sh
cd formalizations/f3-corners
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
```

Comparator uses Bubblewrap on Linux with user namespaces enabled.
The three `sorry` warnings come from the independent Challenge template.
Solution imports no part of that template. All certificate data are in
Lean, so no search programs or external data files are needed.

With dependencies cached, a clean local build took about 11 minutes
with the two-thread setting above. Comparator took about 17 minutes.
Most of that time goes to the kernel calculations in `Shannon.Verify0`,
`Shannon.Verify1` and `Shannon.Verify2`.

To inspect the axiom dependencies from this project directory, run

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Shannon.TernaryCorner.corner_record
#print axioms Shannon.TernaryCorner.large_corner_free_sets
#print axioms Shannon.TernaryCorner.corner_record_improved
LEAN
```

The [comparator configuration](comparator.json) names the three
theorems and no definition holes. Comparator therefore requires every
definition in the dependency closure of their statements, including
`Trit`, `CornerFree` and `r`, to have the same body in Challenge and
Solution. It permits only `propext`, `Classical.choice` and `Quot.sound`.
Each theorem reports exactly those three axioms.

Both `lake build` and `lake comparator` passed locally. Comparator also
accepted the exported proofs against a separate build of Challenge using
just Lean and the pinned dependencies. The [checker pinned by Palomar](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/checker-revisions.json)
for this toolchain, `con-ron` v4.37.0-rc2, accepted all 32,027 declarations
in verified mode with two workers. NanoDa accepted the same export.

## Palomar project

For the [Palomar submission form](https://palomar-registry.org/how-to-submit),
the paths below are relative to the root of the public repository.

| Field | Path |
| --- | --- |
| Project | `formalizations/f3-corners` |
| Comparator configuration | `formalizations/f3-corners/comparator.json` |
| Metadata | `formalizations/f3-corners/formalization.yaml` |

The project uses the repository's Apache-2.0 license. The
[metadata](formalization.yaml) records the sources, proof strategy,
AI assistance and review status.

# Quotient recursion in Lean

[Challenge.lean](Challenge.lean) gives the definitions and five statements.
[Solution.lean](Solution.lean) proves them. The decimals are exact rationals.
All names below are in the namespace `Shannon`.

| Theorem | Conclusion |
|---|---|
| `sunflower_record` | $\Theta(S_2)>1.5854705059680133164284897691985347436064$ |
| `capset_record` | $\Theta(C_3)>2.2442315364859011928714343900240141106912$ |
| `capset_transfer` | $\Theta(C_3)^7\ge 192r-32+6/(r-1)$ at $r=\Theta(S_2)$ |
| `admissible_two_record` | $\Theta(A_2)>1.928068742663274760795450236140$ |
| `admissible` | $\Theta(A_k)=2$ for every integer $k\ge 3$ |

## Verification

Run from the repository root with Elan installed. The comparator uses
Bubblewrap on Linux with user namespaces enabled. The project pins
Lean `v4.35.0-rc3` and all [Lake dependencies](lake-manifest.json).
The cache download saves time compiling Mathlib.

```sh
cd formalizations/2026-12-26-capset-sunflower-bound
if [ -f "$HOME/.elan/env" ]; then . "$HOME/.elan/env"; fi
lake exe cache get
lake build
lake comparator
```

For [Palomar](https://palomar-registry.org/how-to-submit), the paths
are relative to the repository root.

| Field | Path |
|---|---|
| Project | `formalizations/2026-12-26-capset-sunflower-bound` |
| [Comparator](comparator.json) | `formalizations/2026-12-26-capset-sunflower-bound/comparator.json` |
| [Metadata](formalization.yaml) | `formalizations/2026-12-26-capset-sunflower-bound/formalization.yaml` |

The five `sorry` warnings belong to the independent statement template.
`Solution` imports only [Shannon](Shannon.lean) and its dependencies.
To see the axioms of the actual proofs, run in the project directory

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms Shannon.sunflower_record
#print axioms Shannon.capset_record
#print axioms Shannon.capset_transfer
#print axioms Shannon.admissible_two_record
#print axioms Shannon.admissible
LEAN
```

Each proof uses only `propext`, `Classical.choice` and `Quot.sound`.
The construction tables and numerical certificates are Lean literals.
The kernel checks the finite tests by reduction. There is no runtime
dependency on a solver, downloaded witness or research repository.

## Codes and valuations

For a ternary relation $H$, a code is a finite indexed family of words.
Every triple that is weak in every coordinate must have all three indices
equal. Each relation here contains the diagonal, so distinct indices give distinct
words. [Capacity](Shannon/Capacity.lean) is the supremum of the $m$-th
roots of code sizes over positive lengths $m$. The following
[equivalences](Shannon/CodeRelations.lean) use the tests with both
repeated and distinct indices.

* For $C_3$ a weak triple sums to zero modulo three. Codes are capsets.
* For $S_2$ a weak triple has zero, one or three ones. For three distinct
  sets this condition in every coordinate says the pairwise intersections
  coincide. For $A,A,B$ it says $A\subseteq B$. Codes are therefore
  sunflower-free antichains. For an ordinary sunflower-free family,
  [summing over the uniform layers](Shannon/SunflowerFamily.lean) gives
  the upper bound $(m+1)\Theta(S_2)^m$.
* For $A_k$ all-positive triples are weak. A triple containing zero is
  weak exactly when the other two entries agree. At $k=2$, repeated-index
  tests force the zero sets to be incomparable. Three distinct words need a
  coordinate of type $001$, $002$ or $012$, up to permutation.

For $1\le b<\Theta(H)$ the theorem [`eventually_large_codes`](Shannon/CodeGrowth.lean)
gives more than $b^n$ words in every sufficiently large dimension $n$.
One repeats a code of rate strictly above $b$ and pads to the desired length.
It follows that the $n$-th root of the maximum code size tends to capacity
for each of our relations. The [same proof](Shannon/RateLimit.lean) gives
the limit $\Theta(S_2)$ for ordinary sunflower-free families, since any
exponential factor of base greater than one eventually exceeds $n+1$.

Fix a target. A **valuation** assigns a price to each finite weighted
hypergraph of positive total mass. It is multiplicative on products,
dominates capacity and equals capacity at the target.
[Valuation](Shannon/Valuation.lean) first handles a finite
family by taking slopes of log capacity as factor multiplicities change.
[Compactness](Shannon/Compact.lean) gives a simultaneous choice.
The [quotient rule](Shannon/Global.lean) lets us group words into blocks
and use their prices as weights of a smaller hypergraph. Its price is a
lower bound on the host price. Blocks may overlap, so every possible
labelling of a weak triple must pass the projection test.

Write $S,A,K$ for the prices of the binary, two-arm and ternary relations.
A [contact](Shannon/ContactLaws.lean) maximizes a weighted geometric mean
on a face of the unit ball. Differentiating along segments gives a linear
lower bound. At a binary contact $(x,y)$ of frequency $0<p<1$ we have
$S(x,y)=1$ and, for $a\ge 0$ and $b>0$,

$$
S(a,b)\ge (p/x)a+((1-p)/y)b.
$$

The same contacts serve every occurrence of the corresponding price.

## Three numerical proofs

For each target we suppose that its capacity $\Gamma$ is at most a
rational threshold. We then combine inequalities for the same valuation
to obtain a contradiction. For capsets we take the slightly larger
threshold $2.244232$ ([`Axial.certificate_bound`](Shannon/AxialCertificate.lean)).
The comparison counts omit the extra row for the assumed upper bound.

| Target and certificate | Contacts | Log coordinate slots | Comparisons |
|---|---:|---:|---:|
| [Capsets](Shannon/AxialCertificate.lean) | 187 | 379 | 341 |
| [Sunflowers](Shannon/SunCertificate.lean) | 247 + 33 | 598 | 562 |
| [Admissible sets](Shannon/AdmCertificate.lean) | 347 + 114 | 1,412 | 641 |

### Capsets

Choose a [point fraction](Shannon/Point.lean) $q$ with $S(1,q)\le 2q$
and a [coefficient](Shannon/SignedLine.lean) $\rho$ with
$A(a,b,b)\ge b+\rho a$ for positive weights. Set $Z=A(1,2+q,2+q)$.
Averaging [subspace tests](Shannon/ActiveLayer.lean) and evaluating
[eleven ranks](Shannon/AxialRank.lean) gives, for $a,b\ge 0$,
$h=a+b>0$, $c>0$ and integral $n\ge 1$,

$$
K(a,b,c)^n\ge h^{n-1}(\Gamma/3)S(\eta n c,h),\qquad
\eta=0.007850106+0.029199776\rho+0.091805006Z.
$$

[Integer power tests](Shannon/TerminalPrice.lean) bound the roots needed
at the leaves of a [six-trit construction](Shannon/AxialWords.lean) with
one extra binary coordinate. Its 674 labelled entries use 431 distinct
trit strings. [Two translations](Shannon/AxialStep.lean) extend the
arms with pairs of binary positions in opposite orders. After seven pairs,
an [infimum](Shannon/AxialIteration.lean) bounds the remaining cost per
unit of center weight. When both translations use the same coordinate,
[an extra block](Shannon/Shadow.lean) uses suffixes outside all translated
arms and leaves one ternary coordinate free.

A second construction [partitions 108 binary words](Shannon/Residual.lean)
of length seven into the center and two arms of sizes 49 and 58.
The first arm or $Z$ starts a [signed product](Shannon/SignedSeed.lean).
[Three additional positions](Shannon/ThreeBits.lean) price each of the
two largest blocks of the second arm, which enters the last extension.
A [subset program](Shannon/SignedOrders.lean) allows the arms to add
positions in different orders. It checks freshness and agreement on
each subset and requires the final mask to be full.

The new [weighted comparison](Shannon/Polar.lean) joins these constructions.
A doubled binary letter can represent two trits. Write $z$ for the
restored trit and $x_0,\ldots,x_5$ for the other six. Give weight $b$
to the class $z+x_2+x_3+x_4+x_5=0$ and weight $a$ elsewhere. This sum
is invariant under both translations. An affine change of coordinates
preserves zero sums and makes this weight depend on just one coordinate.
After the tips are removed, the distinguished class contains none of the
12 center entries, 52 of 192 ordinary entries and 28 of 160 marked entries
in each arm. Writing $\tau$ for the continuation cost, we get

$$
S(140a+52b,132a+28b)+12a\tau\le K(a,a,b)\Gamma^6.
$$

A [ternary position](Shannon/TritOrders.lean) in the signed product can
now use this estimate and costs $\Gamma$ at unit weights.
[AxialDual](Shannon/AxialDual.lean) checks 315 local comparisons, one
tilt, seven translation rows, two rows with an extra block, five binary
products and eleven products with a ternary position.

### Sunflowers

Identify a word with the mask of its zero positions. Three masks read a
weak triple exactly when their pairwise unions agree. In particular, a
weak triple containing the empty mask must have equal other masks.
[Projection trees](Shannon/FlowerGeomTree.lean) use this rule to check
quotients and to split each block further.

On six positions take the empty mask for the center. The arm of price
$P$ consists of the 27 masks of sizes 1, 3 and 6. The arm of price $Q$
consists of the 30 masks of sizes 2 and 4. Let $B$ be the price of the
pairs and quadruples on five positions, $U=A(1,1,1)$ and $H$ the price
of the [four-role quotient](Shannon/Seeds.lean). The
[six-position comparison](Shannon/FlowerGeometry.lean) gives

$$
H(6,1,10,10)\le P,\qquad S(5U,B)\le Q,\qquad A(1,P,Q)\le\Gamma^6.
$$

The same $P,Q,B$ work with extra binary weights. For example, putting
$F(t)=S(t,1)$ we have

$$
X=S(tP,Q+t),\qquad Y=S(S(5tU,B),1+S(tB,5U)),\qquad
A(1,X,Y)\le\Gamma^6 F(t).
$$

The [other inequalities](Shannon/FlowerGeomSpec.lean) include two
orders for appending factors and estimates of $B$ by extending a
four-position block. All added factors appear in the cost.
A [seven-position quotient](Shannon/FlowerGeomNest.lean) also allows
unequal weights, using symmetry to average the last two roles of $H$.

All seven groups of comparisons use [the same table](Shannon/SunShort.lean)
of 247 binary and 33 signed contacts. The first five slots hold
$P,Q,U,\Gamma,B$. Each signed contact has three slots and each binary
contact has two. Equal arm frequencies share a coordinate.

* [446 short comparisons](Shannon/FlowerSimple.lean) include support
  inequalities and products starting from the six-position construction.
* [68 signed products](Shannon/FlowerStar.lean) group words by parity.
  [The program](Shannon/AdmValProgram.lean) checks which positions each
  class uses, allowing one additional factor of type $H$ paid for by $P$.
* [44 orders of binary positions](Shannon/FlowerPaths.lean) let the two
  arms add positions in different orders. Each [extension](Shannon/FlowerRoute.lean)
  must use a fresh position and two arms on the same smaller set.
* [Four nested comparisons](Shannon/FlowerNest.lean) apply these
  extensions inside the weighted seven-position quotient.

For each group, Lean's `eval%` supplies a candidate subtotal. The
[proof of agreement](Shannon/FlowerLedger.lean) requires `decide +kernel`
to recompute the credit, debit and all coefficients. Only the seven
checked subtotals enter the final sum.

### Two-arm admissible sets

[Partition the words](Shannon/AdmPositions.lean) into the zero word and
two more classes by parity of the number of letters equal to 2.
[Quotient trees](Shannon/AdmClasses.lean) combine disjoint position sets.
A [shared coloring](Shannon/AdmDivided.lean) keeps the two pieces of a
split class consistent. The [even class](Shannon/AdmCorners.lean) on
two factors has four cells, $10,01,11,22$. A [joint bound](Shannon/AdmJoint.lean)
on this class can be retained as one factor grows and used after a
regrouping of three factors.

Write $E(a,b,c,d)$ for the price of the four cells. A
[single marked letter](Shannon/OneMark.lean) gives a supporting form

$$
E(a,b,c,d)\ge a+b+c/16.
$$

In detail, [four steps of the rank bound](Shannon/OneMarkRate.lean)
give the fraction $17/50$. With total exceptional mass 16 we get
$E(1/2,1/2,16/n,0)^n\ge68/25>e$. Convexity then gives
$E(1/2,1/2,s,0)\ge1+s/16$ for $s>0$. Symmetry, homogeneity and
monotonicity give the stated form.

Repeated small steps of the signed square give a further lower bound.
Passing to a limit in a [finite Taylor sum](Shannon/AdmEuler.lean)
preserves the inequality. [Downward rounding](Shannon/AdmDiscount.lean)
through 48 squarings bounds the exponential discount from below.
The [interpreter](Shannon/AdmProgram.lean) runs 2,291 instructions
using [50 rules and seven merge choices](Shannon/AdmRuleData.lean).
At each node of a rule the [projection check](Shannon/AdmCompatibility.lean)
records the possible third letters for every pair. It suffices to test
nondecreasing triples of labels because the source and target relations
are symmetric. The [data](Shannon/AdmData.lean) include 347 signed and directional
contacts and 114 four-letter contacts. [AdmBalance](Shannon/AdmBalance.lean)
checks 641 comparisons, including eight bounds on individual coordinates.

## The common integer check

The search supplies reference values and nonnegative integer multipliers.
It need not certify optimality or accuracy. Put $M=10^{20}$. For a positive
row $u\le 1$ with reference $a/M>0$, [LogTangent](Shannon/LogTangent.lean)
constructs a linear form $z$ in log displacements and an error allowance
$E$ such that

$$
z-E\le M(\log u-\log(a/M))\le M\log(M/a)\le M^2/a-M.
$$

Products add the lower bounds. Sums use a tangent to log-sum-exp.
[Packing](Shannon/Packed.lean) stores the two signs separately, with
176 bits per digit and mixing weights of denominator $2^{88}$.
An addition incurs at most $3\cdot30\cdot1412=127080$ extra units of
error. The proof checks the digit sizes before extracting a weighted
sum and when computing the final residual.

Thus $M+z\le E+\lfloor M^2/a\rfloor+1$. Weight each inequality and
sum. The constant terms give the credit on the left and debit on the
right. A zero reference contributes nothing. Each log displacement has
absolute value at most 30. If $R$ is the sum of absolute coefficients
of the combined linear form, the credit cannot exceed the debit plus
$30R$. All three certificates give a strictly positive surplus, a
contradiction. The following optional check proves all three surpluses.

```sh
lake env lean --stdin <<'LEAN'
import Solution
open Shannon Tangent
def surplus (b : Bill) : ℕ := b.credit - (b.debit + radius * residue b.terms)
set_option maxHeartbeats 128000000
example : surplus Axial.Certificate.result = 21869183816567685726494646801715 := by decide +kernel
open Flower.Wide Flower.Wide.Certificate in
example : surplus (withTarget samples (10^18) 15854705059680133164284897691985347436064
    (10^40) combined) = 12601287119817753640740379362642 := by decide +kernel
open Adm.Partition Adm.Partition.Certificate
example : surplus (balance samples catalog rows tests) =
    6812776694395018051481305481231 := by decide +kernel
LEAN
```

## The other two theorems

For the [transfer](Shannon/LowerBounds.lean), take the valuation exact
at $C_3$. Write $y=S(1,1)$ and let $\lambda\ge 1/2$ be its binary
[endpoint slope](Shannon/Endpoint.lean). For $3/2\le r\le\Theta(S_2)$
we have $y\ge r$ and $y\ge 1+\lambda$. The two arms of the
[seven-coordinate quotient](Shannon/Nested.lean) each have weights at
least $(192,160)$. Restoring 32 units of the second weight costs at
most 32. Their average price is therefore at least $192y-32$, and
the center adds at least $6/\lambda$. Since

$$
6/(r-1)-6/\lambda\le 192(y-r),
$$

the sum is at least $192r-32+6/(r-1)$. The theorem uses $r=\Theta(S_2)$,
which is at least $3/2$ by the endpoint estimate.

For $k\ge3$, the zero positions determine a codeword, giving the upper
bound 2. Give the letter $0$ weight $p$ and each positive letter weight
$1-p$ for $0\le p\le1$. The [square construction](Shannon/Admissible.lean)
for three arms gives the following bound on the best total weight $F$.

$$
F(2m,p)\ge F(m,p^2)F(m,2p/(1+p)).
$$

Iteration at $p=1/2$ gives rates arbitrarily close to 2, and the same
codes work with any larger alphabet.

## Sources and scope

For context, [Tyrrell, Definition 2.5](https://arxiv.org/pdf/2209.10045v2#page=3)
gives the admissibility tests in Edel's capset construction.
[Lu, version 2](https://arxiv.org/abs/2611.30110v2) obtains a capset rate
above 2.230431461. [Frankl, Pach and Pálvölgyi, p. 2](https://math.nyu.edu/~pach/publications/OddSunflowerReprint032124.pdf#page=2)
report a sunflower rate above 1.551 from Deuber et al. These are reference
points for the two exponential growth problems. We make no priority claim.

Eric Naslund's unpublished draft of 23 December 2026 supplies the code
model (§2, §7), square constructions (§9, §12.1), valuation and endpoint
estimates (§10) and nested quotient (§13, §14.1). The transfer formula is
a deduction from these estimates. The three numerical proofs adapt the
December 2026 research notes and data in the `recursion-web-master`
branch of `enaslund/lower-bounds-shannon-capacity`. For the same
thresholds we use alternative certificates with fewer comparisons
and integer arithmetic suited to kernel reduction. The search programs
and their optimality lie outside the formalization. The notes and draft
may be unavailable to readers. All arguments used here are included.

[formalization.yaml](formalization.yaml) records source revisions,
prior formalizations, AI assistance and self-review. The project uses
the [Apache 2.0 license](../../LICENSE).

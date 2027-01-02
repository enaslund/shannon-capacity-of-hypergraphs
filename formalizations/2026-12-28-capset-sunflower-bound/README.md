# Quotient recursion in Lean

[Challenge.lean](Challenge.lean) gives the definitions and five statements.
[Solution.lean](Solution.lean) proves them. The decimals are exact rationals.
All names below are in the namespace `Shannon`.

| Theorem | Conclusion |
|---|---|
| `sunflower_record` | $\Theta(S_2)>1.5860541$ |
| `capset_record` | $\Theta(C_3)>2.2453769$ |
| `capset_transfer` | $\Theta(C_3)^7\ge 192r-32+6/(r-1)$ at $r=\Theta(S_2)$ |
| `admissible_two_record` | $\Theta(A_2)>1.929389206059749833994664655182$ |
| `admissible` | $\Theta(A_k)=2$ for every integer $k\ge 3$ |

## Verification

Run from the repository root with Elan installed. The comparator uses
Bubblewrap on Linux with user namespaces enabled. The project pins
Lean `v4.35.0-rc3` and all [Lake dependencies](lake-manifest.json).
The cache download saves time compiling Mathlib.

```sh
cd formalizations/2026-12-28-capset-sunflower-bound
if [ -f "$HOME/.elan/env" ]; then . "$HOME/.elan/env"; fi
lake exe cache get
lake build
lake comparator
```

For [Palomar](https://palomar-registry.org/how-to-submit), the paths
are relative to the repository root.

| Field | Path |
|---|---|
| Project | `formalizations/2026-12-28-capset-sunflower-bound` |
| [Comparator](comparator.json) | `formalizations/2026-12-28-capset-sunflower-bound/comparator.json` |
| [Metadata](formalization.yaml) | `formalizations/2026-12-28-capset-sunflower-bound/formalization.yaml` |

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
to obtain a contradiction. The comparison counts omit the assumption
on the capacity. The input counts include the common scalar prices.

| Target and certificate | Contacts | Log inputs | Comparisons |
|---|---:|---:|---:|
| [Capsets](Shannon/AxialCertificate.lean) | 309 + 117 | 858 | 738 |
| [Sunflowers](Shannon/SunCertificate.lean) | 497 | 1,268 | 1,263 |
| [Admissible sets](Shannon/AdmCertificate.lean) | 707 + 151 | 2,589 | 1,059 |

The certificates prove two slightly stronger inequalities.
[`Axial.certificate_bound`](Shannon/AxialCertificate.lean) gives
$\Theta(C_3)>2.245377$ and [`Flower.certificate_bound`](Shannon/SunCertificate.lean)
gives $\Theta(S_2)>1.586054912365$. The public statements follow by
comparison of rationals.

### Capsets

Choose a [point fraction](Shannon/Point.lean) $q$ with $S(1,q)\le 2q$
and a [coefficient](Shannon/SignedLine.lean) $\rho$ with
$A(a,b,b)\ge b+\rho a$ for positive weights. The
[four-position orders](Shannon/WaveFour.lean) bound $\rho$.
The [two-row selection](Shannon/WaveSelector.lean) separates two arms
of an active subspace test. At the first two ranks we use their signed
prices, starting with $A(1,2+q,2+q)$. At the remaining ranks we use a
common contact of frequency $0.82$. This gives an explicit fraction
$\eta$ [after eleven ranks](Shannon/WaveRank.lean). For the ternary
line $K$, $a,b\ge 0$, $h=a+b>0$, $c>0$ and integral $n\ge 1$ we get

$$
K(a,b,c)^n\ge h^{n-1}(\Gamma/3)S(\eta n c,h).
$$

[Two linear estimates](Shannon/TritSlope.lean) follow by varying $n$.
The [certificate](Shannon/RankPrice.lean) combines them with weights
$0.68$ and $0.32$. It also uses a [ternary square](Shannon/WaveSquare.lean)
and [four-coordinate sections](Shannon/WaveQuad.lean).

A [six-trit construction](Shannon/AxialWords.lean) with one extra
binary coordinate has 674 labelled entries using 431 distinct trit
strings. [Two translations](Shannon/AxialStep.lean) extend the arms
with pairs of binary positions in opposite orders. An
[infimum](Shannon/AxialIteration.lean) bounds the remaining cost per
unit of center weight. For a second initial estimate, restore a trit
$z$ in place of the binary coordinate. With $d=x_2-x_3-x_4+x_5$, give
weight $t$ for each zero among $z+d,z-d$. These are two coordinates
in a [new basis](Shannon/BasisHost.lean), so the
[weighted construction](Shannon/BasisPrice.lean) costs $K(1,1,t)^2\Gamma^5$.

The [parity construction](Shannon/ParityHost.lean) partitions words by
their sets of present letters. The empty set forms the center. Odd
and nonempty even sets give two arms that can add positions in
different orders. A [limit of ordered positions](Shannon/ParityLimit.lean)
gives a block with discount $u$. After $l$ blocks, lower estimates $X,Y$
on the two arms give a [signed price](Shannon/ParityClaim.lean)
$A(u^l,X,Y)$, hence a lower bound $\rho u^l+(X+Y)/2$.
A [three-position comparison](Shannon/ParityTriple.lean) can join two
disjoint sets of positions on the even side. The
[program](Shannon/ParityProgram.lean) checks each reference, mask and
block count. There are 18 such products with 17,156 instructions.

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

On four positions write $G$ for the odd masks' price and $W$ for
the nonempty even masks' price. Then $B\ge S(G,W)$. The
[additional estimates](Shannon/FlowerRates.lean) include signed products
on $G$, [comparisons](Shannon/FlowerGeomPairs.lean) on $W$ and
[crossed orders](Shannon/FlowerGeometry.lean) on eight positions.
A [seven-position quotient](Shannon/FlowerGeomNest.lean) also allows
unequal weights, using symmetry to average the last two roles of $H$.

All 15 subtotals use [the same table](Shannon/SunShort.lean) of 270
binary, 162 signed, 59 four-corner, three shell and three segment
contacts. A shell is the four-role quotient on six positions.

* [949 short comparisons](Shannon/FlowerBasic.lean) include supporting
  forms, bounds on individual prices and comparisons on faces.
* [122 small products](Shannon/FlowerMoves.lean) use 19 quotient trees.
  Each [projection check](Shannon/FlowerBoxes.lean) permits unrestricted
  positions and accounts for their cost.
* [123 larger products](Shannon/FlowerRelay.lean) interleave binary
  positions with distinguished factors. Thirteen use two shells. A
  [joint step](Shannon/FlowerTagged.lean) combines a shell, an ordinary
  digit and the remaining arms.
* [69 further comparisons](Shannon/SunLayouts.lean) comprise nine
  layer estimates, 57 singleton layouts and three nested products.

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
The proof allows an [ordered pivot](Shannon/AdmPivot.lean) and an
[ordered mark](Shannon/AdmOrderedMark.lean). An
[integrated binary step](Shannon/AdmPulse.lean) uses a common finite
string of factors inside a product. One length suffices for every
use of the product, including disjoint pieces of the same class.

The [interpreter](Shannon/AdmProgram.lean) runs 32,064 instructions
and shares 4,052 intermediate estimates. At each node of a
[rule](Shannon/AdmRuleData.lean) the [projection check](Shannon/AdmCompatibility.lean)
records the possible third letters for every pair. The
[data](Shannon/AdmData.lean) include 703 signed, four directional
and 151 four-letter contacts. The 1,059 comparisons include three
bounds on individual coordinates.

## The common integer check

The search supplies reference values and nonnegative integer multipliers.
Put $M=10^{20}$. For the capset and sunflower proofs, given a positive
row $u\le 1$ with reference $a/M>0$, [LogTangent](Shannon/LogTangent.lean)
constructs a linear form $z$ in log displacements and an error allowance
$E$ such that

$$
z-E\le M(\log u-\log(a/M))\le M\log(M/a)\le M^2/a-M.
$$

Products add the lower bounds. Sums use a tangent to log-sum-exp.
[Packing](Shannon/Packed.lean) stores the two signs separately, with
176 bits per digit and mixing weights of denominator $2^{88}$.
An addition incurs at most $3\cdot30\cdot2589=233010$ extra units of
error. The proof checks the digit sizes before extracting a weighted
sum and when computing the final residual.

Thus $M+z\le E+\lfloor M^2/a\rfloor+1$. Weight each inequality and
sum. The constant terms give the credit on the left and debit on the
right. A zero reference contributes nothing. Each log displacement has
absolute value at most 30. If $R$ is the sum of absolute coefficients
of the combined linear form, the credit cannot exceed the debit plus
$30R$. The capset rows may use different reference points. A
[rational bound on the logarithm](Shannon/LogOffset.lean) pays for the
[change to a common point](Shannon/BillChange.lean). For these two
certificates, Lean's `eval%` supplies candidate subtotals. The
[proof of agreement](Shannon/Subtotal.lean) requires the kernel to
recompute the credit, debit and every coefficient.

For admissible sets we [propagate the integer weights backwards](Shannon/ReversePrice.lean).
Products pass the weight to both inputs. At sums the smaller input's
share rounds down and the remainder goes to the other input. This
costs at most two units per sum. The [39 parts](Shannon/AdmCertificate.lean)
account for every use of a shared estimate. The
[final comparison](Shannon/AdmStatement.lean) checks exact cancellation
on the intermediate estimates and charges the residual on the inputs.

All three certificates give a strictly positive surplus, a contradiction.
The following optional check proves the surpluses at the exact
thresholds used by the certificates.

```sh
lake env lean --stdin <<'LEAN'
import Solution
open Shannon Tangent
def surplus (b : Bill) : ℕ := b.credit - (b.debit + radius * residue b.terms)
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
open Axial Axial.Certificate in
example : surplus (withTarget origin (10^18) 2245377 (10^6) combined) =
    380836241180348135701817418357 := by decide +kernel
open Flower.Wide Flower.Wide.Certificate in
example : surplus (withTarget samples (10^18) 1586054912365 (10^12) combined) =
    44504236690138811505755743 := by decide +kernel
open Adm.Partition Adm.Partition.Certificate
def invoices : List Invoice :=
  [bill0,bill1,bill2,bill3,bill4,bill5,bill6,bill7,bill8,bill9,bill10,bill11,bill12,
   bill13,bill14,bill15,bill16,bill17,bill18,bill19,bill20,bill21,bill22,bill23,bill24,bill25,
   bill26,bill27,bill28,bill29,bill30,bill31,bill32,bill33,bill34,bill35,bill36,bill37,bill38]
def total := invoices.foldl (fun p b => p.combine b.demand) Report.blank
example : total.credit - (total.debit + radius * total.fee (2^12)) =
    2596614302 := by decide +kernel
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
branch of `enaslund/lower-bounds-shannon-capacity`. The proofs use
smaller certificates fitted to the stated thresholds and integer
arithmetic suited to kernel reduction. The search programs
and their optimality lie outside the formalization. The notes and draft
may be unavailable to readers. All arguments used here are included.

[formalization.yaml](formalization.yaml) records source revisions,
prior formalizations, AI assistance and self-review. The project uses
the [Apache 2.0 license](../../LICENSE).

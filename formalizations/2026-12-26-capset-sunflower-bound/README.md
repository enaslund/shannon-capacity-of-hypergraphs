# Quotient recursion in Lean

[Challenge.lean](Challenge.lean) gives the definitions and five statements.
[Solution.lean](Solution.lean) proves them. The decimals are exact rationals.
All names below are in the namespace `Shannon`.

| Theorem | Conclusion |
|---|---|
| `sunflower_record` | $\Theta(S_2)>1.583327504033067762$ |
| `capset_record` | $\Theta(C_3)>2.244056151501889891$ |
| `capset_transfer` | $\Theta(C_3)^7\ge 192r-32+6/(r-1)$ at $r=\Theta(S_2)$ |
| `admissible_two_record` | $\Theta(A_2)>1.92670555070096$ |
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

For [Palomar](https://palomar-registry.org/how-to-submit), select the project
path `formalizations/2026-12-26-capset-sunflower-bound` with the default
[comparator.json](comparator.json) and [formalization.yaml](formalization.yaml).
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
equal. Each relation here contains the diagonal, so indices give distinct
words. [Capacity](Shannon/Capacity.lean) is the supremum of the $m$-th
roots of code sizes over positive lengths $m$.

* For $C_3$ a weak triple sums to zero modulo three. Codes are capsets.
* For $S_2$ a weak triple has zero, one or three ones. For three distinct
  sets this condition in every coordinate says the pairwise intersections
  coincide. For $A,A,B$ it says $A\subseteq B$. Codes are therefore
  sunflower-free antichains. Restricting a general sunflower-free family
  to its largest uniform layer loses at most a factor of $m+1$, which
  leaves the exponential rate unchanged. This last observation is informal.
* For $A_k$ all-positive triples are weak. A triple containing zero is
  weak exactly when the other two entries agree. At $k=2$, repeated-index
  tests force the zero sets to be incomparable. Three distinct words need a
  coordinate of type $001$, $002$ or $012$, up to permutation.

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

Each proof assumes its target capacity $\Gamma$ is at most the claimed
threshold. The constructions below supply inequalities that contradict
this assumption. Counts exclude the one extra row for the assumed bound.

| Target and certificate | Contacts | Weighted comparisons |
|---|---:|---:|
| [Capsets](Shannon/AxialCertificate.lean) | 156 | 317 |
| [Sunflowers](Shannon/SunCertificate.lean) | 89 | 179 |
| [Admissible sets](Shannon/AdmCertificate.lean) | 82 | 88 |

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
trit strings. [Two translations](Shannon/AxialStep.lean) extend five
arm estimates with two binary positions taken in opposite orders.
After seven pairs, an [infimum](Shannon/AxialIteration.lean) bounds the
remaining cost per unit of center weight.

A second construction [partitions 99 binary words](Shannon/Residual.lean)
of length seven into a center and two arms of 49 words. The main arm
or $Z$ starts a [signed product](Shannon/SignedSeed.lean). The other
arm can enter the last extension. A [subset program](Shannon/SignedOrders.lean)
allows the arms to add positions in different orders. Each step checks
freshness and agreement on the resulting subset. The final mask must be
full. [AxialDual](Shannon/AxialDual.lean) combines 234 local comparisons,
8 coefficient bounds, 29 translation rows and 46 signed products.

### Sunflowers

[SunShell](Shannon/SunShell.lean) uses 43 words of length six. In terms
of zero sets, the center is empty. The first arm combines six four-sets
with nine pairs crossing a $3+3$ partition. The second groups singletons,
the full set and two complementary families of ten triples. This gives
$A(1,S(6,9),H(6,1,10,10))\le \Gamma^6$, with $H$ the price of the
[four-role quotient](Shannon/Seeds.lean).
[SunRows](Shannon/SunRows.lean) runs the subset program inside the second
arm, closes it with one reserved position and applies a final signed step
to the outer quotient. Each factor is charged once.
[SunDual](Shannon/SunDual.lean) combines 11 such products with 157
contact comparisons, 3 coordinate bounds and 8 bounds at unit weights.

### Two-arm admissible sets

[Partition the words](Shannon/AdmPositions.lean) into the zero word and
two more classes by parity of the number of letters equal to 2.
[Quotient trees](Shannon/AdmClasses.lean) combine disjoint position sets.
A [shared coloring](Shannon/AdmDivided.lean) keeps the two pieces of a
split class consistent. The [even class](Shannon/AdmCorners.lean) on
two factors has four cells, $10,01,11,22$. We keep the constant and
[linear terms](Shannon/AdmLinear.lean) in the cell weights, dropping
nonnegative higher terms.

Repeated small steps of the signed square give a further lower bound.
Passing to a limit in a [finite Taylor sum](Shannon/AdmEuler.lean)
preserves the inequality. [Downward rounding](Shannon/AdmDiscount.lean)
through 48 squarings bounds the exponential discount from below.
The [interpreter](Shannon/AdmProgram.lean) runs 3,835 instructions with
16-bit fields. For each of 4 signed, 15 even and 7 merge trees, it checks
that every weak triple projects to a weak triple at each node.
[AdmBalance](Shannon/AdmBalance.lean) tests supporting forms at unit
points or bounds the sum of their arm coefficients. It combines 86 such
tests and 2 coordinate bounds using 231 logarithmic variables.

## The common integer check

The search supplies reference values and nonnegative integer multipliers.
It need not certify optimality or accuracy. Put $M=10^{16}$. For a positive
row $u\le 1$ with reference $a/M>0$, [LogTangent](Shannon/LogTangent.lean)
constructs a linear form $z$ in log displacements and an error allowance
$E$ such that

$$
z-E\le M(\log u-\log(a/M))\le M\log(M/a)\le M^2/a-M.
$$

Products add the lower bounds. Sums use a tangent to log-sum-exp.
[Packing](Shannon/Packed.lean) stores the two signs separately, with
144 bits per digit and mixing weights of denominator $2^{72}$.
The proof bounds the rounding loss and checks the digit sizes.

Thus $M+z\le E+\lfloor M^2/a\rfloor+1$. Weight each inequality and
sum. The constant terms give the credit on the left and debit on the
right. A zero reference contributes nothing. Each log displacement has
absolute value at most 24. If $R$ is the sum of absolute coefficients
of the combined linear form, the credit cannot exceed the debit plus
$24R$. All three certificates give a strictly positive surplus, a
contradiction. The following optional check proves the exact surplus
in each case, in table order.

```sh
lake env lean --stdin <<'LEAN'
import Solution
open Shannon Tangent
def surplus (b : Bill) : ℕ := b.credit - (b.debit + radius * residue b.terms)
set_option maxHeartbeats 40000000
example : surplus Axial.Certificate.result = 639842343683644979041054837 := by decide +kernel
example : surplus Flower.Certificate.result = 47335316028268767486429655752 := by decide +kernel
open Adm.Partition Adm.Partition.Certificate
example : surplus (balance samples trees rows tests) =
    11649261206145087893531264185 := by decide +kernel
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
a deduction from these estimates. The three thresholds come from later
research notes. We reduced the witnesses and proved their arithmetic
in Lean, replacing the earlier separate compiled checks. The notes and
draft may be unavailable to readers. All arguments used here are included.

[formalization.yaml](formalization.yaml) records source revisions,
prior formalizations, AI assistance and self-review. The project uses
the [Apache 2.0 license](../../LICENSE).

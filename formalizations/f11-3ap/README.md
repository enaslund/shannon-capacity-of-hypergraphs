# Progression-free sets over the field of eleven elements

Let $r(n)$ be the largest size of a subset of $\mathbb F_{11}^n$ in
which $x+z=2y$ implies $x=y=z$. Put

$$
q=6.721941038178462830506515669704.
$$

We prove $\lim_{n\to\infty}r(n)^{1/n}=\Theta(P_{11,3})>q$.
The decimal denotes an exact rational. In $P_{11,3}$ the same word
$y$ is the midpoint in every coordinate.

[Challenge.lean](F11/Challenge.lean) states the results using Mathlib.
[Solution.lean](F11/Solution.lean) proves them in the namespace `Shannon`.

| Theorem | Conclusion |
| --- | --- |
| `f11_record` | The supremum of positive-length code rates exceeds $q$. |
| `f11_rate_tendsto` | The $n$-th roots of the largest `ThreeAPFree` set sizes tend to this supremum. |
| `large_f11_three_ap_free` | Every sufficiently large $n$ admits a `ThreeAPFree` set of more than $q^n$ vectors. |

A code is an indexed family of words. A coordinatewise progression
forces its three indices to agree, including when indices repeat.
[`f11Sizes_eq`](F11/Solution.lean) proves that the sizes of codes are exactly
the sizes of progression-free sets. Repeating a code of rate above $q$
and padding the last few coordinates gives the last theorem.

## Ordered blocks

The [pinned Shannon library](https://github.com/enaslund/shannon-capacity-of-hypergraphs/tree/1e7bc01807d43ca7062c0b134398aefc1b3e1aaf/formalizations/2026-12-30-capset-sunflower-bound)
gives a single valuation $V$ that multiplies on products, respects the
quotient inequality and takes the value $\theta=\Theta(P_{11,3})$ on
the full digit alphabet. In particular a set of length-$`m`$ words has
value at most $\theta^m$.

Suppose a list of blocks has the following property. In a progression
whose midpoint block comes no later than either endpoint block, all
three blocks agree. Then the union has value at least the sum of the
block values. [Order](F11/Order.lean) splits off the first block.
On the two labels, a zero in the midpoint forces zeros at both ends.
Thus each layer of words with a fixed number of zeros is a code.
One of the $n+1$ layers carries at least $1/(n+1)$ of the total
weight. The loss disappears on taking $n$-th roots. The quotient
inequality and [induction on the list](F11/Words.lean) give the claim.

## The two recursions

[Rows](F11/Rows.lean) contains the 47 states in the source order.
There are 6,425 singleton prefixes, 22 lines and one short block.
An ordinary block writes three digits and scales the continuation by
a nonzero field element. A tag $11j+c$ means state $j$ with multiplier
$c$. A line uses $(x-t,y+t,z)$ with $t$ in one of the alphabets

$$
 A=\lbrace 0,1,2,3,4,5,6 \rbrace,\qquad B=\lbrace 0,1,2,3,4,5,7 \rbrace,\qquad D=A\cup B.
$$

The short block writes $6,2$, returns to state 17 and appends a free
digit **after** the continuation. Its third test digit is the first
digit of the continuation. With two terminal digits, every word at
depth $n$ now has length $3n+2$.

A progression of prefixes with early midpoint can survive the test
when the blocks differ. In that case [RowCheck](F11/RowCheck.lean)
requires a guard forbidding the corresponding zero sum of scaled
suffixes, with the midpoint multiplier multiplied by $-2$. The test
includes ties. Testing all nine possible third digits from state 17
rules out every such triple involving the short block.
[Closure](F11/Closure.lean) verifies the terminal exclusions and
propagates guards one digit at a time. The 1,238 guard triples at
block boundaries retain distinct scalar multiples of the source's
612 normalized triples. Each lookup checks all three tags.

Write $a,b,d$ for the values of $A,B,D$ and $x_i(n)$ for the value of
state $i$ divided by $\theta^{3n+2}$. Then $0<x_i(n)\le 1$.
Suppose $\theta\le q$. [Physical](F11/Physical.lean) proves

$$
 q^3 x_i(n+1)\ \ge\ \sum_{e\text{ in row } i} p_e x_{j_e}(n).
$$

A singleton has $p_e=1$, a line has $p_e=a,b$ or $d$, and the short
block has $p_e=q$ because it uses only two coordinates.

[Templates](F11/Templates.lean) gives ordered boxes in three products
of parameter alphabets. Marked positions call a smaller order on a
digit and a tail of $B$ positions. [Sites](F11/Sites.lean) lifts the
finite tests to arbitrary depths, including the reflection $t\mapsto6-t$.
The fixed phase is a single digit with a free tail. We start the other
three phases empty. If $T_m$ is their total value, the next step gives
$T_{m+1}=22b^m+T_m$. Taking $r=\sup_m T_m/b^m$ in the three box
comparisons gives the [four inequalities](F11/Parameters.lean)

$$
\begin{aligned}
a^2b^2 &\ge 43+203b+4b^2+2(1+b)r,\cr
ab &\ge 24+b+2r,\cr
abd &\ge 35+(23+b)d+dr,\cr
br &\ge 22+r.
\end{aligned}
$$

## Exact arithmetic

The 47 state inequalities and four parameter inequalities have the form
$u(Y)\ge\sum_s c_s s(X)$, where $u,s$ are monomials of degree at most
four. Here $X$ and $Y$ are consecutive vectors of state values with
$a,b,d,r,q$ adjoined. [Weights](F11/Weights.lean) supplies a positive
reference vector $\rho$ with denominator $U=10^{40}$, using $q$ itself
for the last coordinate. Put $N_s=U^4s(\rho)$ and
$L_s(X)=\log(s(X)/s(\rho))$.

A rule of scale $m$ assigns each term an integer weight
$0\le w_s\le m c_s N_s$. Put $M=\sum_s w_s$. Apply $1+\log z\le z$
to $z=s(X)N_u/(u(Y)N_s)$, multiply by $w_s$ and sum. The rule gives

$$
 M+\sum_s w_s L_s(X)\ \le\ M L_u(Y)+mN_u.
$$

[Certificate](F11/Certificate.lean) checks that the coefficients of
all 47 states and four parameters balance exactly across the two sides.
The $q$ coordinate has zero displacement. [Balance](F11/Balance.lean)
justifies packing the coefficients into base $2^{768}$ by bounding
every digit by four times the total weight. The kernel also verifies
$G=\sum M-\sum mN_u>0$ using integers.

Consequently the same linear combination of log displacements increases
by at least $G$ at every step. Its coefficients are nonnegative and
the state values are bounded above by one. [Growth](F11/Growth.lean)
proves the contradiction and [Apply](F11/Apply.lean) specializes it
to the construction.

To find the weights, we applied power iteration to the state matrix
at the reference digit prices and normalized at state 9. Solving
the balance equations gives approximate scales. Small reductions in
the weights of transitions to state 1 (state 4 in row 38) and four
parameter terms remove the rounding errors. The proof uses only the
resulting integers.

## Verification

From the repository root with Elan installed, run

```sh
cd formalizations/f11-3ap
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
```

The project pins Lean `v4.35.0-rc3` and its [dependencies](lake-manifest.json).
Comparator uses Bubblewrap on Linux. Its three `sorry` warnings come
from the independent statement template. The solution has no holes.
For the extended verification, run `lake comparator --paranoid`.
This also checks the exported solution with Lean's paranoid kernel,
lean4lean, NanoDa, Con-Leche and Con-Ron.

The following command reports only `propext`, `Classical.choice` and
`Quot.sound` for each theorem.

```sh
lake env lean --stdin <<'LEAN'
import F11.Solution
#print axioms Shannon.f11_record
#print axioms Shannon.f11_rate_tendsto
#print axioms Shannon.large_f11_three_ap_free
LEAN
```

For [Palomar](https://palomar-registry.org/how-to-submit), use the project
directory `formalizations/f11-3ap`. The qualified modules `F11.Challenge`
and `F11.Solution` keep the two source files distinct from those in the
pinned Shannon project. [comparator.json](comparator.json) lists the
three theorems and no `definition_names`, so there are no definition
holes. The challenge specifies every definition in full. Comparator
follows the dependencies of the three statements and requires each
definition it reaches, including `capacity` and `f11Sizes`, to have the
same type and body in both modules. [formalization.yaml](formalization.yaml)
records the source revision and proof adaptations. The witness is
`data/constructions/2026-12-30-p11-3ap/rows.json` in
`enaslund/lower-bounds-shannon-capacity`, with SHA-256
`bb84777d10c487a7bdfd6ff727ac8d60917e59248ec6c70ba09359adf58f1b4a`.
All data needed for verification are Lean literals in this project.

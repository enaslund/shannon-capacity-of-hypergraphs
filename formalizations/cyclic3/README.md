# The cyclic sunflower hypergraph

A triple over $\mathbb F_3$ is weak if it is constant or has sum one.
In a code, three words that are weak in every position must be the
same word. This test includes two copies of one word and a third word.

The [challenge](Challenge.lean) states the bounds and the
[solution](Solution.lean) proves

$$
\Theta(\mathrm{Cyclic}_3) >
\frac{1902864213691959}{10^{15}} >
\frac{1902864213689987}{10^{15}}.
$$

The last fraction is the bound in the construction notes. The first
uses the same 528 comparisons with stronger lower bounds for 72 shared
coordinates. All decimal constants are exact. Whether the capacity is
two remains open.

## Statements

All names below are in the namespace `Shannon`. The challenge imports
only Mathlib. It uses the same indexed codes, capacity and cyclic relation
as the [capflower project](../capflower/Capflower/Challenge.lean).

| Theorem | Conclusion |
| --- | --- |
| `cyclic3_record` | The strict lower bound $1.902864213689987$ from the certificate |
| `cyclic3_sharpened` | The stronger strict lower bound $1.902864213691959$ |
| `cyclic3_growth` | The nth roots of the maximal code sizes converge to capacity |
| `large_cyclic3_codes` | For all large $n$ there are codes larger than $1.902864213689987^n$ |
| `cyclic3_short_code`, `cyclic3_sqrt` | The code $02,11,20$ and the rate $\sqrt 3$ |
| `cyclic3_cube_root` | The rate $6^{1/3}$ |
| `cyclic3_radical` | The rate $(9+18\sqrt{2+\sqrt 2})^{1/6}>1.8663267$ |
| `cyclic3_family_card`, `cyclic3_family_triples`, `cyclic3_no_transversal` | The fifteen words, their exact readings and separation of the translates |
| `valuation_lemma` | A simultaneous valuation exact on a chosen alphabet |
| `three_arm_identity` | The price of three equal arms with a center |
| `slope_inequality`, `arm_support` | The two right derivatives, their product bound and the signed supporting forms |
| `cyclic3_square_bounds`, `cyclic3_family_prices` | The square and the two uses of labels on the fifteen words |
| `cyclic3_one_bit`, `cyclic3_recursion` | The one-bit inequality and an invariant for finite and limiting updates |

[Growth](Shannon/Growth.lean) obtains $\sqrt3$ directly from the
length-two code. To prove convergence it concatenates independent
choices from a fixed code and pads the remaining positions. The
exponential gain over a smaller rate eventually pays for this bounded
amount of padding.

## A common valuation

For a weighted alphabet, a word has the product of its letter weights.
The weight of a code is the sum of its word weights. [Basic](Shannon/Basic.lean)
defines capacity by the supremum of all positive-dimensional rates.
The valuation dominates capacity, multiplies on products and adds on
disjoint unions. Given a target, we can arrange equality there.

A vertex may belong to several blocks. Every assignment of a weak
reading to blocks must yield a weak reading of the labels. This
includes three occurrences of a single vertex. Under that condition
one may assign each label the price of its block. The resulting label
price is at most the price of the original alphabet.

The valuation proof adapts the [capset and sunflower development](../capset-sunflower/README.md).
The adapted files are part of this project. Mathlib is the sole direct
dependency in [lakefile.toml](lakefile.toml).

1. [WeightedGrowth](Shannon/WeightedGrowth.lean) considers log capacity
   as a function of the multiplicities of finitely many factors.
   [Valuation](Shannon/Valuation.lean) averages the gaps between forward
   and backward increments over lattice cubes near many copies of the
   target. The gaps telescope along each line. Limiting increments agree
   in both directions and give additive log prices for products.
2. [Quotient](Shannon/Quotient.lean) lifts a label code by choosing an
   inner code on the product of blocks specified by each label word.
   [Union](Shannon/Union.lean) splits words by their string of components.
3. [Compact](Shannon/Compact.lean) and [Global](Shannon/Global.lean)
   obtain a common valuation. [Extension](Shannon/Extension.lean)
   handles empty alphabets, all-zero weights and empty blocks.
   [Prices](Shannon/Prices.lean) derives the weight laws, including
   convexity from disjoint union and the block rule.

[Blocks](Shannon/Blocks.lean) keeps a map from each block into the
ambient alphabet, so it can track distinct occurrences of the same
vertex. [Trees](Shannon/Trees.lean) checks small constructions by
enumerating all forbidden triples of children at each node.
[Separation](Shannon/Separation.lean) reduces the checks on symmetric
relations to one ordering of each forbidden pattern.

## The short bounds

Use the valuation exact at the unit-weight cyclic alphabet $U$, and put
$t=V(U)$. Let $P$ allow all triples with a repetition and put $p=V(P)$.
In $A_k$ all triples of positive letters are weak, and a zero forces
the other two letters to agree. Write $B(a,b)$ for the price on $A_1$
and $A(a,b,c)$ for the price on $A_2$. Put $F(a,b)=A(a,b,b)$ and
let $f(a,b)$ be the price on $A_3$ with weights $(a,b,b,b)$. The
doubled letter of the proper binary reading $011$ has weight $b$.
[Arms](Shannon/Arms.lean) proves that all three prices $B,F,f$ lie
between the maximum and the sum of their two nonnegative arguments.

[Short](Shannon/Short.lean) groups $U^2$ by the sum of its coordinates.
The fiber of sum two is the code $02,11,20$. All three fibers are
independent, and their labels admit $P$, giving $t^2\ge 3p\ge 3$.
A second grouping gives a path with proper readings
$011,122$ and weights $(1,1,2)$. Two copies of $P$ provide four tags
$00,01,12,22$, any three of which have a rainbow coordinate. Using these
tags on the path gives $t^2p^2\ge f(1,f(1,2))$.

[Three](Shannon/Three.lean) minimizes $f$ on the nonnegative unit
segment. The [square](Shannon/Squares.lean) gives
$f(a,b)^2\ge f(a^2,f(2ab,b^2))$. At a minimizer of value $r$ this
implies $r^2\ge r^2+r(1-r)a^2$. Both endpoints have value one, so
$f(a,b)=a+b$ for all nonnegative inputs. It follows that $t^6\ge36$.

The right derivatives of $B(1,s)$ and $F(s,1)$ at zero are $\lambda$
and $\sigma$. [Slopes](Shannon/Slopes.lean) uses subadditivity to get
$B(1+as,s)\ge B(1,s)+as(1-s)$. In the binary marked square take the
limit first in $a$ and then in $s$. This gives $\lambda\sigma\ge1/2$.
The signed square and the supporting forms now give

$$
F(1,1)^2\ge A(1,F(2,1),B(2,1))\ge 2+\lambda+\sigma\ge2+\sqrt2.
$$

[Family](Shannon/Family.lean) uses the coordinate pairs $(1,4)$ and
$(3,2)$. With $u_i=(i,-i)$ and $v_i=(i-1,-i-1)$, the fifteen words of
$D$ are $o_i=(u_i,u_i)$, $x_i=(v_i,u_i)$, $y_i=(u_i,v_i)$ and
$z_{ij}=(u_j,u_i)$ for $i\ne j$. Up to permutation, the proper weak
readings are exactly

$$
o_i x_i x_i,\quad o_i y_i y_i,\quad x_i z_{ij} z_{ij},\quad
y_j z_{ij} z_{ij},\quad x_i y_j z_{ij}.
$$

No weak reading has one word from each translate $D+a\mathbf 1$.
The translates therefore give
$t^4\ge pV(D)$. Reusing the four tags on $D\times P^2$ in
[Hand](Shannon/Hand.lean) gives $p^2V(D)\ge 3+6F(1,1)$. Thus

$$
t^6\ge9+18\sqrt{2+\sqrt 2}.
$$

## Parity and marked trees

[Tags](Shannon/Tags.lean) chooses the labels using the indices of the
words of $D$. [Masks](Shannon/Masks.lean) proves the local exclusions
for an arbitrary suffix. For an even prefix a marker with digit one
and zero suffix joins the whole zero child. For an odd prefix there
is no additional marker. [Recursion](Shannon/Recursion.lean) starts
at $(\delta,Y,Z)=(1,2B(1,1),F(1,2))$. Each $B(d,e)\le1$ with
$d,e\ge0$ allows the update

$$
(\delta,Y,Z)\mapsto
(d\delta,\ B(dY+e\delta,eZ),\ B(dZ,eY)).
$$

Every state satisfies $3F(\delta,Y)\le t^4$. This holds also in the
[closure](Shannon/States.lean) of the attainable states.
[Flow](Shannon/Flow.lean) iterates the fixed form $x+\lambda y$ on
positions of weights $(1,h/\lambda)$, normalizing by the actual
$B(1,h/\lambda)$ at each step. Put $h=-\log(d)/n$ with $0<d<1$.
The two powers $(1\pm h)^n$ tend to $1/d$ and $d$, and the nth
power of the cost tends to $1/d$. This gives the limiting update
of equation (9) in `cyclic3_recursion`. Both updates may be applied
in any finite order.

A separate construction uses $A_2$, five or six binary positions,
and two $P$ positions. [Marker](Shannon/Marker.lean) prices each
fixed tag digit at $1/p$ and each wildcard at one. The [five
trees](Shannon/Certificate/Trees.lean) can use different bit orders
in different subtrees. [Plans](Shannon/Plans.lean) checks each
remaining list of positions up to permutation. Through a marker,
the other two suffix masks have to agree. This reduces the remaining
checks to colors and tags at equal masks.

[PlanPrices](Shannon/PlanPrices.lean) proves the resulting inequality.
Both signed branches have the same splits, prices and form choices.
Both sets of tag assignments are checked. [Marked](Shannon/Marked.lean)
expands their common price once. At a matching contact $(d,e)$ with
form $(h,g)$, the equation $hd+ge=1$ preserves the unmarked contribution
one through every fork. A slope test then gives the derivative comparison.

## Verifying the strict inequality

[Contacts](Shannon/Contacts.lean) maximizes $x^a y^b$ on a nonnegative
unit ball for positive frequencies $a+b=1$. Differentiating along a
normalized perturbation gives the supporting form with coefficients
$a/x,b/y$. The 266 frequency triples are all binary or have equal sign
counts. [Profiles](Shannon/Profiles.lean) can therefore use $B$ and
$F$ throughout.

**Why the stronger bound works.** For counts $(A,B,B)$ the two equal
coordinates of the signed input $(x,y,y)$ share the variable $y$.
The coefficient of $y$ on the symmetric section is $2B/((A+2B)y)$.
Testing at $(0,1)$, where $F(0,1)=1$, gives $y\ge 2B/(A+2B)$.
This doubles the lower bound obtained by testing one arm. The positive
residual exponents of these variables sum to 14,946, so this contributes
14,946 additional units to the base-two logarithm of the product.

[Checker](Shannon/Checker.lean) proves that every encoded comparison
is valid. The supplied certificate has 204 direct form tests, 262
finite tree comparisons, 19 derivative comparisons, 42 [parity
comparisons](Shannon/ParityRows.lean) and the bound $3p\le t^2$.
For example, writing $w=1/t$ and $r=1/p$, the last comparison is the
single term $3w^2/r\le 1$. The first four variable indices stand for
$w,\lambda,\sigma,r$, respectively. Pairs of contact coordinates follow.

The original 21,351 payments are distributed among 28,005 expanded
terms. When several occurrences have the same exponent vector, the
transcriber splits their payment in proportion to their coefficients
and assigns the integer remainder to the last occurrence. This keeps
the row total and every exponent sum unchanged.

For a row $\sum_j T_j\le1$ with $T_j=c_jX^{v_j}$, give term $j$
multiplicity $m_j>0$ and put $N=\sum_j m_j$.
[Payments](Shannon/Payments.lean) sums the inequalities

$$
m_j\log(N T_j/m_j)\le N T_j-m_j.
$$

The result is a linear inequality in the logarithms of the variables.
[Laurent](Shannon/Laurent.lean) and [Columns](Shannon/Columns.lean)
add their exponents in base $2^{64}$. Lean checks a bound on all digits
before using exact cancellation. The exponent of $1/t$ is
$9\thinspace 999\thinspace 999\thinspace 999\thinspace 999\thinspace 034$. This is a multiplicity in the proof,
independent of the block length of any code.

For a proposed threshold $T$, assume $t\le T$ and include the
comparison $t/T\le1$ with this multiplicity. For the other variables
include the appropriate lower or upper bounds to cancel the residual
exponents. It remains to show that the resulting constant is positive.

[LogGrid](Shannon/LogGrid.lean) checks lower bounds on base-two
logarithms by integer powers. For $D=2^{72}$ and a positive ratio
$a/b$, a hint $k$ claims $k/D-128\le\log_2(a/b)$. A table of twelve
rational upper bounds on successive 64th roots of two is checked by
raising to the 64th power. The twelve base-64 fractional digits of
$k/D$ then give an upper bound on $2^{k/D}$, compared directly with
$2^{128}a/b$. At the stronger threshold, the checked lower bound on
the total base-two logarithm is

$$
\frac{5801035680145288228829}{4722366482869645213696}>1.
$$

This contradicts the summed inequality. In [Data](Shannon/Certificate/Data.lean)
the payment for a term is the integer $2^{80}m_j+k$, packed into
136 bits. The first term occupies the least significant bits.
`eval%` proposes 43 subtotals. Each must pass `decide +kernel` on the
original expressions and payment data before it can be used.

After building, the two integers in the displayed margin can be
checked directly from the subtotals.

```lean
import Shannon.Certificate.Data

open Shannon Shannon.Certificate

example : (combine subtotals).score - LogGrid.offset * (combine subtotals).weight =
    5801035680145288228829 := by decide +kernel
example : 64 ^ LogGrid.roots.length = 4722366482869645213696 := by decide +kernel
```

## Reproduction

With Elan and Bubblewrap on Linux, run from the repository root.

```sh
cd formalizations/cyclic3
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
```

The cache command is optional with a populated Mathlib cache. The
default target is `Solution`. The comparator builds `Challenge`
separately, with 19 deliberate theorem holes. The only permitted
axioms in [comparator.json](comparator.json) are `propext`,
`Classical.choice` and `Quot.sound`. No definition is left open.
The optional command `lake check` replays the default target with
its imported declarations, including Mathlib.

For a smaller build, `lake build Shannon.Growth` checks the code,
its elementary rate and the convergence argument. Its only project
import is `Shannon.Basic`. The command `lake build Shannon.Hand` checks
the valuation, the two other short bounds and the fifteen-word
family independently of the numerical certificate.

The build needs neither Python nor a separate research checkout.
With the original certificate and Python 3.10 or newer, this optional
command compares both data modules byte for byte without writing files.

```sh
python3 -ISB scripts/transcribe.py --check /path/to/certificate.json
```

Omit `--check` to regenerate the data. [The metadata](formalization.yaml)
include the input hashes and theorem correspondence. The project directory
for [Palomar](https://palomar-registry.org/how-to-submit) is
`formalizations/cyclic3`.

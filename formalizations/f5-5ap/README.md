# Line-free sets over the five-element field

Let $r_5(n)$ be the largest size of a subset of $\mathbb F_5^n$ containing
no full affine line. The Lean proofs establish

$$
\lim_{n\to\infty} r_5(n)^{1/n}
 = \Theta(P_{5,5}) > 4.363329446614093268789174094845,
$$

$$
\Theta(Z) > 2.208299673146382193638823438372424544225565078,
\qquad
\Theta(P_{5,5})^6 \ge 5^5 \Theta(Z).
$$

The decimal literals are exact. The first bound gives more than
$(4.363329446614093268789174094845)^n$ points in every sufficiently large
dimension.

[Challenge.lean](F5Lines/Challenge.lean) contains the definitions and
statements with only Mathlib imports. [Solution.lean](F5Lines/Solution.lean)
proves all five statements in the `Shannon` namespace.

| Theorem | Content |
| --- | --- |
| `f5_zero_sum_record` | Strict bound for the zero-sum relation $Z$ |
| `f5_5ap_lift` | Six-coordinate comparison, independent of the numerical bounds |
| `f5_5ap_record` | Strict bound for the line relation $P_{5,5}$ |
| `f5_5ap_growth` | Limit of the nth roots of `lineFreeNumber` |
| `large_f5_5ap_free` | Existence of line-free sets in all large dimensions |

## Checking the project

From the repository root, with Elan and Linux Bubblewrap available, run

```sh
cd formalizations/f5-5ap
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
lake comparator --paranoid
```

The cache command is optional if Mathlib is already built. The
[manifest](lake-manifest.json) pins Mathlib and its dependencies.
The proof needs no files from another formalization, research checkout
or Python installation. The default build imports the solution only.

The [comparator configuration](comparator.json) has no definition holes.
The five `sorry` warnings when building the challenge are its statement
placeholders. Each solution theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. All finite checks reduce in the
kernel. The last command is optional and also runs the independent
checkers bundled with Lean.

## Definitions and lift

A reading consists of five indexed words. The order of the five rows
is fixed across the coordinates. Each column of $P_{5,5}$ has the form
$(x+td)_{t=0}^4$, while each column of $Z$ has sum zero. Repetitions
are allowed. In a code, a reading satisfying the relation in every
coordinate forces all five indices to agree. The constant readings
make every code injective. Capacity is the supremum of $|C|^{1/n}$
over codes of positive length $n$.

[Growth](F5Lines/Growth.lean) proves both directions of the correspondence
with line-free sets. Concatenating copies of a finite code and padding
unused positions by zero proves the large-dimension statement.

[Lift](F5Lines/Lift.lean) labels a point of $\mathbb F_5^6$ by
$x+q(u,v)+c(a,b,e)$, with $q(u,v)=u^2-2v^2$ and $c$ the expanded
cubic determinant from the construction. Each label admits all $5^5$
choices of the five nonlinear coordinates. Along a line the label is
a cubic in the line parameter, so its five values sum to zero. A
constant label forces the cubic, quadratic and linear parts of the
direction to vanish successively. Consequently, lifting each word
of a length-$`n`$ zero-sum code gives $5^{5n}$ words of length $6n$
per original word. The formal proof applies the substitution rule
below to the six-coordinate fibers.

## Weighted comparisons

[Basic](F5Lines/Basic.lean) allows nonnegative letter weights. A word
weighs the product of its letters and an independent family weighs
the sum of its words. For a chosen unweighted target,
[Prices](F5Lines/Prices.lean) and [Capacity](F5Lines/Capacity.lean)
construct a simultaneous valuation $v$ that bounds independent weights
and equals capacity at the target. A maximal product-closed collection
of valid upper bounds supplies the least consistent price for each
alphabet.

* [Products](F5Lines/Products.lean) puts codes on the rows and columns
  of a rectangle to prove $v(GH)=v(G)v(H)$.
* [Addition](F5Lines/Addition.lean) proves additivity as a lower bound
  for separated cells. Splitting a square by whether two cell labels
  agree improves any uniform factor below one.
* [Quotient](F5Lines/Quotient.lean) proves the substitution rule. If
  readings project to a relation on labels, we can price each label by
  the value of its fiber. [Weights](F5Lines/Weights.lean) and
  [Letters](F5Lines/Letters.lean) control the effect of changing a weight.

## The signed blocks

[Blocks](F5Lines/Blocks.lean) checks the fourteen words by enumerating
all 8,568 multisets of five indices. A coordinate swap supplies the
second orientation. [Roles](F5Lines/Roles.lean) records the conditions
on the classes $A_+,A_-,E,I$ of weights $a,b,c,f$, respectively.
[Transfer](F5Lines/Transfer.lean) checks the eighteen cells on those
four roles, including repeated rows.

[Returns](F5Lines/Returns.lean) prices the two outputs. Write $B$
for the bit relation allowing 0, 1, 3 or 5 ones. For input weights
$(1,z)$ the output weights are

$$
U=2((a+b)z+c+f), \qquad Y=v(J(L,fz)),\qquad
L=v(H(a+cz,b+cz,cz)).
$$

Here $H$ restricts $Z$ to $1,-1,2,-2$ with the last two weights equal.
The relation $J(L,d)$ keeps the zero-sum readings in which zero occurs
zero, two or five times. Zero has weight $L$ and all other letters have
weight $d$. Its restriction to $0,1,-1$ gives $Y\ge L+2fz$.

Write $C$ for an upper bound on the product of the block and zero-sum
prices. [Propagation](F5Lines/Propagation.lean) proves that for
$z,k\ge 0$,

$$
 k\le U(z),\quad kr\le Y(z)
 \quad\Longrightarrow\quad
 k\thinspace v(B(1,r))\le C\thinspace v(B(1,z)).
$$

If $a+b>0$ and $z>0$, the choice $U(z)=C$ implies $Y(z)\le Cz$. Indeed, if
$r=Y(z)/C>z$, the transfer gives $v(B(1,r))\le v(B(1,z))$.
At input $r$ we have $U(r)>C$ and $Y(r)\ge Y(z)>Cz$. The second
transfer would therefore give the reverse strict inequality.

## The marked-word improvement

For the four pairs $(h,\delta)$, [Bonus](F5Lines/Bonus.lean) proves
$v(J(h,1))\ge h+2+\delta$. This gives $Y\ge L+(2+\delta)fz$ when
$L\le h fz$.

| $h$ | Positions per color | Blocks | $\delta$ |
| ---: | ---: | ---: | ---: |
| 8.15 | 7 | 68 | 0.000938289813 |
| 8.87 | 8 | 66 | 0.000930799580 |
| 8.25 | 7 | 69 | 0.000936668068 |
| 8.80 | 8 | 66 | 0.000931103971 |

1. [Positions](F5Lines/Positions.lean) selects the first nonblank
   sign in each of eleven colors. It also selects the next nonblank
   if it has the same sign and these are the only two copies of that
   sign in the color. In [Centers](F5Lines/Centers.lean), the ordinary
   letters $0,1,-1$ contribute $0,1,4$ to the rank $R$. The checksum
   is the sum of letters times their colors modulo $11$. Take eleven
   copies per word. For words of rank $2$ modulo $12$ with at least
   six selected sites, replace the copy indexed by the checksum by
   one marked copy per selected site.
   The mark changes $1$ to $-2$ or $-1$ to $2$. A plain word carries
   bit one exactly when $(R-2)\bmod 12$ is $8$ or $11$.
2. [Scan](F5Lines/Scan.lean) and [Reading](F5Lines/Reading.lean)
   reduce a nonconstant reading to at most five active columns.
   [Columns](F5Lines/Columns.lean) and [Exchange](F5Lines/Exchange.lean)
   check the possible columns and the consequences of equal checksums.
   [Search](F5Lines/Search.lean) matches a pair of columns to the other
   three by rank differences modulo 12. Bit sets record which differences
   are attainable by a pair. [Templates](F5Lines/Templates.lean)
   checks every sorted layout of the marks. A nonconstant reading
   with one, two or five marked rows must have exactly two. Both
   bit values then occur among the three plain rows.
3. [Parity](F5Lines/Parity.lean) combines blocks with exactly one marked
   block per word. If the five marks split between two blocks, the split
   must be $2+3$. By the bit test, both parities would occur among
   the three rows marked together. The checksum per block and final parity
   are independent coordinates, so their costs are 11 and 2 respectively.
4. [Masses](F5Lines/Masses.lean) counts plain and marked copies.
   [Counts](F5Lines/Counts.lean) first combines the words of a single
   color in 36 digits of 96 bits each, indexed by the rank modulo 12
   and the number of choices from 0 to 2. It moves those totals into
   wider digits and takes the eleventh power to combine all colors.
   In base $B=2^{960}$, digit $(23R+12N)\bmod 276$ determines the
   rank $R\bmod 12$ and the number of choices $N$, since $N\le22$.
   [Packed](F5Lines/Packed.lean) proves that no carries occur and
   that reducing modulo $B^{276}-1$ after each product preserves
   the cyclic coefficients.

## Exact numerical contradiction

[Certificate](F5Lines/Certificate.lean) contains the target, four
bonuses, three input ratios and the integer recurrence. It recomputes
the triples on the $10^{-70}$ grid. When $Y(z)\le U(z)r$ the verified
bonus gives $L\le D=U(z)r-(2+\delta)fz$. For $D>0$, scaling the three
weights of $H$ by $2/D$ and rounding down yields a triple of price
at most two. [Soundness](F5Lines/Soundness.lean) verifies these
inequalities after clearing denominators. [Stages](F5Lines/Stages.lean)
derives the first four price bounds under the proposed upper bound on
$\Theta(Z)$.

[Cycle](F5Lines/Cycle.lean) multiplies the three return inequalities.
The bit prices cancel, contradicting a strict integer product comparison.
Each possible failed return starts a branch of 81 triples. Its last
triple has price at most two but its first two weights already sum
to more than two. This proves the zero-sum bound. Comparing sixth
powers gives the displayed line bound.

## Sources and verification

The main source is *Five-term lines via a signed three-coordinate block*
in `data/constructions/2027-01-01-f5-lines` of the supplied
`recursion-web-codex-f5-5ap` worktree. Section 6 gives the full zero-sum
decimal used in Lean. The standalone verifier displays its first 30
decimal places.

As a cross-check, all 247 recomputed triples matched `certificate.json`.
The seed and both block orientations matched the generator, and the
144 single-color and 1,104 combined coefficients matched the standalone
verifier after scaling to common integer weights.
[formalization.yaml](formalization.yaml) records the source paths and
digests, theorem correspondence, authorship and automated checks.

The repository-relative [Palomar](https://palomar-registry.org/how-to-submit)
configuration path is `formalizations/f5-5ap/comparator.json`.

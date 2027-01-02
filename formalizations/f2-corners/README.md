# Corner-free sets over the binary field

Let $a(n)$ be the largest size of a subset of
$\mathbb F_2^n\times\mathbb F_2^n$ containing no three points
$(x,y),(x+d,y),(x,y+d)$ with $d\ne 0$. We prove in Lean 4 that

$$
\boxed{\displaystyle X=\lim_{n\to\infty}a(n)^{1/n}>3.53915.}
$$

In particular, **every sufficiently large** $n$ admits a corner-free set
with more than $3.53915^n$ points. All decimal bounds are exact rationals.

[Challenge](Challenge.lean) states the results using Mathlib's
`IsCornerFree` on pairs of functions from `Fin n` to `ZMod 2`.
[Solution](Solution.lean) proves them in namespace `F2Corners`.

| Theorem | Conclusion |
| --- | --- |
| `corners_bound` | The limit exists and exceeds $3.539106292015070537858564828217$. |
| `corners_record` | The limit exists and exceeds $3.53915$. |
| `large_corner_free_sets` | The bound on actual sets holds for all sufficiently large dimensions. |

The first number comes from the 30 December 2026 signal exchange
construction. A new six-token table gives the stronger inequality by
the underlying pair-marginal recursion alone. We prove the first bound
as a corollary. [Provenance](formalization.yaml) identifies the source
notes, ten-token starting table and verifier.

The search kept tokens 0 through 5 of each color, then added, removed
and exchanged rows while optimizing the weights. It used the source's
signed elimination test to screen the supports. Reversing those
eliminations produced integer prices on pairs. Lean verifies the final
prices directly, so the search need not be reproduced.

## The certificate

Draw a triple $V=(V_x,V_y,V_z)$ from the [weighted table](F2Corners/Data.lean).
Each row `xx_yy_zz_mmmmmmmm` gives three symbols and an integer
multiplicity. The 1,536 multiplicities sum to $10^8$. Each symbol
$v\in\lbrace 0,\ldots,95 \rbrace$ has color $\lfloor v/6\rfloor$ written in four
bits and token $v\bmod 6$. The colors $C_x,C_y,C_z$ satisfy
$C_x+C_y=C_z$ in $\mathbb F_2^4$. Write $b_j$ for the low bit of $C_j$.

We need the three **pair counts** to determine the full triple counts,
even when competitors may use triples outside the table. The
[separator](F2Corners/Separation.lean) assigns a price to each pair.
Every triple pays at least $3\cdot 2^{52}$, with equality on the given
rows. Preserving the pair counts preserves the total price, so only
triples attaining equality can occur. For each such triple a pair
of minimum level identifies its missing symbol once triples of lower
level have been removed. Subtraction recovers its count by induction. Here 1,528 triples
are identified at level zero and the remaining eight at level one.

The three tables `yzTable`, `xzTable` and `xyTable` hold one hexadecimal
numeral per first symbol. Each group of 18 hex digits packs
$(\text{price},\text{level},\text{missing symbol},\text{second symbol})$
in 54, 2, 8 and 8 bits respectively. Missing pairs cost more than the
threshold. The [decoder](F2Corners/Certificate.lean) and
[verification](F2Corners/Verification.lean) cover the whole $96^3$ cube,
including all 19,161 triples with three supported pairs.

## From the table to corner-free sets

For entropy $H$ in bits, write $V_{-j}$ for the pair complementary to
axis $j$. The [entropy bound](F2Corners/Entropy.lean) uses

$$
\begin{aligned}
\eta &= \sum_j \bigl(H(V)-H(V_{-j})\bigr), &
L &= H(V)-\eta,\cr
A &= \sum_j H(V_j)-\eta, &
D &= H(b_y)+H(C_z)-H(b_z).
\end{aligned}
$$

Under the color and uniqueness conditions above, $D>0$ and $A<3D$
give $X\ge 2^{L/D}$. Lean uses natural logarithms and multiplies all
entropies by the total multiplicity, leaving the comparison unchanged.

1. **Three axes.** For a point $(x,y)$ use the three coordinates
   $x,y,x+y$. A corner compares the first coordinate on roles 1 and 2,
   the second on 1 and 3, and the third on 2 and 3.
   [Growth](F2Corners/Growth.lean) proves that excluding all such
   triples except the diagonal gives a corner-free set. Products and
   Fekete's lemma give the limit.
2. **Words with prescribed counts.** Repeat the table many times and
   take all reorderings. [Types](F2Corners/Types.lean) counts these
   words by a multinomial coefficient, proves that projected words
   have equal numbers of completions and applies Stirling's formula.
3. **Selecting the strings.** On each axis assign two random indices
   to every symbol string. The first distinguishes rival completions
   of a fixed complementary pair. The two together distinguish strings
   of the same color. Fixing the first index costs $H(V)-H(V_{-j})$
   bits per position in the limit. [Sampling](F2Corners/Sampling.lean)
   proves the finite counts by averaging. [Axes](F2Corners/Axes.lean)
   uses uniqueness to assemble the three shared strings. The surviving
   words have rate at least $L$.
4. **Two stages.** A common binary matrix first compresses the low bits
   so that the $y$ string of low bits can be recovered. A second matrix
   enables recovery of the $z$ colors given their low bits. The
   [finite construction](F2Corners/Reduction.lean) uses $D$ physical
   bits per position in the limit, leaving $A-D$ bits of labels.
5. **Reusing labels.** Each physical coordinate can carry two old
   label bits as shifts. [Three rotations](F2Corners/Batch.lean) balance
   the three pairs. Since $A-D<2D$, the new labels fit. Iterating
   [the same finite step](F2Corners/Recycling.lean) in parallel copies
   makes the final cost of fixing labels negligible. In detail, if one
   step had positive excess log size over its length times $\log X$,
   iteration would make that excess per copy arbitrarily large. Fixing
   the last three labels bounds it by their total log cardinality per
   copy, a contradiction.

The [histogram proof](F2Corners/Histogram.lean) computes counts without
expanding $10^8$ positions. [Integer squaring](F2Corners/Log.lean)
bounds each binary logarithm within $2/2^{40}$. Lean checks
[ten entropy intervals](F2Corners/Marginals.lean) by kernel reduction
and proves [both strict inequalities](F2Corners.lean),
$3D-A>0$ and $L-D\log_2(3.53915)>0$.

## Verification

From the repository root, with Elan installed, run

```sh
cd formalizations/f2-corners
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
```

The [toolchain](lean-toolchain) and [dependencies](lake-manifest.json)
are pinned. Comparator uses Bubblewrap on Linux. The three `sorry`
warnings belong to the independent statement template. To check
the axioms of the solution, run

```sh
lake env lean --stdin <<'LEAN'
import Solution
#print axioms F2Corners.corners_bound
#print axioms F2Corners.corners_record
#print axioms F2Corners.large_corner_free_sets
LEAN
```

Each reports only `propext`, `Classical.choice` and `Quot.sound`.
All data needed by Lean are in the project. The optional command
`python3 check_certificate.py` reads the data from Lean and checks the
finite conditions independently using a logarithm series. It needs only
the Python standard library. In bits per position the independent check
gives $3D-A>1.50053\cdot10^{-7}$ and
$L-D\log_2(3.53915)>4.48594\cdot10^{-7}$.

For [Palomar](https://palomar-registry.org/how-to-submit), select
`formalizations/f2-corners` at the public commit containing the project.
The default paths select [comparator.json](comparator.json) and
[formalization.yaml](formalization.yaml).

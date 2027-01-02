# Four-term progression-free sets over the field of seven elements

Let $r_{7,4}(n)$ be the maximum size of a subset of $\mathbb F_7^n$
containing no progression $a,a+d,a+2d,a+3d$ with $d\ne0$. We prove

$$
\lim_{n\to\infty} r_{7,4}(n)^{1/n}
= \Theta(P_{7,4}) > 5.158206247714531362619060397353.
$$

The decimal $q$ is the exact rational $5158206247714531362619060397353/10^{30}$.
We also prove the intermediate bound $\Theta(P_{7,4})\ge\sqrt{26}$
and an exact lower bound given by a matrix equation.

[Challenge.lean](F7AP/Challenge.lean) defines the objects and states the
ten theorems using only Mathlib. [Solution.lean](F7AP/Solution.lean)
proves them. Use `import F7AP` to access the results. Write
$\theta=\Theta(P_{7,4})$ and $p(x)=\det(x^{238}I-A(x))$ for the
period matrix $A$ defined below.

| Theorem in `Shannon` | Conclusion |
| --- | --- |
| `f7_4ap_record` | $\theta>q$. |
| `f7_4ap_growth` | The ordinary limit above equals $\theta$. |
| `large_f7_4ap_free` | Every sufficiently large $n$ admits a set of size greater than $q^n$. |
| `f7_4ap_plane` | A scored plane alphabet gives $\theta\ge\sqrt{26}$. |
| `f7_4ap_powers` | Each entry of $A(\theta)^h$ is at most $\theta^{238h}$. |
| `f7_4ap_determinant` | $p(\theta)\ge0$ and both diagonal entries of $A(\theta)$ are below $\theta^{238}$. |
| `f7_4ap_radius` | The larger characteristic root equals Mathlib's complex spectral radius for positive inputs. |
| `f7_4ap_matrix` | $\rho(A(\theta))\le\theta^{238}$. |
| `f7_4ap_test` | $p(q)<0$ and both diagonal entries of $A(q)$ are below $q^{238}$. |
| `f7_4ap_exact` | The equation $r^{238}=\rho(A(r))$ has a unique positive solution, with $q<r\le\theta$. |

## From sets to prices

[Basic](F7AP/Basic.lean) fixes the four roles across all coordinates.
The scalar relation `P74` is $a+c=2b$ and $b+d=2c$ in `ZMod 7`.
The lemma `Seven.code_iff` identifies codes with injective indexed
families whose ranges are `FourAPFree`. Capacity is the supremum of
$|C|^{1/n}$ over codes $C$ of length $n>0$. Concatenating copies of a
code and filling leftover coordinates with zeros gives the limit.

In [Price](F7AP/Price.lean), an alphabet has price $v\ge0$ if for
each $0<t<1$ some $c>0$ gives codes of size at least $c(tv)^n$ for
every length $n$. Prices multiply under Cartesian products. Reading
each letter in $e$ field coordinates bounds its price by $\theta^e$.

[Layers](F7AP/Layers.lean) adds prices of blocks when the block labels
admit scores with a strict endpoint advantage on every weak progression
with differing labels. Fill the positions of each label independently
and group the resulting words by total score. In any progression within
a group, summing the score inequalities forces the four label words to
agree. The fillings then agree. The number of scores grows at most
linearly, so restricting to a largest group preserves the price.

## The two-state construction

[Plane](F7AP/Plane.lean) stores the four grids from `selector.py` in
row order $x+7y$. The value 99 means empty. The joint grid distinguishes
$V$ from $K$ by scores below 50. Lean checks the sizes $26,26,26,11$
of $R,L,V,K$ and tests the required progressions by reconstructing
their endpoints from the two middle points. The score on $R$ alone
gives the plane bound.

[Markers](F7AP/Markers.lean) builds two suffix sets $X,Y$ from right
to left. The invariant `Apart X Y X` excludes either middle from $Y$
when both endpoints lie in $X$. With $Z=\lbrace 0 \rbrace$, the short rule replaces
the pair by $(ZY\cup RX,LY)$, where juxtaposition denotes products.
For mark positions the ambient alphabet is $R\cup L\cup Z$.

A single mark in $s$ slots gives the union of
$R^i Z L^{s-1-i}$ over $0\le i<s$, with price $s\thinspace 26^{s-1}$.
`Row.cat` and `Row.catRev` prove the forward and reverse orders by
induction. [Rules](F7AP/Rules.lean) combines two groups of 18 slots.
The first row has a free leading plane, 36 single marks and $18^2$
double marks. For a double mark the second group runs backwards.
The other row reverses the change of alphabet and uses $V$ or $K$
in the leading plane. Here the 36 ordinary marks and the 11 special
points of $K$ give the coefficient $47$ for successor 1.
Separation ensures that two $V$ endpoints force
both middles into $V$, exactly the restriction needed by the joint score.
The induction works for arbitrary positive group lengths and replaces
the certificate's finite check at four slots per group.

## The matrix and the strict inequality

Write $u=x^2/26$. The short and long rules act on the column of suffix
prices at $x=\theta$ by the matrices

$$
T=\begin{pmatrix}26&1\cr 0&26\end{pmatrix}, \qquad
D(x)=26^{36}\begin{pmatrix}36u&324u/26\cr 26&47\end{pmatrix}.
$$

[Period](F7AP/Period.lean) proves the formula for `f7Block` and
composes three blocks into `f7Period`,

$$
A_j(x)=T^jD(x)=26^{36+j}
\begin{pmatrix}36u+j&(324u+47j)/26\cr 26&47\end{pmatrix},
\qquad A(x)=A_2(x)A_3(x)^2.
$$

Eight short rules and three long rules use $8\cdot2+3\cdot74=238$
coordinates. Starting with one singleton and one empty suffix selects
either column of $A(\theta)^h$, which gives the entrywise power bound.

For $`A(x)=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)`$
write $z=x^{238}$. [Determinant](F7AP/Determinant.lean) uses the power
bound at $x=\theta$ to rule out a positive column $w$ with $A(x)w>zw$
in both entries. This gives $a,d<z$ and $(z-a)(z-d)\ge bc$. Indeed,
a negative determinant would allow $w=(1,t)^{\mathsf T}$ with
$(z-a)/b<t<c/(z-d)$. Lean checks the opposite determinant sign at $q$
by exact arithmetic.

[Growth](F7AP/Growth.lean) proves $A(tx)\le t^6 A(x)<t^{238} A(x)$
entrywise for $x>0$ and $t>1$. Thus the determinant bound together
with the diagonal bounds at $\theta$ gives a strictly positive
determinant at every larger input. This proves $q<\theta$ without
eigenvalues. Continuity and the same comparison give existence and
uniqueness of the positive crossing. [Spectrum](F7AP/Spectrum.lean)
identifies the explicit root formula with `spectralRadius ℂ`.

## Reproducing the checks

With Elan installed, run these commands from the repository root.
The Mathlib cache step is optional if already cached. The Linux
comparator uses Bubblewrap for sandboxing.

```sh
cd formalizations/f7-4ap
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
lake comparator --paranoid
```

The default build imports the solution alone. The comparator builds
the challenge separately, with ten intentional `sorry` warnings for
its theorem statements. [comparator.json](comparator.json) permits
only `propext`, `Classical.choice` and `Quot.sound`. All definitions
are complete. The finite checks use `decide +kernel` and the numerical
test uses `norm_num`. The proof needs no Python or external data files.

The Palomar project directory is `formalizations/f7-4ap`.
[formalization.yaml](formalization.yaml) records the source paths,
SHA-256 digests and theorem correspondence. [lake-manifest.json](lake-manifest.json)
pins Mathlib and its dependencies.

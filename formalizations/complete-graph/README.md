# Shannon capacity of complete 3-uniform hypergraphs

Let $k_n=\Theta(K_n^{(3)})$. In a set of words over $n$ letters, every
three distinct words must have a coordinate with **exactly two equal
letters**. Let $\alpha_d(n)$ be the largest size of such a set in length
$d$. Then $k_n=\sup_{d\ge1}\alpha_d(n)^{1/d}$.

Import [`CompleteGraph`](CompleteGraph.lean) to use the proofs. All
theorem names below belong to `Shannon.Complete`. For a self-contained
statement see the [Palomar challenge](CompleteGraph/Challenge.lean).
The [certificate guide](Certificate.md) explains the constructions and
the arithmetic behind the bounds.

## Results

The uniform three-petal sunflower constant satisfies

$$
\boxed{\displaystyle
 c_3=\lim_{r\to\infty}M_3(r)^{1/r}=\sup_{n\ge1}k_n
     =\lim_{n\to\infty}k_n
     =\lim_{\substack{n\to\infty\\d\to\infty}}\alpha_d(n)^{1/d}.}
$$

Here $M_3(r)$ is the maximum size of a family of distinct $r$-sets on
any finite ground set with no three distinct members having equal pairwise
intersections. The joint limit allows the two parameters to grow at
different speeds. These equalities hold **unconditionally in the extended
reals**. Given any uniform exponential bound,
[`real_supremum`](CompleteGraph/FiniteBase.lean) proves the equality
of the real supremum and both capacity limits, and
[`real_limits`](CompleteGraph/RealLimit.lean) gives the real limit for
the set families. The existence of such a bound is a separate theorem.

For every $n\ge2$ we prove $k_n+1/c_3^{n-2}\le c_3$. For every $n\ge1$
we have $k_n<k_{n+1}$ and $k_n<c_3$. The first capacities are $k_1=1$,
$k_2=2$ and $k_3=\Theta(C_3)$, the cap-set capacity. The
[ternary bound](CompleteGraph/Ternary.lean) gives
$k_3^3\le(5589+891\sqrt{33})/512$, so $k_3<2.755104613023633001$.

All the following intervals are **strict**. Finite decimals in the Lean
statements denote exact rational numbers.

| $n$ | Lower endpoint | Upper endpoint | Theorem |
|---:|---:|---:|---|
| 4 | 2.441271042380505 | 3.494075659390222 | [`interval_4`](CompleteGraph/Selected.lean) |
| 5 | 2.547825616157385 | 4.155876207173069 | [`interval_5`](CompleteGraph/Selected.lean) |
| 20 | 3.006669665081089 | 8.812886447705 | [`interval_20`](CompleteGraph/Selected.lean) |
| 512 | 3.160826547546577 | 27.772963507589735 | [`interval_512`](CompleteGraph/Selected.lean) |

[**bounds.csv**](bounds.csv) gives all 509 rows for $4\le n\le512$.
[`precise_interval`](CompleteGraph/PreciseTable.lean) proves both
inequalities at scale $10^{15}$. Its upper bound continues for every
$n>512$, and its lower bound then stays at the last row. The analytic
estimates below give increasing lower bounds beyond the table. In
particular $k_n>3$ for every $n\ge20$. Whether $k_{19}>3$ remains
undecided by these estimates.

[`interval_table`](CompleteGraph/Intervals.lean) retains the original
nine-place lower bounds. Its lower column `lowerDigits` uses a scale
of $10^9$. [`precise_improves`](CompleteGraph/PreciseTable.lean) proves
that `preciseDigits` improves all 509 lower endpoints. Both interval
theorems use the same `upperDigits`.

For $p=\log_2 3$ and $n\ge4$, [`bounds_refined`](CompleteGraph/Results.lean)
gives

$$
\begin{aligned}
 k_n &> \sqrt{10}\exp\!\left[-9.36\left(n+3+\tfrac98\log(n+6)\right)^{-p}\right],\\
 k_n &< (41.9847\,n-0.1)^{1/3},\\
 k_n &\le 1+2\sqrt{n-2}.
\end{aligned}
$$

[`lower_envelope_tendsto`](CompleteGraph/Asymptotics.lean) proves that
the lower expression tends to $\sqrt{10}$. The precise value of $c_3$
is left open. [`k_isBigO`](CompleteGraph/Asymptotics.lean) states
$k_n=O(n^{1/3})$ directly.

Unmarked logarithms are natural. The square-root bound starts at
$n=3$. For smaller alphabets one can also use
$k_n^3\le42.106768139(n-2.4691662611)$. For large $n$ the
[explicit logarithmic upper bound](CompleteGraph/Explicit/Log.lean)
has limiting coefficient $41.852738837631$. More precise lower
estimates start at [8](CompleteGraph/Curve.lean) and
[512](CompleteGraph/Progress/Tail.lean) letters.

## Build and verify

From the repository root, with Elan installed, run

```sh
cd formalizations/complete-graph
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake comparator
lake env lean Audit.lean
```

The [toolchain](lean-toolchain) specifies Lean `v4.35.0-rc3`.
The [manifest](lake-manifest.json) pins the
[Shannon library and the Solstice construction](https://github.com/enaslund/shannon-capacity-of-hypergraphs/tree/1e7bc01807d43ca7062c0b134398aefc1b3e1aaf/formalizations/2026-12-30-capset-sunflower-bound)
and the matching Mathlib revision. On Linux the sandboxed comparator
uses Bubblewrap with user namespaces or a suitable setuid installation.

Allow several hours for the large integer certificates. On a shared
Linux machine with `LEAN_NUM_THREADS=2` and Mathlib cached, rebuilding
the Shannon dependency and this project took about 1 hour 45 minutes.
The comparator then needs to replay the proofs in Lean's kernel.
That step took about 2 hours 30 minutes in a separate local run.

### Palomar

The project directory is `formalizations/complete-graph`. The
[configuration](comparator.json) selects 97 theorems. The
[metadata](formalization.yaml) describes the mathematical sources,
automated work, scope and verification.

* [`CompleteGraph.Challenge`](CompleteGraph/Challenge.lean) imports
  only Mathlib. It defines the relations, finite extrema, capacities
  and sunflower constant independently. Its `sorry` placeholders mark
  the questions given to the comparator.
* [`CompleteGraph.Solution`](CompleteGraph/Solution.lean) supplies the
  proofs without importing the challenge. The module prefix avoids
  collisions with `Challenge` and `Solution` in the pinned dependency.
* `lake comparator` compares the theorem statements and the definitions
  they use, checks the axiom list and replays the solution in the Lean
  kernel. No definition holes are declared. The only permitted axioms
  are `propext`, `Classical.choice` and `Quot.sound`.
* The comparison includes explicit intervals for all 33 alphabet sizes
  $n\ge4$ in the research guide, covering 4 through 26 and also 30, 32,
  40, 48, 50, 64, 100, 128, 256 and 512. Use the audit and table scripts
  below for the general interval theorem and the remaining rows. The
  challenge does not import a table generator or proof data.

### Using the library

For a shorter build after `lake exe cache get`, these targets give the
identification with $c_3$, the main upper bounds, and the two basic
lower-bound constructions. They avoid the large numerical certificates
for the four- and five-letter lower bounds.

```sh
lake build CompleteGraph.RealLimit CompleteGraph.JointLimit \
  CompleteGraph.FiniteBase CompleteGraph.Inversion CompleteGraph.Cube CompleteGraph.Explicit \
  CompleteGraph.WeightedCube CompleteGraph.Limit \
  CompleteGraph.Design CompleteGraph.Return
```

After the full build, the following examples work in a Lean file in
the project directory.

```lean
module

import CompleteGraph

open Shannon.Complete

#check k_eq_sup_alpha
#check c₃_eq
#check limits
#check sunflower_iff_capacities
#check real_supremum
#check gap_extended
#check bounds_refined
#check lower_envelope_tendsto
#check k_isBigO
#check precise_interval
#check alpha_precise_intervals

example : 2.441271042380505 < k 4 ∧ k 4 < 3.494075659390222 := interval_4
example : 2.547825615 < k 5 := five
example : 3 < k 42 := above_three (by decide)
example {n : ℕ} (hn : 4 ≤ n) :
    k n ^ 3 < 41.9847 * (n : ℝ) - 0.1 := cube_uniform hn

open Filter in
example {b : ℝ} (hb : 0 ≤ b) (h : SunflowerBound b) :
    (⨆ n : ℕ, k (n + 1)) = c₃.toReal ∧ Tendsto k atTop (nhds c₃.toReal) := by
  obtain ⟨c, hc, hs, _, ht, _⟩ := real_supremum hb h
  rw [hc, EReal.toReal_coe]
  exact ⟨hs, ht⟩

-- To read a row, remove the decimal points and keep all 15 places.
set_option maxRecDepth 10000 in
example : 3.144825293563111 < k 100 ∧ k 100 < 16.010563646460989 := by
  have h := precise_interval (by decide : 4 ≤ 100)
  rw [show preciseDigits 100 = 3144825293563111 by decide +kernel,
      show upperDigits 100 = 16010563646460989 by decide +kernel] at h
  norm_num at h ⊢
  exact h
```

### Further checks

[Audit.lean](Audit.lean) prints the axiom dependencies of 253 selected
results. It also examines every declaration of every local module in the
solution, including private and generated declarations, and rejects
any axiom outside the same three. Lean checks the numerical proofs by
kernel reduction. No external search or floating-point calculation is
needed for `lake build`.

```sh
./scripts/check_tables.sh
./scripts/check_proofs.sh
```

The first script runs the Python generators in a temporary copy and
compares the Lean sources and the CSV printed by Lean byte for byte.
It [checks](scripts/check_intervals.py) that the challenge intervals
agree with the CSV and the comparator targets are audited. It uses
only the Python 3 standard library. The second exports the audit's
selected results with all their proof dependencies and runs
`lake check --from-export`. This larger replay is optional.

## The sunflower constant

In [Basic](CompleteGraph/Basic.lean), `K n` is the relation of three
equal or three pairwise different letters. [FiniteWords](CompleteGraph/FiniteWords.lean)
proves `independent_iff` and `alpha_greatest`, which recover the
finite-set description at the top of the page.
[`k_eq_sup_alpha`](CompleteGraph/Extremal.lean) and `alpha_limit` give
both the supremum and the ordinary limit of the roots. For $n\ge2$,
[`alpha_one`](CompleteGraph/Extremal.lean) and
[`alpha_two`](CompleteGraph/LengthTwo.lean) give $\alpha_1(n)=2$ and
$\alpha_2(n)=4$. For the binary alphabet `alpha_binary` gives
$\alpha_d(2)=2^d$. At three letters
`K_three` identifies the capset relation. The cap-set lower-bound problem
is treated in the [separate project](../capset-sunflower/README.md).

[UniformMaximum](CompleteGraph/UniformMaximum.lean) proves
$M_3(r)\le 2^r r!$ and attainment for each $r$. We define
$c_3=\sup_{r\ge1}M_3(r)^{1/r}$ using the extended reals. This keeps the
identification of the rates independent of the separate problem of
proving a finite bound uniform in $r$. In particular, no numerical value
of $c_3$ is assumed.

[`sunflower_iff_capacities`](CompleteGraph/FiniteBase.lean) works with the
standard finite-set formulation, even on an infinite ground type. For
$b\ge0$, the following two assertions are equivalent.

* Every finite collection of more than $b^r$ distinct $r$-sets contains
  three members whose pairwise intersections are equal.
* $k_n\le b$ for every positive alphabet size $n$.

The same $b$ works in both directions. `SunflowerBound.of_nat` accepts
the natural-base inequality at three petals in the form used by the
[fixed-base sunflower theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/Sunflower/FixedBase.lean).
The project proves the transfer without importing that theorem.

Write $O_n$ for the relation of constant triples and triples with a unique
maximum, and $o_n=\Theta(O_n)$. Let $S_2$ be the binary relation whose
weak triples have zero, one or three ones. Write $F(t)=\Theta(S_2;t,1)$,
with weight $t$ on zero. [Direct](CompleteGraph/Direct.lean) identifies
weighted capacity with the supremum of roots of code masses.

| Theorems | Content |
|---|---|
| [`c₃_eq`, `tendsto_k`](CompleteGraph/Constant.lean), [`c₃_eq_ordered`, `tendsto_o`](CompleteGraph/Ordered.lean) | Both sequences have supremum and limit $c_3$. |
| [`c₃_eq_uniform`, `limits`](CompleteGraph/UniformLimit.lean) | The roots of the extremal function $M_3$ also converge to $c_3$. |
| [`c₃_eq_fixed`, `binary_threshold`](CompleteGraph/Threshold.lean) | For $t\ge0$, $F(t)=t$ exactly when $c_3\le t$. The infimum of real fixed points is $c_3$, with empty infimum $+\infty$. |
| [`real_limits`](CompleteGraph/RealLimit.lean) | Given any nonnegative $B$ with $M_3(r)\le B^r$ for all $r\ge1$, all three real limits exist and equal the least fixed point. |
| [`gap_extended`, `gap_of_bound`](CompleteGraph/Threshold.lean), [`k_strict`](CompleteGraph/Gap.lean) | The finite gap holds at the optimum and with any such $B$ in place of $c_3$. |
| [`family_code`](CompleteGraph/Blocks.lean), [`family_bound_ordered`](CompleteGraph/Families.lean) | An $r$-uniform family of $M$ sets on $D$ points gives $k_n\ge o_n\ge M^{(1-(1-r/D)^{n-1})/r}$. |
| [`alpha_limit`](CompleteGraph/FiniteWords.lean), [`joint_limit`, `diagonal_limit`, `maximum_limit`](CompleteGraph/JointLimit.lean) | Fixed alphabet gives $k_n$. Simultaneous growth, the diagonal and optimization over all alphabets give $c_3$. |
| [`sqrt_ten_le_c₃`](CompleteGraph/Families.lean), [`gap_dichotomy`](CompleteGraph/Phase.lean) | $c_3\ge\sqrt{10}$. If equality holds, both logarithmic gaps are $o(n^{-p})$ or both have order $n^{-p}$. If $c_3>\sqrt{10}$, both capacities eventually exceed $\sqrt{10}$. |

## Lower bounds

| Theorems | Content |
|---|---|
| [`four_closed`, `four_unit`](CompleteGraph/Four.lean), [`five_unit`](CompleteGraph/Five.lean) | The unit-weight input gives $k_4>2.44100265$ and $k_5>2.541474428678$. |
| [`Tilt.verified`](CompleteGraph/Tilt/Certificate.lean), [`four_tilt`, `five_tilt`](CompleteGraph/Small.lean) | Tilting the unit-weight certificate gives $k_4>2.441251209$ and $k_5>2.547802963$. |
| [`feedback_return`, `four`, `binary_five`, `five`](CompleteGraph/Feedback.lean) | The first two-weight estimate gives $k_4>2.441271042$ and $k_5>2.547825615$. |
| [`feedback_return_refined`, `four_refined`, `five_refined`](CompleteGraph/Feedback.lean) | The revised cut gives $F(1.1071233555974)>1.649559634484861$. The same thirteen words and the five-letter supporting line give the refined endpoints. |
| [`geometric`, `sunflower_of_four`](CompleteGraph/Solution.lean) | For $q=\Theta(S_2)-1$, $k_n\ge\sum_{i=0}^{n-3}q^i+2q^{n-2}$ for $n\ge2$. In particular $k_4\ge 1+q+2q^2$. |
| [`six_step`, `k_step`](CompleteGraph/Design.lean) | $10t^3F(t^3/10)\le F(t)^6$, with $F(k_n)\le k_{n+1}$. |
| [`lower_9618`, `lower_general`, `lower_shifted`](CompleteGraph/General.lean) | The original coefficient $9.618$ and the improvement to $9.6065$ via a uniform estimate for the gain. |
| [`lower_curve`, `lower_from_four`, `lower_from_seven`, `lower_from_eight`](CompleteGraph/Curve.lean) | $k_n>\sqrt{10}\exp(-9.36(n+s)^{-p})$ for $(n_{\min},s)=(1,2),(4,5.6),(7,6),(8,6.1)$. |
| [`lower_all_log`, `lower_log`, `lower_log_ordered`](CompleteGraph/Curve.lean), [`lower_log_tail`](CompleteGraph/Progress/Tail.lean) | The discrete increase in each step gives the logarithmic improvement in the display above and the stronger continuations below. |
| [`lower_curve_ordered`, `lower_ordered_two`, `lower_ordered_nine`](CompleteGraph/Curve.lean) | The same estimate for $o_n$ with $(n_{\min},s)=(1,2),(2,3),(9,4)$. |
| [`lower_restart`](CompleteGraph/Restart.lean), [`lower_tail`](CompleteGraph/Records.lean) | A continuation from any strict lower bound below $\sqrt{10}$ and an explicit continuation from 512 letters. |
| [`alpha_precise_intervals`](CompleteGraph/Selected.lean), [`alpha_above_three`](CompleteGraph/AlphaBounds.lean) | One sufficiently large length threshold works for every refined table entry. Another gives $\alpha_d(n)>3^d$ simultaneously for every $n\ge20$. |
| [`projective`](CompleteGraph/Projective.lean) | The sign lift yields $2k_4\le k_3^2$. |

To state the stronger continuations, write

$$
 T_{m,s}(n)=n+s+\tfrac98\log\!\left(\frac{n+s+9/8}{m+s+9/8}\right).
$$

For $(m,s)=(8,6.1)$ or $(512,10.9)$ and every $n\ge m$,

$$
 k_n>\sqrt{10}\exp\!\left[-9.36\,T_{m,s}(n)^{-p}\right].
$$

For $o_n$ the same conclusion holds with $(m,s)=(10,4.1)$. The
[proof](Certificate.md#the-extra-gain-at-integer-steps) keeps track of
the improvement over a continuous interpolation at each integer step.

For the separate continuation from an arbitrary seed put $\delta=1/p$ and
$D=\log(\sqrt{10}/b)$. Whenever $0<b<\min(k_m,\sqrt{10})$ and $n\ge m\ge1$,

$$
 k_n>\sqrt{10}\exp\!\left[-\left(D^{-\delta}
       +0.38027\delta(n-m)\right)^{-p}\right].
$$

At $m=512$ one may take $D=0.000459$ as an upper bound on the
logarithmic deficit. The continuation and the $9.36$ estimate are
separate lower bounds.

## Upper bounds

[`square_root`](CompleteGraph/Inversion.lean) proves
$k_n\le 1+2\sqrt{n-2}$ for $n\ge3$.
[`cube_root`](CompleteGraph/Cube.lean) and
[`cube_upper`](CompleteGraph/Consequences.lean) prove the reported
estimate in cubic and cube-root form,

$$
 k_n < (42.10676814\,n-103.96861125)^{1/3}
 \qquad(n\ge4).
$$

[`cube_refined`](CompleteGraph/Precision.lean) keeps the more precise
coefficients before rounding. The following further bounds hold for every $n\ge4$.
Each row of [Explicit](CompleteGraph/Explicit.lean) proves
$k_n^3<L n-I$.

| Theorem | $L$ | $I$ |
|---|---:|---:|
| `cube_transition` | 42.05 | 100.8 |
| `cube_intermediate` | 42.025 | 94.4 |
| `cube_42` | 42 | 67.3 |
| `cube_4199` | 41.99 | 33.1 |
| `cube_41985` | 41.985 | 2.4 |
| `cube_uniform` | 41.9847 | 0.1 |

[`cube_log`](CompleteGraph/Explicit/Log.lean) gives a further estimate
for $m=n-2.4999$,

$$
 k_n^3<m\left(41.852738837631+
      \frac{1.518773872}{\log m-0.327708}\right).
$$

The same file gives `cube_cutoff`, an explicit threshold for any
larger coefficient, and `cube_middle`, a second choice of parameters.
[`cube_construction`](CompleteGraph/Limit.lean) gives the original
construction with $k_n^3\le n f_n$ and $\lim f_n<41.85273884$.

[`alpha_bounds`](CompleteGraph/AlphaBounds.lean) and
[`alpha_uniform`, `alpha_log`, `alpha_refined`](CompleteGraph/Results.lean)
give the corresponding finite-length bounds. In particular,
$\alpha_d(n)^3<(41.9847\,n-0.1)^d$ for $d\ge1$ and $n\ge4$.

For $n\ge4$, $a\ge1$ and $0<s<1$, [`clifford`](CompleteGraph/Arms/Capacity.lean)
gives

$$
 k_n\le \left(1+(n-1)a^{-(1-s)/s}\right)^s
             \left(n-4+2a+2/a\right)^{1-s}.
$$

[Clifford](CompleteGraph/Clifford.lean) specializes this to $4\le n\le9$.
[FiniteColumns](CompleteGraph/FiniteColumns.lean) proves the entries
for $10\le n\le25$. For $n\ge26$, `upperDigits` minimizes the rounded
bounds from `cube_refined` and [seven logarithmic estimates](CompleteGraph/Explicit/Candidates.lean).
It remains valid for $n>512$ as well.

### Weights

[`square_root_mass`, `cube_root_mass` and `ordered_mass`](CompleteGraph/Solution.lean)
state these bounds directly using the supremum of roots of code masses.
They are also included in the independent challenge.

Let $0\le w_1\le\cdots\le w_n$ and $K(w)=\Theta(K_n^{(3)};w)$.
The index $1$ here corresponds to index $0$ in Lean.

* [`square_root_weighted`](CompleteGraph/Inversion.lean) gives
  $K(w)\le w_n+2\sqrt{\sum_i w_i^2-w_1^2-w_2^2}$ for $n\ge3$.
* [`cube_root_weighted`](CompleteGraph/WeightedCube.lean) gives, for
  $n\ge4$ and $w_n>0$,

$$
 K(w)^3 < 42.10676814\left(\sum_i w_i^3-w_1^3
                 -0.808176w_2^3-0.409142w_3^3\right).
$$

* [`cube_root_cuts`](CompleteGraph/Cuts.lean) keeps the full correction
  for each possible initial segment, including the all-zero input.
  The unweighted estimate used in the table is proved directly.
* [`ordered_comparison`](CompleteGraph/OrderWeights.lean) holds for any
  nonnegative vector, without a sorting hypothesis. For any two
  permutations $\sigma,\tau$ and $n\ge1$,

$$
 \Theta(O_n;w_\sigma)\le K(w)
    \le (1+1/n)^n\Theta(O_n;w_\tau).
$$

## Reading the sources

The constructions and upper-bound inputs come from
[`enaslund/lower-bounds-shannon-capacity` at `f4d13055`](https://github.com/enaslund/lower-bounds-shannon-capacity/tree/f4d13055e7aa335bf7c831956a20be5887f45255).
See the [source map](Certificate.md#source-map) for individual witnesses
and the scope of later inputs. The additional comparisons, the
72-piece interpolation and the seven explicit logarithmic upper bounds
are checked from their inequalities. No optimality of the constructions
or of the numerical endpoints is asserted.

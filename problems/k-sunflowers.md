# k-Sunflowers ($\mathrm{SF}_k$)

[All problems](../CONTENTS.md) · [Lean statements (lower)](../formalizations/ksunflower-lower/Petals/Challenge.lean) · [Proof guide](../formalizations/ksunflower-lower/README.md) · [3-Sunflowers](3-sunflowers.md) · [4-Sunflowers](4-sunflowers.md) · [Open problems](../OPEN_PROBLEMS.md#conjecture-13-asymptotics-of-k-sunflowers)

## Problem

For an integer $k \ge 3$, the **Erdős–Szemerédi $k$-sunflower problem** asks for the maximum size $f_k(n)$ of a family $\mathcal{F}$ of subsets of $\lbrace 1, \dots, n \rbrace$ containing no **$k$-sunflower** ($\Delta$-system with $k$ petals): $k$ distinct sets $A_1, \dots, A_k \in \mathcal{F}$ with equal pairwise intersections $A_i \cap A_j = C$ for all $i \ne j$.

As a symmetric **capacity $k$-graph** $`\mathrm{SF}_k = (\{0, 1\}, \mathrm{Sym}(1, 0, \dots, 0))`$ on $\lbrace 0, 1 \rbrace$, the edges are the $k$-tuples of sum $1$ (so the reflexive closure $`E^\bullet(\mathrm{SF}_k) = E(\mathrm{SF}_k) \cup \Delta_{\{0, 1\}}`$ consists of all binary $k$-tuples having $0$, $1$, or $k$ ones). In the strong power $`\mathrm{SF}_k^{\boxtimes n}`$, non-diagonal edges with distinct words forbid $k$-sunflowers and partially repeated edges forbid containments. Because slicing a $k$-sunflower-free family by Hamming weight loses at most a factor of $n + 1$, [`Shannon.sf_growth`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L86-L87) proves that

$$
\Theta(\mathrm{SF}_k) = \lim_{n \to \infty} f_k(n)^{1/n} \qquad (k \ge 2),
$$

and [`Shannon.sf_three`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L83) identifies the $k = 3$ case with [3-sunflowers](3-sunflowers.md) ($`\Theta(\mathrm{SF_3}) = \Theta(S_2)`$).

We also study the **fractional $k$-sunflower capacity** $\Theta^{\mathrm{frac}}(\mathrm{SF}_k) = S^{\mathrm{frac}}_k(1, 1)$, where a fractional code forbids any nonconstant finite collection of words with positive real masses summing to $k$ such that every coordinate either is all ones or has total mass of ones at most $1$; more generally, $S^{\mathrm{frac}}_k(u, v)$ weights each $0$ by $u$ and each $1$ by $v$.

## Current bounds

| Direction | Scope | Bound | Evidence | Source |
|---|---|---:|---|---|
| Lower | All $k \ge 1$ | $\ge 2 - \frac{1}{k} - \frac{1000}{k^{3/2}}$ | Lean 4 | [`Shannon.sf_lower`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L109-L110), [`Shannon.sf_fractional_lower`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L105-L106) |
| Lower (asymptotic) | $k \to \infty$ | $\limsup_{k \to \infty} k(2 - \Theta(\mathrm{SF}_k)) \le 1$ | Lean 4 | [`Shannon.sf_limsup`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L117-L118) (exact limit $= 1$ for $\Theta^{\mathrm{frac}}$: [`Shannon.sf_fractional_limit`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L113-L114)) |
| Lower | $k = 3$ | `> 1.58629136` | Lean 4 | [3-sunflowers.md](3-sunflowers.md) + [`Shannon.sf_three`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L83) |
| Lower | $k = 4$ | `> 1.65372` | Lean 4 | [4-sunflowers.md](4-sunflowers.md), [`Shannon.sf4_marked`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L121) (beats `1.653683187194`, [`Shannon.sf4_lower`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L124)) |
| Lower | $k = 5$ | `> 1.72643` | Lean 4 | [`Shannon.sf5_periodic`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L127) (beats `1.726421969008`, [`Shannon.sf5_lower`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L130)) |
| Upper (fractional) | All $k \ge 1$ | $S^{\mathrm{frac}}_k(u, v) \le \max\lbrace u, u + v - u/k \rbrace$ | Lean 4 | [`Shannon.sf_fractional_upper`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L98-L99) (in particular $\Theta^{\mathrm{frac}}(\mathrm{SF}_k) \le 2 - 1/k$) |
| Upper | All $k \ge 3$ | $\le B_k < 2$ ($B_4 \approx 1.93060$, $B_5 \approx 1.95970$) | Literature | Bucić–He–Lee (2026); Costa–Della Fiore (2026), [`arXiv:2612.41326`](https://arxiv.org/abs/2612.41326) |

### Key formulas

For every integer $k \ge 1$ and nonnegative weights $u, v \ge 0$, [Petals/Challenge.lean](../formalizations/ksunflower-lower/Petals/Challenge.lean#L90-L118) proves the general lower and fractional upper bounds

$$
2 - \frac{1}{k} - \frac{1000}{k^{3/2}} \le \Theta^{\mathrm{frac}}(\mathrm{SF}_k) \le \Theta(\mathrm{SF}_k), \qquad S^{\mathrm{frac}}_k(u, v) \le \max\lbrace u,\thinspace u + v - u/k \rbrace,
$$

yielding the sharp leading deficit for fractional codes and the corresponding asymptotic lower bound for ordinary $k$-sunflowers:

$$
\lim_{k \to \infty} k\bigl(2 - \Theta^{\mathrm{frac}}(\mathrm{SF}_k)\bigr) = 1, \qquad \limsup_{k \to \infty} k\bigl(2 - \Theta(\mathrm{SF}_k)\bigr) \le 1.
$$

An elementary prefix-weight construction already gives $\Theta^{\mathrm{frac}}(\mathrm{SF}_k) \ge 2 - 2/k$ ([`sf_geometric`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L102)). For small $k$, the explicit finite witnesses in [`sf4_marked`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L121) and [`sf5_periodic`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L127) establish

$$
\Theta(\mathrm{SF}_4)^{40} \ge R^4 + 108 R^2 > 1.65372^{40} \quad (R = 152.8), \qquad \Theta(\mathrm{SF}_5)^{45} \ge 46\thinspace 960\thinspace 000\thinspace 000 > 1.72643^{45}.
$$

On the upper side, Costa–Della Fiore (2026) prove for every $k \ge 3$ that

$$
\Theta(\mathrm{SF}_k) \le B_k = 1 + \left(1 - \frac{2(1 - 2/k)^{k/2}}{k - 2}\right)^{1/k} = 2 - \frac{2}{e k^2} + O\left(\frac{1}{k^3}\right),
$$

with $B_3 \approx 1.85045$, $B_4 = 1 + (3/4)^{1/4} \approx 1.93060$, and $B_5 \approx 1.95970$. Bridging the gap between the $1/k$ lower-bound deficit and the $2/(e k^2)$ upper-bound deficit is [Conjecture 1.3](../OPEN_PROBLEMS.md#conjecture-13-asymptotics-of-k-sunflowers).

### How the bounds are proved

All 14 lower-bound and fractional theorems are formalized in [formalizations/ksunflower-lower/](../formalizations/ksunflower-lower/README.md) (built over Mathlib and the pinned admissible-code bound from [2026-12-28-capset-sunflower-bound](../formalizations/2026-12-28-capset-sunflower-bound/)):

1. **Fractional Kraft upper bound (`sf_fractional_weight`, `sf_fractional_upper`):** Induction proves the Kraft-type inequality $\sum_{x \in A} k^{-|x|} \le 1$ for every fractional $k$-sunflower-free code $A$. Expanding $v \le u/k + \max(0, v - u/k)$ at each $1$-coordinate and summing over subsets of sites bounds the total weight of $A$ by $\max\lbrace u, u + v - u/k \rbrace^n$, giving $\Theta^{\mathrm{frac}}(\mathrm{SF}_k) \le 2 - 1/k$.
2. **Prefix-weight and block-rank lower bounds (`sf_geometric`, `sf_fractional_lower`, `sf_lower`, `sf_fractional_limit`, `sf_limsup`):** Assigning decreasing site weights $b^j$ with $b = 1 - 1/k$ and slicing by rank intervals of length $b^n$ immediately produces fractional codes of rate $2 - 2/k$. For $k \ge 10^6$, grouping sites into blocks of length $m = 2\lfloor k/4 \rfloor$ with discount $b = 1 - 1/(2k)$ and propagating a quadratically corrected rank $F_z(r)$ under a capped separation invariant cuts the leading deficit in half to $2 - 1/k - 1000/k^{3/2}$, matching the fractional upper bound to first order.
3. **Four-petal signed layers and marks (`sf4_marked`, `sf4_lower`):** On 10 sites, taking all 45 zero-masks of size 2 as a center and two disjoint families of 116 zero-masks of size 5 as signed arms projects every regular position onto the admissible capacity 3-graph $A_2$. Applying the Lean 4 bound on $\Theta(A_2)$ yields rate $R = 152.8$ per 10-site block; grouping 4 blocks (40 sites) and adjoining 108 marked pairs (a size-8 zero-mask paired with a singleton) forces any nonconstant quadruple to recover the mark, giving $\Theta(\mathrm{SF}_4)^{40} \ge R^4 + 108 R^2 > 1.65372^{40}$.
4. **Five-petal periodic walk (`sf5_periodic`, `sf5_lower`):** A two-phase 3-state walk over 9-site blocks (30 routes across 3 blocks in phase 1 and 16 routes across 2 blocks in phase 2, period 45 sites) using signed zero-mask layers of sizes 1, 2, 3, 5, 7, and 8 produces transition matrices $A, B$ with $ABv \ge 4.696 \times 10^{10} v$ for $v = (5000, 2757, 2114)^{\mathsf T}$, giving $\Theta(\mathrm{SF}_5)^{45} \ge 4.696 \times 10^{10} > 1.72643^{45}$.

On the upper side, Bucić–He–Lee (Oct 2026) resolved the full Erdős–Szemerédi conjecture by proving $\Theta(\mathrm{SF}_k) < 2$ for every fixed $k \ge 3$, and Costa–Della Fiore (Dec 2026) proved $\Theta(\mathrm{SF}_k) \le B_k$ using Strassen's upper support functional and quasi-additivity.

### Connections and transfers

- **Small-$`k`$ pages:** Dedicated pages cover [3-sunflowers](3-sunflowers.md) ([`Shannon.sf_three`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L83), $\Theta(\mathrm{SF_3}) > 1.58629136$) and [4-sunflowers](4-sunflowers.md) ([`Shannon.sf4_marked`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L121), $\Theta(\mathrm{SF}_4) > 1.65372$).
- **Admissible sets:** The four-petal lower bound [`sf4_marked`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L121) directly transfers the Lean 4 lower bound on [admissible sets](admissible.md) ($\Theta(A_2) > 1.9293892$) into $\mathrm{SF}_4$.
- **Complete hypergraphs & uniform sunflowers:** For every $k \ge 3$, the weighted sunflower operator $x \mapsto \Theta(\mathrm{SF}_k; x, 1)$ governs the Erdős–Rado uniform $k$-sunflower constant $c_k = \sup_d \Theta(K_d^{(k)})$ (see [complete-hypergraph.md](complete-hypergraph.md) for $k = 3$).
- **Open problem:** [Conjecture 1.3](../OPEN_PROBLEMS.md#conjecture-13-asymptotics-of-k-sunflowers) conjectures that $\Theta(\mathrm{SF}_k) = 2 - 1/k + o(1/k)$ as $k \to \infty$ (matching the sharp fractional asymptotic proved in [`sf_fractional_limit`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L113-L114)).

## History

### Lower bounds
- **Deuber–Erdős–Gunderson–Kostochka–Meyer (1997):** Constructed exponentially large $k$-sunflower-free families via Sperner-block products for general $k \ge 3$.
- **This repository (Jan 2, 2027, Lean 4):** Formalized 14 theorems in [formalizations/ksunflower-lower/](../formalizations/ksunflower-lower/), proving $`\Theta(\mathrm{SF}_k) \ge \Theta^{\mathrm{frac}}(\mathrm{SF}_k) \ge 2 - 1/k - 1000/k^{3/2}`$ for all $k \ge 1$, the sharp fractional limit $`\lim_{k \to \infty} k(2 - \Theta^{\mathrm{frac}}(\mathrm{SF}_k)) = 1`$, $`\limsup_{k \to \infty} k(2 - \Theta(\mathrm{SF}_k)) \le 1`$, **`> 1.65372`** for $k = 4$, and **`> 1.72643`** for $k = 5$.

### Upper bounds
- **Erdős–Szemerédi (1978):** Formulated the conjecture that $f_k(n) \le c_k^n$ with $c_k < 2$ for every fixed $k \ge 3$.
- **Naslund–Sawin (2017):** Resolved the $k = 3$ case explicitly ($\Theta(\mathrm{SF_3}) \le 3/2^{2/3} \approx 1.889882$) via slice rank.
- **Bucić–He–Lee (Oct 2026):** Proved the full Erdős–Szemerédi $k$-sunflower conjecture ($\Theta(\mathrm{SF}_k) < 2$ for every fixed $k \ge 3$) in *Proof of the Erdős–Szemerédi sunflower conjecture* ([arXiv:2610.26686](https://arxiv.org/abs/2610.26686)).
- **Costa–Della Fiore (Dec 2026):** Established the explicit upper bound $\Theta(\mathrm{SF}_k) \le B_k = 1 + (1 - 2(1 - 2/k)^{k/2}/(k - 2))^{1/k}$ for all $k \ge 3$ (`arXiv:2612.41326`), giving $B_4 \approx 1.93060$ and $B_5 \approx 1.95970$.

## References

- P. Erdős and E. Szemerédi, *Combinatorial properties of systems of sets*, J. Combin. Theory Ser. A 24 (1978), 308–313.
- W. A. Deuber, P. Erdős, D. S. Gunderson, A. V. Kostochka, and A. G. Meyer, *Intersection statements for systems of sets*, J. Combin. Theory Ser. A 79 (1997), 118–132.
- E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017), e15 ([arXiv:1606.09575](https://arxiv.org/abs/1606.09575)).
- M. Bucić, F. He, and H. Lee, *Proof of the Erdős–Szemerédi sunflower conjecture* (Oct 2026), [arXiv:2610.26686](https://arxiv.org/abs/2610.26686).
- S. Costa and S. Della Fiore, *Sunflowers and Friends: New Bounds via Quasi-Additivity* (Dec 2026), [arXiv:2612.41326](https://arxiv.org/abs/2612.41326).
- E. Naslund, *Lower bounds for binary sunflower capacities* (Jan 2027), [formalizations/ksunflower-lower/](../formalizations/ksunflower-lower/).

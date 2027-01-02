# 4-Sunflowers ($\mathrm{SF}_4$)

[All problems](../CONTENTS.md) · [Lean statements](../formalizations/ksunflower-lower/Petals/Challenge.lean#L120-L124) · [Proof guide](../formalizations/ksunflower-lower/README.md#four-petals) · [3-Sunflowers](3-sunflowers.md) · [k-Sunflowers](k-sunflowers.md)

## Problem

The **Erdős–Szemerédi 4-sunflower problem** asks for the maximum size $f_4(n)$ of a family $\mathcal{F}$ of subsets of $\lbrace 1, \dots, n \rbrace$ containing no **4-sunflower** ($\Delta$-system with 4 petals): four distinct sets $A_1, A_2, A_3, A_4 \in \mathcal{F}$ with equal pairwise intersections $A_i \cap A_j = C$ for all $i \ne j$.

As a symmetric **capacity 4-graph** $`\mathrm{SF}_4 = (\{0, 1\}, \mathrm{Sym}(1, 0, 0, 0))`$ on $\lbrace 0, 1 \rbrace$, the edges are the quadruples of sum $1$ (so the reflexive closure $`E^\bullet(\mathrm{SF}_4) = E(\mathrm{SF}_4) \cup \Delta_{\{0, 1\}}`$ consists of all binary quadruples with $0$, $1$, or $4$ ones). Passing to the largest Hamming layer loses at most a factor of $n + 1$, and [`Shannon.sf_growth`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L86-L87) proves

$$
\Theta(\mathrm{SF}_4) = \lim_{n \to \infty} f_4(n)^{1/n}.
$$

The 4-petal case is a natural threshold in the sunflower hierarchy: it is the smallest petal count where the ordinary slice-rank method of Naslund–Sawin fails to separate $\Theta(\mathrm{SF}_k)$ from $2$, making it the flagship case of the Erdős–Szemerédi conjecture resolved by Bucić–He–Lee (2026).

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower | `> 1.65372` | Lean 4 | [`Shannon.sf4_marked`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L121) (beats `1.653683187194`, [`Shannon.sf4_lower`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L124)) |
| Lower (admissible transfer) | $\Theta(\mathrm{SF}_4)^{40} \ge R^4 + 108 R^2$ | Lean 4 | For all $1 \le R < 116\thinspace\Theta(A_2) - 71$, [`Shannon.Petals.Four.rate`](../formalizations/ksunflower-lower/Petals/Four.lean#L74-L75) |
| Upper | `< 1.93060486` ($1 + (3/4)^{1/4}$) | Literature | Costa–Della Fiore (Dec 2026), [`arXiv:2612.41326`](https://arxiv.org/abs/2612.41326) (first $< 2$ bound: Bucić–He–Lee, Oct 2026) |

### Key formulas

The Lean 4 proof in [Petals/Four.lean](../formalizations/ksunflower-lower/Petals/Four.lean#L74-L75) transfers lower bounds on the [admissible capacity 3-graph](admissible.md) $A_2$ directly to $\mathrm{SF}_4$: for every $1 \le R < 116\thinspace\Theta(A_2) - 71$ (and hence up to $R = 116\thinspace\Theta(A_2) - 71$),

$$
\Theta(\mathrm{SF}_4)^{40} \ge R^4 + 108\thinspace R^2.
$$

Substituting $R = 152.8 < 116\thinspace\Theta(A_2) - 71$ using the Lean 4 bound $\Theta(A_2) > 1.9293892$ proves $\Theta(\mathrm{SF}_4) > 1.65372$ ([`Shannon.sf4_marked`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L121)).

On the upper side, Costa–Della Fiore (2026) establish the closed-form bound

$$
\Theta(\mathrm{SF}_4) \le 1 + \left(\frac{3}{4}\right)^{1/4} \approx 1.930604859.
$$

### How the bounds are proved

The lower bound is proved in [formalizations/ksunflower-lower/](../formalizations/ksunflower-lower/README.md#four-petals) by coupling a 10-site signed layer projection onto $A_2$ with a 40-site marking scheme:

1. **Regular 10-site projection to $A_2$ ([`Regular.lean`](../formalizations/ksunflower-lower/Petals/Regular.lean)):** Representing each set by its zero-mask on 10 sites, use all $\binom{10}{2} = 45$ masks of size $2$ as a center symbol (`0`) and two disjoint independent families of $116$ masks of size $5$ as signed arm symbols (`1`, `2`). In any nonconstant $\mathrm{SF}_4$-compatible quadruple that mixes mask sizes, at most one mask can have size $2$ (two cover at most $4$ sites), forcing the union to have size at most $\lfloor (2 + 3 \cdot 5)/3 \rfloor = 5$ so all three size-5 masks coincide. Every triple of slots therefore projects onto the admissible capacity 3-graph $A_2$.
2. **Repricing the $A_2$ bound ([`Price.lean`](../formalizations/ksunflower-lower/Petals/Price.lean)):** Giving symbol `0` weight $45$ and symbols `1, 2` weight $116$, expanding $116 = 45 + 71$ on the center symbol shows that if every $A_2$-code had weighted sum at most $R^n$, then $\Theta(A_2) \le (R + 71)/116$. Hence every $R < 116\thinspace\Theta(A_2) - 71$ is achieved as a regular 10-site block rate; using the pinned Lean 4 theorem $\Theta(A_2) > 1.9293892$ from [2026-12-28-capset-sunflower-bound](../formalizations/2026-12-28-capset-sunflower-bound/) gives $R = 152.8$.
3. **Four-position marks ([`Corner.lean`](../formalizations/ksunflower-lower/Petals/Corner.lean), [`Mark.lean`](../formalizations/ksunflower-lower/Petals/Mark.lean), [`Four.lean`](../formalizations/ksunflower-lower/Petals/Four.lean)):** Grouping four 10-site positions (40 sites), either leave all four regular (weight $R^4$) or choose a source position ($4$ choices), a distinct target position ($3$ choices) carrying a singleton zero-mask identifying the source, and a size-8 mask at the source formed by omitting one site from each of two designated triples ($3^2 = 9$ choices), leaving the remaining two positions regular ($4 \cdot 3 \cdot 9 = 108$ marks, weight $108 R^2$). Any $\mathrm{SF}_4$-compatible quadruple recovers the mark across every group, yielding $\Theta(\mathrm{SF}_4)^{40} \ge R^4 + 108 R^2 > 1.65372^{40}$.

On the upper side, Bucić–He–Lee (Oct 2026) broke the $2^n$ barrier for all $k \ge 4$, and Costa–Della Fiore (Dec 2026) applied Strassen's upper support functional and quasi-additivity to obtain the explicit constant $B_4 = 1 + (3/4)^{1/4} \approx 1.930604859$.

### Connections and transfers

- **Admissible sets ($A_2$):** [`Shannon.Petals.Four.rate`](../formalizations/ksunflower-lower/Petals/Four.lean#L74-L75) lifts any lower bound on [admissible sets](admissible.md) directly into $\mathrm{SF}_4$; in particular, any progress toward $\Theta(A_2) = 2$ ([Question 4.1](../OPEN_PROBLEMS.md#question-41-admissible-sets)) automatically improves $\Theta(\mathrm{SF}_4)$ through the same 40-site formula.
- **Sunflower hierarchy:** Sits between [3-sunflowers](3-sunflowers.md) ($\Theta(\mathrm{SF_3}) > 1.58629136$) and general [k-sunflowers](k-sunflowers.md) ($\Theta(\mathrm{SF}_5) > 1.72643$, $\Theta(\mathrm{SF}_k) \ge 2 - 1/k - 1000/k^{3/2}$; see [Conjecture 1.3](../OPEN_PROBLEMS.md#conjecture-13-asymptotics-of-k-sunflowers)).

## History

### Lower bounds
- **Deuber–Erdős–Gunderson–Kostochka–Meyer (1997):** Constructed exponentially large $k$-sunflower-free families via Sperner-block products for general $k \ge 3$.
- **This repository (Jan 2, 2027, Lean 4):** Proved the $A_2$-transfer formula $\Theta(\mathrm{SF}_4)^{40} \ge R^4 + 108 R^2$ ($R < 116\thinspace\Theta(A_2) - 71$) and **`> 1.65372`** (`sf4_marked`, beating `1.653683187194` in `sf4_lower`) in [formalizations/ksunflower-lower/](../formalizations/ksunflower-lower/).

### Upper bounds
- **Erdős–Szemerédi (1978):** Conjectured $f_4(n) \le c_4^n$ with $c_4 < 2$.
- **Bucić–He–Lee (Oct 2026):** Proved $\Theta(\mathrm{SF}_k) < 2$ for every fixed $k \ge 3$, resolving the 4-sunflower case in *Proof of the Erdős–Szemerédi sunflower conjecture* ([arXiv:2610.26686](https://arxiv.org/abs/2610.26686)).
- **Costa–Della Fiore (Dec 2026):** Proved the explicit closed-form upper bound $\Theta(\mathrm{SF}_4) \le 1 + (3/4)^{1/4} \approx 1.930604859$ in *Sunflowers and Friends: New Bounds via Quasi-Additivity* ([arXiv:2612.41326](https://arxiv.org/abs/2612.41326)).

## References

- P. Erdős and E. Szemerédi, *Combinatorial properties of systems of sets*, J. Combin. Theory Ser. A 24 (1978), 308–313.
- W. A. Deuber, P. Erdős, D. S. Gunderson, A. V. Kostochka, and A. G. Meyer, *Intersection statements for systems of sets*, J. Combin. Theory Ser. A 79 (1997), 118–132.
- M. Bucić, F. He, and H. Lee, *Proof of the Erdős–Szemerédi sunflower conjecture* (Oct 2026), [arXiv:2610.26686](https://arxiv.org/abs/2610.26686).
- S. Costa and S. Della Fiore, *Sunflowers and Friends: New Bounds via Quasi-Additivity* (Dec 2026), [arXiv:2612.41326](https://arxiv.org/abs/2612.41326).
- E. Naslund, *Lower bounds for binary sunflower capacities* (Jan 2027), [formalizations/ksunflower-lower/](../formalizations/ksunflower-lower/).

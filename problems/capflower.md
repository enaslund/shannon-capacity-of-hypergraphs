# Capflower ($CF$)

[All problems](../CONTENTS.md) · [Lean statements](../formalizations/capflower/Capflower/Challenge.lean) · [Proof guide](../formalizations/capflower/README.md)

## Problem

The **capflower** hypergraph $CF$ is the symmetric capacity 3-graph on vertex set $\mathbb F_3 = \lbrace 0, 1, 2 \rbrace$ whose edge set is the $S_3$-symmetrization of the patterns

$$
(0, 1, 2), \qquad (0, 0, 1), \qquad (1, 1, 2), \qquad (2, 2, 0).
$$

Equivalently, its edges are the non-diagonal triples satisfying $a + b + c \ne 2 \pmod{3}$ (i.e., $a + b + c \in \lbrace 0, 1 \rbrace$): the capset orbit together with one cyclic family of sunflower-type partially degenerate edge orbits.

$CF$ was introduced in this project (Dec 2026) as a minimal self-similar hybrid of $C_3$ and $\mathrm{SF_3}$: it lifts into $C_3^2$ via a parabolic block lift and recurses onto itself inside $CF^4$.

## Current bounds

| Direction | Bound | Hypotheses | Evidence | Source |
|---|---:|---|---|---|
| Lower | `> 1.60930480` | None | Lean 4 | [`Shannon.capflower_unconditional`](../formalizations/capflower/Capflower/Challenge.lean#L91) |
| Lower | `> 1.609310288` | $\Theta(C_3) \ge 2.2454$ | Lean 4 (two bundles) | [`Shannon.capflower_of_capset`](../formalizations/capflower/Capflower/Challenge.lean#L76-L77) + [`Shannon.capset_record`](../formalizations/capset-sunflower/Challenge.lean#L53) |
| Upper | `≤ 1.889881575` ($3/2^{2/3}$) | None | Lean 4 | [`Shannon.capflower_upper`](../formalizations/capflower/Capflower/Challenge.lean#L197) |

### How the bounds are proved

The [capflower bundle](../formalizations/capflower/README.md) proves the parameterized transfer

$$
\Theta(CF) > \max\left\lbrace \frac{4613\thinspace\Gamma}{2866\thinspace\Gamma + 1},\quad \sqrt[4]{\frac{85\thinspace\Gamma}{29}} \right\rbrace
$$

for any $0 < \Gamma \le \Theta(C_3)$, built from a nine-word construction in $CF^3$ (which yields $`\Theta(CF)^3 \ge \Theta(C_3) + 2\thinspace\Theta(CF)(\Theta(\mathrm{SF_3}) - 1)`$) paired with finite quotient comparisons verified both in Lean 4 and by a standalone rational checker ([`check_certificate.py`](../formalizations/capflower/check_certificate.py)). Substituting the parabolic lift $3\thinspace\Theta(CF) \le \Theta(C_3)^2$ eliminates any numerical capset input and proves `> 1.60930480` unconditionally; substituting the Lean 4 capset bound $\Theta(C_3) > 2.24540232$ from [capset-sunflower](../formalizations/capset-sunflower/) gives `> 1.609310288`.

The upper bound $4\thinspace\Theta(CF)^3 \le 27$ ($\Theta(CF) \le 3/2^{2/3}$) follows from the slice-rank polynomial method (matching Naslund–Sawin's constant for $\mathrm{SF_3}$).

### Connections and transfers

All comparisons below are proved in Lean 4 in [capflower](../formalizations/capflower/Capflower/Challenge.lean):

- **Parabolic capset lift:** [`capflower_parabola`](../formalizations/capflower/Capflower/Challenge.lean#L104) proves $3\thinspace\Theta(CF) \le \Theta(C_3)^2$ via $U_a = \lbrace (p, a + p^2) : p \in \mathbb F_3 \rbrace \subseteq \mathbb F_3^2$, proved strict for every finite code ([`capflower_rate`](../formalizations/capflower/Capflower/Challenge.lean#L217)) and strict at capacity whenever $4\Theta(C_3)^6 > 729$ ([`capflower_parabola_of_large_capset`](../formalizations/capflower/Capflower/Challenge.lean#L206-L207)). Any proof of $\Theta(C_3) < 3/2^{1/3} \approx 2.38110$ would improve the upper bound on $\Theta(CF)$ below $3/2^{2/3}$.
- **Reverse capset bound:** [`capflower_square`](../formalizations/capflower/Capflower/Challenge.lean#L124-L125) proves $729\thinspace\Theta(C_3) < 728\thinspace\Theta(CF)^2$ using the six-position ten-triple construction of Abbott–Hanson–Sauer (1972).
- **Ordered comparisons:** [`sunflower_le_capflower`](../formalizations/capflower/Capflower/Challenge.lean#L107), [`capflower_lt_capset`](../formalizations/capflower/Capflower/Challenge.lean#L200), and [`capflower_lt_sunflower_add_one`](../formalizations/capflower/Capflower/Challenge.lean#L203) give $\Theta(\mathrm{SF_3}) \le \Theta(CF) < \min\lbrace \Theta(C_3), \Theta(\mathrm{SF_3}) + 1 \rbrace$ (strict separation $\Theta(\mathrm{SF_3}) < \Theta(CF)$ is [Conjecture 1.4](../OPEN_PROBLEMS.md#conjecture-14-sunflowers-vs-capflower)).
- **Cyclic3 factorization:** Removing the rainbow orbit $(0, 1, 2)$ from $CF$ yields [`Cyclic3`](cyclic3.md), which splits the parabolic lift via [`capflower_cycle_product`](../formalizations/capflower/Capflower/Challenge.lean#L147-L149) ($3\thinspace\Theta(CF) \le \Theta(C_3 \boxtimes \mathrm{Cyclic_3}) \le \Theta(C_3)^2$).
- **Coupled recursions:** [`capflower_cubic`](../formalizations/capflower/Capflower/Challenge.lean#L100-L101) ($`\Theta(CF)^3 \ge \Theta(C_3) + 2\thinspace\Theta(CF)(\Theta(\mathrm{SF_3}) - 1)`$) and [`capflower_sixth`](../formalizations/capflower/Capflower/Challenge.lean#L128-L129) ($`\Theta(CF)^6 \ge \Theta(C_3)^2 + 2\thinspace\Theta(CF)(\Theta(C_3) + \Theta(CF))(\Theta(A_2) - 1)`$).

## History

### Lower bounds
- **Self-recursive 4-coordinate quotient (Dec 2026):** The basic quotient in $CF^4$ gives $\Theta(CF)^3 \ge 4$ ($\Theta(CF) \ge 2^{2/3} \approx 1.587401$), yielding a short hand-checkable proof of $\Theta(C_3) \ge \sqrt{3}\cdot 2^{1/3} \approx 2.182247$.
- **Lean 4 formalization (Dec 30, 2026):** [capflower](../formalizations/capflower/) established the general transfer `capflower_of_capset`, giving **`> 1.60930480`** unconditionally and **`> 1.609310288`** using $\Theta(C_3) \ge 2.2454$.

### Upper bounds
- **Slice rank & parabolic lift (Dec 2026):** Formalized in Lean 4 as $4\thinspace\Theta(CF)^3 \le 27$ ($\Theta(CF) \le 3/2^{2/3} \approx 1.889882$) and $3\thinspace\Theta(CF) \le \Theta(C_3)^2$.

## References

- H. L. Abbott, D. Hanson, and N. Sauer, *Intersection theorems for systems of sets*, J. Combin. Theory Ser. A 12 (1972), 381–389 (six-position ten-triple construction used in `capflower_square`).
- E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017), e15 ([arXiv:1606.09575](https://arxiv.org/abs/1606.09575)) (slice-rank constant $3/2^{2/3}$).
- E. Naslund, *Capflower capacity* (Dec 2026), [formalizations/capflower/](../formalizations/capflower/).

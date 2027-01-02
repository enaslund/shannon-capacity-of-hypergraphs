# Cyclic3 ($\mathrm{Cyclic_3}$)

[All problems](../CONTENTS.md) · [Lean statements](../formalizations/capflower/Capflower/Challenge.lean#L58) · [Proof guide](../formalizations/capflower/README.md) · [Open problems](../OPEN_PROBLEMS.md)

## Problem

The **cyclic sunflower** hypergraph $\mathrm{Cyclic_3}$ is the symmetric ternary hypergraph on $\mathbb F_3 = \lbrace 0, 1, 2 \rbrace$ whose weak triples satisfy

$$
a = b = c \qquad \text{or} \qquad a + b + c \equiv 1 \pmod{3}.
$$

Equivalently, its weak triples are the diagonals $(0, 0, 0)$, $(1, 1, 1)$, $(2, 2, 2)$ and all permutations of $(0, 0, 1)$, $(1, 1, 2)$, and $(2, 2, 0)$.

$\mathrm{Cyclic_3}$ is the [capflower](capflower.md) $CF$ with the capset rainbow orbit $(0, 1, 2)$ removed—placing a cyclically oriented copy of the sunflower relation $\mathrm{SF_3}$ on each two-letter pair $\lbrace 0, 1 \rbrace$, $\lbrace 1, 2 \rbrace$, and $\lbrace 2, 0 \rbrace$.

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower | `≥ 1.732050807` ($\sqrt{3}$) | Elementary | Length-2 code $\lbrace 02, 11, 20 \rbrace$ ($\alpha_2(\mathrm{Cyclic_3}) = 3$) |
| Lower (via capflower) | `> 1.609310288` | Lean 4 (two bundles) | $\mathrm{Cyclic_3} \subset CF$ + [`Shannon.capflower_of_capset`](../formalizations/capflower/Capflower/Challenge.lean#L76-L77) |
| Upper | `≤ 2` | Lean 4 | [`Shannon.cyclic3_le_two`](../formalizations/capflower/Capflower/Challenge.lean#L152) ($\lvert \mathcal{C} \rvert \le 2^n$ for all $n \ge 1$) |

### How the bounds are proved

For the lower bound, exhaustive verification shows $\lbrace 02, 11, 20 \rbrace \subset \mathbb F_3^2$ contains no nonconstant weak triple, giving $\alpha_2(\mathrm{Cyclic_3}) = 3$ and $\Theta(\mathrm{Cyclic_3}) \ge \sqrt{3} \approx 1.732051$ (exact small-dimension maxima are $\alpha_1 = 1$, $\alpha_2 = 3$, $\alpha_3 = 4$).

For the upper bound, [Capflower/Cycle.lean](../formalizations/capflower/Capflower/Cycle.lean#L135-L167) proves $|\mathcal{C}| \le 2^n$ for every $n \ge 1$ using only the two-word condition $\mathrm{Cyclic_3}(w_j, w_j, w_i)$: indexing rows over $\mathbb F_3$ by subsets $S \subseteq \lbrace 1, \dots, n \rbrace$ via $\prod_{a \in S} w_{i,a}$ and pairing with the dual vectors $\prod_{a \notin S} (1 - w_{j,a})$ produces the identity matrix, matching the directed 3-cycle Sperner capacity bound of Calderbank–Frankl–Graham–Li–Shepp (1993) and Blokhuis (1993).

### Connections and transfers

All comparisons below are proved in Lean 4 in [formalizations/capflower/](../formalizations/capflower/Capflower/Challenge.lean):

- **Factoring the parabolic capflower lift:** [`Shannon.capflower_cycle_product`](../formalizations/capflower/Capflower/Challenge.lean#L147-L149) proves $3\thinspace\Theta(CF) \le \Theta(C_3 \boxtimes \mathrm{Cyclic_3}) \le \Theta(C_3)^2$, splitting the parabolic comparison $3\thinspace\Theta(CF) \le \Theta(C_3)^2$ through the strong product $C_3 \boxtimes \mathrm{Cyclic_3}$.
- **Conditional strict supermultiplicativity:** [`Shannon.capflower_activation`](../formalizations/capflower/Capflower/Challenge.lean#L156-L159) proves that if $464\thinspace\Theta(C_3)^3 \le 6885$ (i.e., $\Theta(C_3) \le 2.45732\ldots$, which follows from [Conjecture 1.1(b)](../OPEN_PROBLEMS.md#conjecture-11-capsets)), then $\Theta(C_3)\thinspace\Theta(\mathrm{Cyclic_3}) < 3\thinspace\Theta(CF) \le \Theta(C_3 \boxtimes \mathrm{Cyclic_3})$.
- **Weighted binary comparison:** [`Shannon.capflower_weighted_cycle`](../formalizations/capflower/Capflower/Challenge.lean#L178-L180) and [`cycle_weight`](../formalizations/capflower/Capflower/Cycle.lean#L74-L75) relate $\mathrm{Cyclic_3}$ to weighted sunflower valuations via $(x + y) V(\mathrm{Cyclic_3}) \le 3 S(V, x, y)$.
- **Hierarchy with $\mathrm{SF_3}$ and $CF$:** $\Theta(\mathrm{SF_3}) \le \Theta(CF) \le \Theta(\mathrm{Cyclic_3}) \le 2$. Whether $\Theta(\mathrm{Cyclic_3}) = 2$ or $\Theta(\mathrm{Cyclic_3}) < 2$ remains open.

## History

### Lower bounds
- **Small codes & capflower embedding (Dec 2026):** The inclusion $\mathrm{Cyclic_3} \subset CF$ gives $\Theta(\mathrm{Cyclic_3}) \ge \Theta(CF) > 1.609310$, and the length-2 code $\lbrace 02, 11, 20 \rbrace$ directly gives $\Theta(\mathrm{Cyclic_3}) \ge \sqrt{3} \approx 1.732051$.

### Upper bounds
- **Calderbank–Frankl–Graham–Li–Shepp (1993) & Blokhuis (1993):** Proved that the Sperner capacity of the directed 3-cycle (forbidding the two-word pairs $`(u, u, v)`$) is exactly $2$, which immediately implies $|\mathcal{C}| \le 2^n$ for $\mathrm{Cyclic_3}$.
- **This repository (Dec 30, 2026, Lean 4):** Formalized $|\mathcal{C}| \le 2^n$ (`cyclic3_le_two`), the product factorization `capflower_cycle_product`, and the conditional strict supermultiplicativity theorem `capflower_activation` in [formalizations/capflower/](../formalizations/capflower/).

## References

- A. R. Calderbank, P. Frankl, R. L. Graham, W.-C. W. Li, and L. A. Shepp, *The Sperner capacity of linear and nonlinear codes for the cyclic triangle*, J. Algebraic Combin. 2 (1993), 31–48.
- A. Blokhuis, *On the Sperner capacity of the cyclic triangle*, J. Algebraic Combin. 2 (1993), 123–124.
- E. Naslund, *Capflower capacity* (Dec 2026), [formalizations/capflower/](../formalizations/capflower/).

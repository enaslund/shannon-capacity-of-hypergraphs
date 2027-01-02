# Cyclic3 ($\mathrm{Cyclic_3}$)

[All problems](../CONTENTS.md) · [Lean statements](../formalizations/cyclic3/Challenge.lean) · [Proof guide](../formalizations/cyclic3/README.md) · [Upper bound & transfers](../formalizations/capflower/Capflower/Challenge.lean#L147-L160) · [Open problems](../OPEN_PROBLEMS.md)

## Problem

The **cyclic sunflower** hypergraph $\mathrm{Cyclic_3}$ is the symmetric capacity 3-graph on vertex set $\mathbb F_3 = \lbrace 0, 1, 2 \rbrace$ whose edge set is the $S_3$-symmetrization of the partially degenerate patterns $(0, 0, 1)$, $(1, 1, 2)$, and $(2, 2, 0)$—equivalently, the non-diagonal triples satisfying

$$
a + b + c \equiv 1 \pmod{3}.
$$

$\mathrm{Cyclic_3}$ is the [capflower](capflower.md) $CF$ with the capset orbit $\mathrm{Sym}(0, 1, 2)$ removed—placing a cyclically oriented copy of the sunflower hypergraph $\mathrm{SF_3}$ on each two-letter pair $\lbrace 0, 1 \rbrace$, $\lbrace 1, 2 \rbrace$, and $\lbrace 2, 0 \rbrace$.

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower (sharpened) | `> 1.902864213691959` | Lean 4 | [`Shannon.cyclic3_sharpened`](../formalizations/cyclic3/Challenge.lean#L56) (`1902864213691959 / 10^15`) |
| Lower (certificate / large $n$) | `> 1.902864213689987` | Lean 4 | [`Shannon.cyclic3_record`](../formalizations/cyclic3/Challenge.lean#L53), [`Shannon.large_cyclic3_codes`](../formalizations/cyclic3/Challenge.lean#L63-L65) |
| Lower (closed-form radical) | `> 1.8663267` | Lean 4 | $\bigl(9 + 18\sqrt{2 + \sqrt{2}}\bigr)^{1/6}$, [`Shannon.cyclic3_radical`](../formalizations/cyclic3/Challenge.lean#L77-L79) |
| Lower (three-arm cube root) | `≥ 1.817120592` ($6^{1/3}$) | Lean 4 | [`Shannon.cyclic3_cube_root`](../formalizations/cyclic3/Challenge.lean#L74) |
| Lower (length-2 code) | `≥ 1.732050807` ($\sqrt{3}$) | Lean 4 | $\lbrace 02, 11, 20 \rbrace$, [`Shannon.cyclic3_short_code`](../formalizations/cyclic3/Challenge.lean#L68), [`Shannon.cyclic3_sqrt`](../formalizations/cyclic3/Challenge.lean#L71) |
| Upper | `≤ 2` | Lean 4 | [`Shannon.cyclic3_le_two`](../formalizations/capflower/Capflower/Challenge.lean#L152) ($\lvert \mathcal{C} \rvert \le 2^n$ for all $n \ge 1$) |

### Key formulas

The closed-form milestones proved in [Challenge.lean](../formalizations/cyclic3/Challenge.lean#L68-L79) and [Capflower/Challenge.lean](../formalizations/capflower/Capflower/Challenge.lean#L152) give the chain

$$
\sqrt{3} \le 6^{1/3} \le \bigl(9 + 18\sqrt{2 + \sqrt{2}}\bigr)^{1/6} \le \Theta(\mathrm{Cyclic_3}) \le 2.
$$

Let $V$ be a simultaneous multiplicative valuation exact at $t = V(\mathrm{Cyclic_3}) = \Theta(\mathrm{Cyclic_3})$ ([`valuation_lemma`](../formalizations/cyclic3/Challenge.lean#L220-L225)), with $p = V(P)$ for the no-rainbow 3-graph $P$, $B(a, b) = V(A_1; a, b)$ for weighted $\mathrm{SF_3}$, $F(a, b) = V(A_2; a, b, b)$ for the signed two-arm admissible 3-graph, and $D \subset \mathbb F_3^4$ for the 15-word family. The valuation satisfies the exact three-arm identity $V(A_3; a, b, b, b) = a + b$ ([`three_arm_identity`](../formalizations/cyclic3/Challenge.lean#L247-L248)), the endpoint slope inequality $\lambda\sigma \ge 1/2$ ([`slope_inequality`](../formalizations/cyclic3/Challenge.lean#L251-L254)), and the basic self- and family-relations ([`cyclic3_square_bounds`](../formalizations/cyclic3/Challenge.lean#L276-L277), [`cyclic3_family_prices`](../formalizations/cyclic3/Challenge.lean#L280-L282)):

$$
3p \le t^2, \qquad 3\thinspace F(1, F(1, 2)) \le t^4, \qquad t^6 \ge 36,
$$

$$
p\thinspace V(D) \le t^4, \qquad 3 + 6\thinspace F(1, 1) \le p^2\thinspace V(D), \qquad F(1, 1)^2 \ge 2 + \sqrt{2}.
$$

Iterating parity constraints on $D$ yields a self-recursion on $t = \Theta(\mathrm{Cyclic_3})$ ([`cyclic3_one_bit`](../formalizations/cyclic3/Challenge.lean#L285-L287), [`cyclic3_recursion`](../formalizations/cyclic3/Challenge.lean#L290-L298)): starting from $(\delta, Y, Z) = (1, 2 B(1, 1), F(1, 2))$, every attainable state satisfies $3\thinspace F(\delta, Y) \le t^4$ and every normalized binary pair $B(d, e) \le 1$ ($d, e \ge 0$) advances the state via

$$
(\delta, Y, Z) \mapsto \bigl(d\delta,\quad B(dY + e\delta, eZ),\quad B(dZ, eY)\bigr),
$$

together with a continuous limiting flow along $v = (1 - d^2)/2$ ($0 < d \le 1$). Across hypergraphs, [Capflower/Challenge.lean](../formalizations/capflower/Capflower/Challenge.lean#L147-L152) relates $\mathrm{Cyclic_3}$ directly to [capsets](capsets.md), [3-sunflowers](3-sunflowers.md), and [capflower](capflower.md):

$$
\Theta(\mathrm{SF_3}) \le \Theta(CF) \le \Theta(\mathrm{Cyclic_3}) \le 2, \qquad 3\thinspace\Theta(CF) \le \Theta(C_3 \boxtimes \mathrm{Cyclic_3}) \le \Theta(C_3)^2.
$$

### How the bounds are proved

All 19 lower-bound theorems are formalized over Mathlib in [formalizations/cyclic3/](../formalizations/cyclic3/README.md) (with [`cyclic3_growth`](../formalizations/cyclic3/Challenge.lean#L59-L60) proving $`\alpha(\mathrm{Cyclic_3}^{\boxtimes n})^{1/n} \to \Theta(\mathrm{Cyclic_3})`$):

1. **Elementary and closed-form bounds:** Exhaustive verification of $\lbrace 02, 11, 20 \rbrace \subset \mathbb F_3^2$ gives $\alpha_2(\mathrm{Cyclic_3}) = 3$ and $\Theta(\mathrm{Cyclic_3}) \ge \sqrt{3}$. Grouping $\mathrm{Cyclic_3}^{\boxtimes 2}$ by coordinate sum gives $3p \le t^2$, and tagging a second grouping with $P^2$ yields $3\thinspace F(1, F(1, 2)) \le t^4$; combining this with $V(A_3; a, b, b, b) = a + b$ proves $t^6 \ge 36$, hence $\Theta(\mathrm{Cyclic_3}) \ge 6^{1/3}$. Next, the right derivatives $\lambda = \partial_2 B(1, 0^+)$ and $\sigma = \partial_1 F(0^+, 1)$ satisfy $\lambda, \sigma \in [1/2, 1]$ and $\lambda\sigma \ge 1/2$, forcing $F(1, 1)^2 \ge 2 + \sqrt{2}$. Taking three translates of the 15-word 4-coordinate family $D$ ([`cyclic3_family_card`](../formalizations/cyclic3/Challenge.lean#L123), [`cyclic3_family_triples`](../formalizations/cyclic3/Challenge.lean#L126-L128), [`cyclic3_no_transversal`](../formalizations/cyclic3/Challenge.lean#L131-L133)) gives $p\thinspace V(D) \le t^4$ and $3 + 6\thinspace F(1, 1) \le p^2\thinspace V(D)$, immediately implying $t^6 \ge 9 + 18\sqrt{2 + \sqrt{2}}$ (`> 1.8663267`).
2. **Parity recursion, marked trees, and kernel-checked certificate:** Combining the parity recursion (`cyclic3_recursion`, including its limiting flow) with five marked binary trees over $A_2$ and $P^2$ produces 528 weighted comparisons across 266 frequency triples (28,005 expanded terms). Checking the resulting base-two logarithm margin in exact integer arithmetic inside the Lean kernel rules out $t \le 1.902864213689987$ ([`cyclic3_record`](../formalizations/cyclic3/Challenge.lean#L53), with explicit large-dimension codes in [`large_cyclic3_codes`](../formalizations/cyclic3/Challenge.lean#L63-L65)). Exploiting the symmetric contact section $(x, y, y)$ on 72 shared coordinates doubles those coordinate lower bounds and sharpens the same certificate to $\Theta(\mathrm{Cyclic_3}) > 1.902864213691959$ ([`cyclic3_sharpened`](../formalizations/cyclic3/Challenge.lean#L56)).

For the upper bound, [Capflower/Cycle.lean](../formalizations/capflower/Capflower/Cycle.lean#L135-L167) proves $|\mathcal{C}| \le 2^n$ for every $n \ge 1$ using only the two-word condition $\mathrm{Cyclic_3}(w_j, w_j, w_i)$: indexing rows over $\mathbb F_3$ by subsets $S \subseteq \lbrace 1, \dots, n \rbrace$ via $\prod_{a \in S} w_{i,a}$ and pairing with the dual vectors $\prod_{a \notin S} (1 - w_{j,a})$ produces the identity matrix, matching the directed 3-cycle Sperner capacity bound of Calderbank–Frankl–Graham–Li–Shepp (1993) and Blokhuis (1993).

### Connections and transfers

All cross-problem comparisons below are proved in Lean 4 in [formalizations/capflower/](../formalizations/capflower/Capflower/Challenge.lean):

- **Factoring the parabolic capflower lift:** [`Shannon.capflower_cycle_product`](../formalizations/capflower/Capflower/Challenge.lean#L147-L149) proves $3\thinspace\Theta(CF) \le \Theta(C_3 \boxtimes \mathrm{Cyclic_3}) \le \Theta(C_3)^2$, splitting the parabolic comparison $3\thinspace\Theta(CF) \le \Theta(C_3)^2$ through the strong product $C_3 \boxtimes \mathrm{Cyclic_3}$.
- **Conditional strict supermultiplicativity:** [`Shannon.capflower_activation`](../formalizations/capflower/Capflower/Challenge.lean#L156-L159) proves that if $464\thinspace\Theta(C_3)^3 \le 6885$ (i.e., $\Theta(C_3) \le 2.45732\ldots$, which follows from [Conjecture 1.1(b)](../OPEN_PROBLEMS.md#conjecture-11-capsets)), then $\Theta(C_3)\thinspace\Theta(\mathrm{Cyclic_3}) < 3\thinspace\Theta(CF) \le \Theta(C_3 \boxtimes \mathrm{Cyclic_3})$.
- **Weighted binary comparison:** [`Shannon.capflower_weighted_cycle`](../formalizations/capflower/Capflower/Challenge.lean#L178-L180) proves $(x + y)\thinspace\Theta(C_3 \boxtimes \mathrm{Cyclic_3}) \le 3\thinspace\Theta(C_3 \boxtimes \mathrm{SF_3}; x, y)$, and [`cycle_weight`](../formalizations/capflower/Capflower/Cycle.lean#L74-L75) gives $(x + y)\thinspace V(\mathrm{Cyclic_3}) \le 3\thinspace S(V, x, y)$ at any valuation $V$.
- **Open question:** Whether $\Theta(\mathrm{Cyclic_3}) = 2$ or $\Theta(\mathrm{Cyclic_3}) < 2$ remains open.

## History

### Lower bounds
- **Small codes & capflower embedding (Dec 2026):** The inclusion $\mathrm{Cyclic_3} \subset CF$ gave $\Theta(\mathrm{Cyclic_3}) \ge \Theta(CF) > 1.609310$, and the length-2 code $\lbrace 02, 11, 20 \rbrace$ gave $\Theta(\mathrm{Cyclic_3}) \ge \sqrt{3} \approx 1.732051$.
- **This repository (Jan 2, 2027, Lean 4):** Formalized 19 theorems in [formalizations/cyclic3/](../formalizations/cyclic3/), establishing the intermediate analytic bounds $6^{1/3}$ and $(9 + 18\sqrt{2 + \sqrt{2}})^{1/6} > 1.8663267$, the valuation lemma, three-arm identity, slope inequality, parity recursion, and the kernel-checked certificate bounds **`> 1.902864213689987`** (`cyclic3_record`) and **`> 1.902864213691959`** (`cyclic3_sharpened`).

### Upper bounds
- **Calderbank–Frankl–Graham–Li–Shepp (1993) & Blokhuis (1993):** Proved that the Sperner capacity of the directed 3-cycle (forbidding the two-word pairs $`(u, u, v)`$) is exactly $2$, which immediately implies $|\mathcal{C}| \le 2^n$ for $\mathrm{Cyclic_3}$.
- **This repository (Dec 30, 2026, Lean 4):** Formalized $|\mathcal{C}| \le 2^n$ (`cyclic3_le_two`), the product factorization `capflower_cycle_product`, and the conditional strict supermultiplicativity theorem `capflower_activation` in [formalizations/capflower/](../formalizations/capflower/).

## References

- A. R. Calderbank, P. Frankl, R. L. Graham, W.-C. W. Li, and L. A. Shepp, *The Sperner capacity of linear and nonlinear codes for the cyclic triangle*, J. Algebraic Combin. 2 (1993), 31–48.
- A. Blokhuis, *On the Sperner capacity of the cyclic triangle*, J. Algebraic Combin. 2 (1993), 123–124.
- E. Naslund, *Capflower capacity* (Dec 2026), [formalizations/capflower/](../formalizations/capflower/).
- E. Naslund, *Shannon capacity of the cyclic sunflower hypergraph* (Jan 2027), [formalizations/cyclic3/](../formalizations/cyclic3/).

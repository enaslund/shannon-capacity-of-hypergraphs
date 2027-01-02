# Admissible Sets ($A_2$ and $A_k$)

[All problems](../CONTENTS.md) · [Lean statements](../formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean) · [Proof guide](../formalizations/2026-12-28-capset-sunflower-bound/README.md)

## Problem

For an integer $k \ge 1$, the **admissible hypergraph** $A_k$ is the symmetric capacity 3-graph on vertex set $\lbrace 0, 1, \dots, k \rbrace$ whose edge set is the $S_3$-symmetrization of the ordered patterns:
- one $0$ together with two equal positive symbols: $(0, a, a)$ ($1 \le a \le k$), and
- non-diagonal triples of positive symbols: $(a, b, c)$ ($1 \le a, b, c \le k$, not all equal).

For $k = 2$, independent sets in powers of $A_2$ are the **admissible sets** used in Edel's extended product construction for capsets: their zero-support sets form an antichain, and every triple of distinct words has a coordinate matching $(0, 0, 1)$, $(0, 0, 2)$, or $(0, 1, 2)$ up to permutation.

## Current bounds

| Target | Direction | Bound | Evidence | Source |
|---|---|---:|---|---|
| $\Theta(A_2)$ | Lower | `> 1.929389206` | Lean 4 | [`Shannon.admissible_two_record`](../formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean#L65) (exact 30-digit rational in Lean) |
| $\Theta(A_2)$ | Lower | `> 1.929405544` | Pending migration | Exact certificate (migration to this repository pending) |
| $\Theta(A_2)$ | Upper | `≤ 2` | Lean 4 | Zero-positions determine codewords |
| $\Theta(A_k)$, $k \ge 3$ | Exact | `= 2` | Lean 4 | [`Shannon.admissible`](../formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean#L68) |

### How the bounds are proved

For every $k \ge 1$, the zero-positions of a word uniquely determine it in an independent set of $A_k^{\boxtimes n}$ (two distinct words with identical zero-support differ only at positive coordinates, forming an edge $(u, u, v)$ of $A_k^{\boxtimes n}$), giving the immediate upper bound $\Theta(A_k) \le 2$. For $k \ge 3$, an iterated square recursion $F(2m, p) \ge F(m, p^2) F(m, 2p/(1 + p))$ drives the weighted lower bound all the way to $2$, proving $\Theta(A_k) = 2$ in [`Shannon.admissible`](../formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean#L68).

For $A_2$, an elementary two-coordinate square gives $\Theta(A_2)^2 \ge 2 + \sqrt{2}$ ($\Theta(A_2) \ge \sqrt{2 + \sqrt{2}} \approx 1.84776$). The Lean 4 bound `> 1.929389206...` in [2026-12-28-capset-sunflower-bound](../formalizations/2026-12-28-capset-sunflower-bound/README.md) stacks quotient recursions with parity classes, marked letters, and a rational dual certificate.

### Connections and transfers

- **Role in capset, sunflower, and capflower proofs:** Weighted $A_2$ prices $A(a, b, c)$ serve as the primary signed-arm engine inside the [capset](capsets.md), [3-sunflower](3-sunflowers.md), and [capflower](capflower.md) quotient-recursion proofs (e.g., [`capflower_sixth`](../formalizations/capflower/Capflower/Challenge.lean#L128-L129)), and [`Shannon.Petals.Four.rate`](../formalizations/ksunflower-lower/Petals/Four.lean#L74-L75) directly transfers $\Theta(A_2)$ to [4-sunflowers](4-sunflowers.md) via $\Theta(\mathrm{SF}_4)^{40} \ge R^4 + 108 R^2$ ($1 \le R < 116\thinspace\Theta(A_2) - 71$).
- **Open threshold:** Whether $\Theta(A_2) = 2$ or $\Theta(A_2) < 2$ remains open ([Question 4.1](../OPEN_PROBLEMS.md#question-41-admissible-sets)).

## History

- **Edel (2004):** Introduced admissible sets $I(n, w) \subseteq \lbrace 0, 1, 2 \rbrace^n$ in *Extensions of generalized product caps* to combine small capsets into asymptotically large capsets in $\mathbb F_3^n$.
- **Tyrrell (2023):** Gave the explicit two-condition characterization encoded by $A_2$ and used SAT-based searches (such as $`I(11, 7)`$) to improve the capset lower bound past Edel's 2004 record.
- **LLM-guided admissible-set search (2024–2025):** Google DeepMind's FunSearch (Romera-Paredes et al., 2024) evolved large symmetric admissible sets (including $I(15, 10)$ and partial sets in $`A(24, 17)`$) lifting the capset bound to `2.2202`, and $X$-evolve (Zhai et al., 2025) found a larger partial admissible set reaching `2.2203`.
- **This repository (Dec 2026):** Studied $\Theta(A_k)$ directly as a hypergraph Shannon capacity, proving $\Theta(A_k) = 2$ for all $k \ge 3$ and $\Theta(A_2) > 1.929389206\ldots$ in Lean 4.

## References

- Y. Edel, *Extensions of generalized product caps*, Des. Codes Cryptogr. 31 (2004), 5–14.
- F. Tyrrell, *New lower bounds for cap sets*, Discrete Anal. (2023), Paper No. 20 ([arXiv:2209.10045](https://arxiv.org/abs/2209.10045)).
- B. Romera-Paredes et al. (Google DeepMind), *Mathematical discoveries from program search with large language models*, Nature 625 (2024), 468–475.
- Y. Zhai et al., *$`X`$-evolve: Solution space evolution powered by large language models* (2025), [arXiv:2508.07932](https://arxiv.org/abs/2508.07932).

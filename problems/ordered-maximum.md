# Ordered Unique-Maximum Hypergraphs ($O_n$)

[All problems](../CONTENTS.md) · [Lean statements](../formalizations/complete-graph/CompleteGraph/Ordered.lean) · [Proof guide](../formalizations/complete-graph/README.md) · [Open problems](../OPEN_PROBLEMS.md)

## Problem

For an integer $n \ge 1$, the **ordered unique-maximum hypergraph** $O_n$ is the symmetric capacity 3-graph on $\lbrace 0, 1, \dots, n - 1 \rbrace$ whose edges are the triples $(x, y, z)$ with a **unique maximum** (strictly one largest letter among $x, y, z$, so $E^\bullet(O_n)$ consists of the totally diagonal triples and the unique-maximum triples).

Equivalently, a non-edge (separating) triple outside the diagonal has its largest letter appearing **exactly twice** (for $n = 3$, the non-edges are all permutations of `011`, `022`, and `122`). Write $o_n = \Theta(O_n) = \sup_{d \ge 1} \alpha_d(O_n)^{1/d}$. At $n = 2$, $O_2$ coincides with the 3-sunflower hypergraph $\mathrm{SF_3}$.

## Current bounds

All structural theorems below are formalized in [formalizations/complete-graph/](../formalizations/complete-graph/) (namespace `Shannon.Complete`), where $F(t) = \Theta(\mathrm{SF_3}; t, 1)$ is the weighted 3-sunflower capacity ([Weighted.lean](../formalizations/complete-graph/CompleteGraph/Weighted.lean#L50)).

| Graph | Lower bound | Upper bound | Evidence | Source |
|---|---:|---:|---|---|
| $O_1$ | `= 1` | `= 1` | Lean 4 | [`o_one`](../formalizations/complete-graph/CompleteGraph/Ordered.lean#L43) |
| $O_2$ ($= \mathrm{SF_3}$) | `> 1.58629136` | `< 1.850449507` | Lean 4 / Literature | [`o_two`](../formalizations/complete-graph/CompleteGraph/Ordered.lean#L45), [3-sunflowers.md](3-sunflowers.md) |
| $O_3$ | `> 1.9300289` ($`1 + s(s - 1)`$) | `< 2.683447` | Lean 4 (transfer) / Literature | [`ordered_step`](../formalizations/complete-graph/CompleteGraph/Ordered.lean#L74), [`F_secant`](../formalizations/complete-graph/CompleteGraph/Four.lean#L40); upper: Costa–Della Fiore (Dec 2026) |
| General $n \ge 1$ | $o_{n+1} \ge F(o_n) > o_n$ | $o_n \le k_n = \Theta(K_n^{(3)})$ | Lean 4 | [`ordered_step`](../formalizations/complete-graph/CompleteGraph/Ordered.lean#L74), [`o_strict_step`](../formalizations/complete-graph/CompleteGraph/Ordered.lean#L83), [`o_le_k`](../formalizations/complete-graph/CompleteGraph/Challenge.lean#L121) |
| Limit $n \to \infty$ | $\sup_n o_n = \lim_n o_n = c_3$ | — | Lean 4 | [`c₃_eq_ordered`](../formalizations/complete-graph/CompleteGraph/Challenge.lean#L120), [`tendsto_o`](../formalizations/complete-graph/CompleteGraph/Challenge.lean#L122) |

### How the bounds are proved

Every edge of $K_n^{(3)}$ (three pairwise distinct letters) has a unique maximum, giving the edge inclusion $E(K_n^{(3)}) \subseteq E(O_n)$ and hence $o_n \le k_n$ ([`o_le_k`](../formalizations/complete-graph/CompleteGraph/Challenge.lean#L121)). In the other direction, placing the new largest letter $n$ on the `1`-coordinates of an $\mathrm{SF_3}$-code and substituting an $O_n$-code across the `0`-coordinates gives the weighted transfer

$$
o_{n+1} \ge F(o_n) = \Theta(\mathrm{SF_3}; o_n, 1)
$$

([`ordered_step`](../formalizations/complete-graph/CompleteGraph/Ordered.lean#L74)). Because $o_n \le k_n < c_3$ while $c_3 = \min\lbrace t \ge 1 : F(t) = t \rbrace$, each step is strictly increasing (`o_strict_step`) and forces the limit to reach the full Erdős–Rado 3-sunflower constant:

$$
\sup_{n \ge 1} o_n = \lim_{n \to \infty} o_n = c_3 = \sup_{n \ge 1} k_n
$$

([`c₃_eq_ordered`](../formalizations/complete-graph/CompleteGraph/Challenge.lean#L120), [`tendsto_o`](../formalizations/complete-graph/CompleteGraph/Challenge.lean#L122)). Moreover, [`ordered_mass`](../formalizations/complete-graph/CompleteGraph/Challenge.lean#L294) proves that weighted capacities of $O_n$ and $K_n^{(3)}$ agree up to $(1 + 1/n)^n < e$ for every $n \ge 1$.

For $O_3$, combining `o_two`, `ordered_step`, and the secant bound [`F_secant`](../formalizations/complete-graph/CompleteGraph/Four.lean#L40) at $u = 1, x = s = \Theta(\mathrm{SF_3})$ yields $o_3 \ge F(s) \ge 1 + s(s - 1) > 1.9300289$ from the Lean 4 sunflower record $s > 1.58629136$. On the upper side, Costa–Della Fiore (Dec 2026, `arXiv:2612.41326`, Theorem 4.1) proved $o_3 \le \max_{0 \le p \le 1} \min\lbrace f(p), f(p/2) \rbrace < 2.683447$, where $f(p) = 2^p p^{-p} (1 - p)^{-(1 - p)}$, using Strassen's upper support functional on a five-entry tight tensor.

### Connections and transfers

- **3-Sunflowers ($\mathrm{SF_3}$):** $O_2 = \mathrm{SF_3}$ ([`o_two`](../formalizations/complete-graph/CompleteGraph/Ordered.lean#L45)), and $O_n$ is the natural finite-alphabet iteration of the weighted sunflower operator $F(t) = \Theta(\mathrm{SF_3}; t, 1)$ (see [3-sunflowers.md](3-sunflowers.md)).
- **Complete 3-uniform hypergraphs ($K_n^{(3)}$):** $o_n \le k_n \le (1 + 1/n)^n o_n$, and both sequences converge strictly monotonically to the Erdős–Rado constant $c_3$ (see [complete-hypergraph.md](complete-hypergraph.md) and Conjecture 1.2 in [OPEN_PROBLEMS.md](../OPEN_PROBLEMS.md)).
- **Ternary separation family:** Reversing the alphabet identifies $O_3$ with Case I of the six ternary separation capacities analyzed by Costa–Della Fiore (Dec 2026, `arXiv:2612.41326`, Section 4).

## History

### Lower bounds
- **This repository (Dec 2026, Lean 4):** Introduced $O_n$ in [formalizations/complete-graph/](../formalizations/complete-graph/) to connect weighted sunflower iteration directly to the uniform Erdős–Rado constant, proving $O_2 = \mathrm{SF_3}$, $o_{n+1} \ge F(o_n) > o_n$, $o_n \le k_n \le (1 + 1/n)^n o_n$, and $\lim_{n \to \infty} o_n = c_3$ (with $o_3 \ge F(\Theta(\mathrm{SF_3})) > 1.9300289$).

### Upper bounds
- **Uniform upper bound ($O_n \le K_n^{(3)} \le c_3$):** Every upper bound on $k_n = \Theta(K_n^{(3)})$ applies to $o_n$, including the explicit $O(n^{1/3})$ finite-alphabet bounds in [formalizations/complete-graph/](../formalizations/complete-graph/) and finiteness of $c_3$ (OpenAI, Nov 2026).
- **Costa–Della Fiore (Dec 2026):** Proved the dedicated upper bound $\Theta(O_3) < 2.683447$ via Strassen's upper support functional in *Sunflowers and Friends: New Bounds via Quasi-Additivity* (`arXiv:2612.41326`, Theorem 4.1).

## References

- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. 35 (1960), 85–90.
- OpenAI, *An exponential bound for sunflowers* (Nov 2026), [github.com/openai/math](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026).
- S. Costa and S. Della Fiore, *Sunflowers and Friends: New Bounds via Quasi-Additivity* (Dec 2026), [arXiv:2612.41326](https://arxiv.org/abs/2612.41326).
- E. Naslund, *Complete 3-uniform hypergraph capacities* (Dec 2026), [formalizations/complete-graph/](../formalizations/complete-graph/).

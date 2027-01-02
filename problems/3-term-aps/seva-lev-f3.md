# Seva Lev's $`\{0, 1\}`$-Difference 3-APs in $\mathbb F_3^n$ ($L_3$)

[All problems](../../CONTENTS.md) · [Open problems](../../OPEN_PROBLEMS.md)

## Problem

Let $r_{L_3}(n)$ be the maximum size of a subset $A \subseteq \mathbb F_3^n$ containing no three-term arithmetic progression with nonzero **binary** common difference—i.e., no $x, x + d, x + 2d \in A$ with

$$
d \in \lbrace 0, 1 \rbrace^n \setminus \lbrace 0 \rbrace.
$$

By Cartesian products and Fekete's lemma, the asymptotic growth rate $\Theta(L_3) = \lim_{n \to \infty} r_{L_3}(n)^{1/n} = \sup_{n \ge 1} r_{L_3}(n)^{1/n}$ exists.

As an **ordered capacity 3-graph** $L_3$ on $\mathbb F_3$, the edge set consists of the three positively oriented cyclic progressions:

$$
E(L_3) = \lbrace (0, 1, 2),\quad (1, 2, 0),\quad (2, 0, 1) \rbrace
$$

(so its reflexive closure $E^\bullet(L_3) = E(L_3) \cup \Delta_{\mathbb F_3}$ has six triples). Keeping the coordinate order fixed in the strong product is essential: symmetrizing $E(L_3)$ collapses $L_3$ to the capset hypergraph $C_3$. The problem was raised by Vsevolod (Seva) Lev and recorded as the first question of Ben Green's *100 Open Problems* (Problem 17).

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower | `> 2.607912997` | Pending migration | Exact capset transfer $L^8 \ge 189\thinspace\Theta(C_3)^3$ (`2027-01-01-seva-lev`; `> 2.607912633` from Lean 4 $\Theta(C_3) > 2.24540232$; migration pending) |
| Lower (pair-sum transfer) | `> 2.595420382` | Elementary + Lean 4 | $\Theta(L_3) \ge \sqrt{3\thinspace\Theta(C_3)}$ combined with [`Shannon.capset_record`](../../formalizations/capset-sunflower/Challenge.lean#L53) |
| Upper (exponential base) | `≤ 3` | Trivial ambient bound | No exponential saving below $3^n$ is known |
| Upper (density) | $o(3^n)$ | Literature | Density Hales–Jewett (Furstenberg–Katznelson, 1991; quantitative $O(3^n / (\log^* n)^c)$, Polymath 2012) |

### How the bounds are proved

Mapping each pair of coordinates $(a, b) \in \mathbb F_3^2$ to its sum $a + b$ sends any nonzero binary pair $(d_1, d_2) \in \lbrace 0, 1 \rbrace^2 \setminus \lbrace (0, 0) \rbrace$ to a nonzero sum in $\mathbb F_3$. Pulling back a capset in $\mathbb F_3^n$ therefore gives $r_{L_3}(2n) \ge 3^n r_3(\mathbb F_3^n)$ and hence $\Theta(L_3) \ge \sqrt{3\thinspace\Theta(C_3)} > 2.595420$.

The stronger transfer $\Theta(L_3)^8 \ge 7 \cdot 3^3\thinspace\Theta(C_3)^3 = 189\thinspace\Theta(C_3)^3$ (`2027-01-01-seva-lev`, strictly beating $\sqrt{3\thinspace\Theta(C_3)}$ whenever $\Theta(C_3) < 7/3$) splits each 8-trit block into $(a, b) \in (\mathbb F_3^4)^2$ via two linear maps $A(a, b) = (\sum a_j, \sum b_j) \in \mathbb F_3^2$ and $B(a, b) = p(a) + p(b) \in \mathbb F_3^3$, where $p(a) = (a_4 - a_1, a_4 - a_2, a_4 - a_3)$. Any nonzero binary vector with $A(d) = 0$ maps under $B$ into $D = \pm(\lbrace 0, 1 \rbrace^3 \setminus \lbrace 0 \rbrace)$. Deleting two points from $\mathbb F_3^2$ leaves a 21-point set $S \subset \mathbb F_3^3$ with a balanced 3-coloring in which every line in $S$ with direction in $D$ sees all three colors. Constraining $A$-blocks to a capset in $\mathbb F_3^{2N}$ and $B$-colors to a capset in $\mathbb F_3^N$ gives $r_{L_3}(8N) \ge 189^N r_3(\mathbb F_3^{2N})\thinspace r_3(\mathbb F_3^N)$.

On the upper side, slice rank alone cannot yield an exponential saving below $3^n$: the uniform distribution on the six triples of the reflexive closure $E^\bullet(L_3) = E(L_3) \cup \Delta_{\mathbb F_3}$ has uniform marginals on $\mathbb F_3$ (equivalently, the support is tight under the injective role labellings $\alpha = (0, 1, 3)$, $\beta = (0, 2, -1)$, $\gamma = (0, -3, -2)$, which sum to zero on every triple in $`E^\bullet(L_3)`$), so the asymptotic slice rank is $3$.

### Connections and transfers

- **Capset relation:** Every capset in $\mathbb F_3^n$ is $L_3$-free, and the transfers $\Theta(L_3) \ge \sqrt{3\thinspace\Theta(C_3)}$ and $\Theta(L_3)^8 \ge 189\thinspace\Theta(C_3)^3$ lift [capset](../capsets.md) lower bounds directly to $L_3$.
- **Restricted-difference threshold:** Conlon–Fox–Pham (2026) extended slice rank to prove exponential upper bounds for $S^n$-difference 3-APs in $\mathbb F_q^n$ whenever $0 \in S$ and $|S| > (q + 1)/2$; $L_3$ ($q = 3, |S| = 2$) sits at the exact excluded boundary.
- **Open problem:** [Conjecture 2.5](../../OPEN_PROBLEMS.md#conjecture-25-seva-lev-binary-difference-3-aps) asks whether $\Theta(L_3) < 3$.

## History

### Lower bounds
- **Small dimensions & elementary lifts:** In dimension $n = 2$, $\alpha(L_3^2) = 6$ (e.g., $\lbrace (0,0),(0,2),(1,1),(1,2),(2,0),(2,1) \rbrace$), giving $\Theta(L_3) \ge \sqrt{6} \approx 2.44949$. Pulling back capsets via coordinate pair sums gives $\Theta(L_3) \ge \sqrt{3\thinspace\Theta(C_3)}$ (`> 2.595420` with the current Lean 4 capset bound).
- **This project (Jan 2027):** An 8-coordinate linear-map and 21-point coloring transfer proved $\Theta(L_3)^8 \ge 189\thinspace\Theta(C_3)^3$, reaching **`> 2.607912997`** (`> 2.607912633` from the Lean 4 capset bound; migration to this repository pending).

### Upper bounds
- **Furstenberg–Katznelson (1991) & Polymath (2012):** The density Hales–Jewett theorem implies $r_{L_3}(n) = o(3^n)$ (every ternary combinatorial line is a binary-difference progression, so every $L_3$-free set is combinatorial-line-free; quantitative DHJ gives $`O(3^n / (\log^* n)^c)`$).
- **Green (*100 Open Problems*, Problem 17):** Highlighted Lev's question of whether $r_{L_3}(n) \le (3 - \varepsilon)^n$ and asked the companion counting question of whether every density-$`\alpha`$ subset of $\mathbb F_3^n$ contains $\gg_\alpha 6^n$ binary-difference 3-APs.
- **Bhangale–Khot–Minzer (2023):** Proved effective density bounds $O_p(p^n / (\log\log\log n)^c)$ for $`\{0, 1, 2\}^n`$-difference 3-APs in $\mathbb F_p^n$ (`arXiv:2308.06600`).
- **Conlon–Fox–Pham (May 2026):** Proved exponential slice-rank upper bounds $q^{(1 - \varepsilon_q)n}$ for $S^n$-difference 3-APs in $\mathbb F_q^n$ whenever $|S| > (q + 1)/2$ (`arXiv:2605.13628`), isolating $q = 3, S = \lbrace 0, 1 \rbrace$ as the minimal boundary case.
- **Costa (Dec 2026):** Resolved the counting companion question (Green's Problem 17, part 2, extending Shahab's $q = 3$ bound to all odd prime powers $q$ and $0 \in S$ with $|S| \ge 2$), showing every density-$`\alpha`$ subset of $\mathbb F_3^n$ contains $\gg_\alpha 6^n$ binary-difference 3-APs (`arXiv:2612.39308`).

## References

- H. Furstenberg and Y. Katznelson, *A density version of the Hales–Jewett theorem*, J. Anal. Math. 57 (1991), 64–119.
- D. H. J. Polymath, *A new proof of the density Hales–Jewett theorem*, Ann. of Math. 175 (2012), 1283–1327 ([arXiv:0910.3926](https://arxiv.org/abs/0910.3926)).
- B. Green, *100 Open Problems* (Problem 17, attributing the binary-difference question to V. Lev).
- A. Bhangale, S. Khot, and D. Minzer, *Effective Bounds for Restricted $`3`$-Arithmetic Progressions in* $\mathbb F_p^n$, Discrete Anal. (2024) ([arXiv:2308.06600](https://arxiv.org/abs/2308.06600)).
- D. Conlon, J. Fox, and H. T. Pham, *A note on arithmetic progressions with restricted differences* (May 2026), [arXiv:2605.13628](https://arxiv.org/abs/2605.13628).
- S. Costa, *Same-set hitting for three positions* (Dec 2026), [arXiv:2612.39308](https://arxiv.org/abs/2612.39308).

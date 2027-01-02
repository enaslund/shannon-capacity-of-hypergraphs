# Seva Lev's $`\{0, 1\}`$-Difference 3-APs in $\mathbb F_3^n$ ($L_3$)

[All problems](../../CONTENTS.md) · [Lean statements](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean) · [Proof guide](../../formalizations/seva-lev-f3/README.md) · [Open problems](../../OPEN_PROBLEMS.md)

## Problem

Let $r_{L_3}(n)$ be the maximum size of a subset $A \subseteq \mathbb F_3^n$ containing no three-term arithmetic progression with nonzero **binary** common difference—i.e., no $x, x + d, x + 2d \in A$ with

$$
d \in \lbrace 0, 1 \rbrace^n \setminus \lbrace 0 \rbrace.
$$

By Cartesian products and Fekete's lemma, the asymptotic growth rate $\Theta(L_3) = \lim_{n \to \infty} r_{L_3}(n)^{1/n} = \sup_{n \ge 1} r_{L_3}(n)^{1/n}$ exists (formalized in [`Shannon.seva_lev_growth`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L108-L109)).

As an **ordered capacity 3-graph** $L_3$ on $\mathbb F_3$, the edge set consists of the three positively oriented cyclic progressions:

$$
E(L_3) = \lbrace (0, 1, 2),\quad (1, 2, 0),\quad (2, 0, 1) \rbrace
$$

(so its reflexive closure $E^\bullet(L_3) = E(L_3) \cup \Delta_{\mathbb F_3}$ has six triples; [`Shannon.isCode_iff_levFree`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L104-L105) equates $L_3$-codes with injectively indexed $L_3$-free subsets of $\mathbb F_3^n$). Keeping the coordinate order fixed in the strong product is essential: symmetrizing $E(L_3)$ collapses $L_3$ to the capset hypergraph $C_3$. The problem was raised by Vsevolod (Seva) Lev and recorded as the first question of Ben Green's *100 Open Problems* (Problem 17).

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower (expanded design + Lean 4 capsets) | `> 2.60900157` | Lean 4 (two bundles) | [`Shannon.seva_lev_design_short`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L175-L176) + [`Shannon.capset_record`](../../formalizations/capset-sunflower/Challenge.lean#L53) ($\Theta(C_3) > 2.24540232$) |
| Lower (conditional on $\Theta(C_3) \ge 2.2454031561$) | `> 2.60900193` | Lean 4 (conditional) | [`Shannon.seva_lev_design_decimal`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L179-L180), [`Shannon.large_seva_lev_free_of_cap`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L183-L185) |
| Lower (unconditional, 112-cap) | `> 2.58729124` | Lean 4 | [`Shannon.seva_lev_unconditional`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L157), [`Shannon.large_seva_lev_free`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L160-L162) (via [`seva_lev_hill`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L154)) |
| Lower (8-coord / pair-sum transfers) | `> 2.60791299` / `> 2.595420382` | Lean 4 | [`Shannon.seva_lev_transfer`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L85), [`Shannon.seva_lev_basic_decimal`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L167-L168), [`Shannon.seva_lev_pair_transfer`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L98) |
| Upper (exponential base) | `≤ 3` | Trivial ambient bound | No exponential saving below $3^n$ is known |
| Upper (density) | $o(3^n)$ | Literature | Density Hales–Jewett (Furstenberg–Katznelson, 1991; quantitative $O(3^n / (\log^* n)^c)$, Polymath 2012) |

### Key formulas

The [Lean 4 bundle](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean) proves direct finite and asymptotic transfers from [capsets](../capsets.md) $C_3$ and [3-sunflowers](../3-sunflowers.md) $\mathrm{SF_3}$.

**Pair-sum and eight-coordinate transfers** ([`seva_lev_pair_transfer`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L98), [`seva_lev_pair_finite`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L101), [`seva_lev_transfer`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L85), [`seva_lev_finite`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L89)):

$$
\Theta(L_3)^2 \ge 3\thinspace\Theta(C_3), \qquad r_{L_3}(2n) \ge 3^n\thinspace r_3(\mathbb F_3^n),
$$

$$
\Theta(L_3)^8 \ge 189\thinspace\Theta(C_3)^3, \qquad r_{L_3}(8n) \ge 189^n\thinspace r_3(\mathbb F_3^{2n})\thinspace r_3(\mathbb F_3^n).
$$

**Weighted binary sunflower transfer** ([`seva_lev_sunflower`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L114-L117)): writing $S(z) = \Theta(\mathrm{SF_3}; 1, z)$ for the weighted capacity of $\mathrm{SF_3}$ (doubled letter weight $1$, singleton weight $z > 0$), for every $z > 0$,

$$
\Theta(L_3) \ge \min\left\lbrace \bigl(27\thinspace\Theta(C_3)^3(6 S(z) + 1)\bigr)^{1/8},\quad \bigl(9\thinspace\Theta(C_3)^2(1 + 2 S(z)/z)\bigr)^{1/6} \right\rbrace,
$$

paired with the ten-mask self-substitution and 998-word expanded design ([`seva_lev_ten_masks`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L124-L125), [`seva_lev_expanded_design`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L132-L133)):

$$
S(z)^6 \ge S(10 z^3), \qquad S(z)^{18} \ge 786 z^{14} + 212 z^{12}.
$$

### How the bounds are proved

All 23 theorems are proved over Mathlib alone in [formalizations/seva-lev-f3/](../../formalizations/seva-lev-f3/README.md), with the capset capacity definitionally equal to the one in [formalizations/capset-sunflower/](../../formalizations/capset-sunflower/):

1. **Pair-sum transfer:** Mapping each pair of coordinates $(a, b) \in \mathbb F_3^2$ to $a + b$ sends any nonzero binary pair $(d_1, d_2) \in \lbrace 0, 1 \rbrace^2 \setminus \lbrace (0, 0) \rbrace$ to a nonzero sum in $\mathbb F_3$, giving $r_{L_3}(2n) \ge 3^n r_3(\mathbb F_3^n)$ and $\Theta(L_3) \ge \sqrt{3\thinspace\Theta(C_3)}$ (`> 2.595420382` with `capset_record`).
2. **Eight-coordinate transfer:** Splitting each 8-trit block into $(a, b) \in (\mathbb F_3^4)^2$ via $A(a, b) = (\sum a_j, \sum b_j) \in \mathbb F_3^2$ and $B(a, b) = p(a) + p(b) \in \mathbb F_3^3$ with $p(a) = (a_4 - a_1, a_4 - a_2, a_4 - a_3)$ sends any nonzero binary $d$ with $A(d) = 0$ into $D = \pm(\lbrace 0, 1 \rbrace^3 \setminus \lbrace 0 \rbrace)$. A balanced 3-coloring on a 21-point subset $S \subset \mathbb F_3^3$ in which every line with direction in $D$ sees all three colors constructs an $L_3$-free set of exact size $189^n |U||W|$ from any capsets $U \subseteq \mathbb F_3^{2n}, W \subseteq \mathbb F_3^n$ ([`seva_lev_blocks`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L93-L95)), giving $\Theta(L_3)^8 \ge 189\thinspace\Theta(C_3)^3$ (`> 2.60791299` for $\Theta(C_3) \ge 2.2454031561$, [`seva_lev_basic_decimal`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L167-L168)).
3. **Weighted binary substitution and expanded design:** Replacing the flat 21-point choice by a weighted binary sunflower alphabet $S(z)$ and slicing over the residual binary word proves `seva_lev_sunflower`. Iterating the ten pairwise-intersecting triples on six points ([`seva_lev_ten_words`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L120-L121)) four times gives $10^{40} z^{81} \le S(z)^{1296}$ ([`seva_lev_four_rounds`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L136-L137), yielding `> 2.60879463` in [`seva_lev_ten_decimal`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L171-L172)). Composing three rounds of the ten-mask substitution with the 18-coordinate, 998-word expanded design ([`seva_lev_design_words`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L128-L129), [`seva_lev_combined`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L140-L141)) gives the rational transfer criterion [`seva_lev_design_transfer`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L145-L149). Feeding in the self-contained 112-point Hill cap in $\mathbb F_3^6$ ([`seva_lev_hill`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L154)) proves $\Theta(L_3) > 2.58729124$ unconditionally ([`seva_lev_unconditional`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L157)); feeding in $\Theta(C_3) \ge 2.24540232$ from [capset-sunflower](../../formalizations/capset-sunflower/) proves $\Theta(L_3) > 2.60900157$ ([`seva_lev_design_short`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L175-L176)), and feeding in $\Theta(C_3) \ge 2.2454031561$ proves $\Theta(L_3) > 2.60900193$ ([`seva_lev_design_decimal`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L179-L180)).

On the upper side, slice rank alone cannot yield an exponential saving below $3^n$: the uniform distribution on the six triples of the reflexive closure $E^\bullet(L_3) = E(L_3) \cup \Delta_{\mathbb F_3}$ has uniform marginals on $\mathbb F_3$ (equivalently, the support is tight under the injective role labellings $\alpha = (0, 1, 3)$, $\beta = (0, 2, -1)$, $\gamma = (0, -3, -2)$, which sum to zero on every triple in $`E^\bullet(L_3)`$), so the asymptotic slice rank is $3$.

### Connections and transfers

- **Capset and sunflower transfers:** Every capset in $\mathbb F_3^n$ is $L_3$-free, and [`seva_lev_design_transfer`](../../formalizations/seva-lev-f3/SevaLev/Challenge.lean#L145-L149) turns any [capset](../capsets.md) lower bound directly into an $L_3$ lower bound using only rational arithmetic.
- **Restricted-difference threshold:** Conlon–Fox–Pham (2026) extended slice rank to prove exponential upper bounds for $S^n$-difference 3-APs in $\mathbb F_q^n$ whenever $0 \in S$ and $|S| > (q + 1)/2$; $L_3$ ($q = 3, |S| = 2$) sits at the exact excluded boundary.
- **Open problem:** [Conjecture 2.5](../../OPEN_PROBLEMS.md#conjecture-25-seva-lev-binary-difference-3-aps) asks whether $\Theta(L_3) < 3$.

## History

### Lower bounds
- **Small dimensions & elementary lifts:** In dimension $n = 2$, $\alpha(L_3^2) = 6$ (e.g., $\lbrace (0,0),(0,2),(1,1),(1,2),(2,0),(2,1) \rbrace$), giving $\Theta(L_3) \ge \sqrt{6} \approx 2.44949$. Pulling back capsets via coordinate pair sums gives $\Theta(L_3) \ge \sqrt{3\thinspace\Theta(C_3)}$ (`> 2.595420382` with the current Lean 4 capset bound).
- **This repository (Jan 2027, Lean 4):** Formalized 23 theorems in [formalizations/seva-lev-f3/](../../formalizations/seva-lev-f3/), proving the finite and asymptotic transfers $L^2 \ge 3 C$ and $L^8 \ge 189 C^3$, the weighted binary sunflower transfer with the 10-mask substitution and 998-word expanded design, the unconditional bound **`> 2.58729124`** (from the 112-point Hill cap), **`> 2.60900157`** from the Lean 4 capset bound $\Theta(C_3) > 2.24540232$, and **`> 2.60900193`** conditional on $\Theta(C_3) \ge 2.2454031561$.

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
- E. Naslund, *Progressions with binary differences over the three-element field* (Jan 2027), [formalizations/seva-lev-f3/](../../formalizations/seva-lev-f3/).

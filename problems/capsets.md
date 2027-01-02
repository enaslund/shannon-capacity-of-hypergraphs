# Capsets ($C_3$)

[All problems](../CONTENTS.md) · [Lean statements](../formalizations/capset-sunflower/Challenge.lean) · [Proof guide](../formalizations/capset-sunflower/README.md) · [Tracker](https://teorth.github.io/optimizationproblems/constants/4a.html)

## Problem

A **capset** in $\mathbb F_3^n$ is a subset containing no three distinct collinear points—equivalently, no nonconstant solution to $x + y + z = 0$ (or $x + z = 2y$).

As a symmetric capacity 3-graph $C_3 = (\mathbb F_3, \mathrm{Sym}(0, 1, 2))$, the edges are the non-diagonal triples $(a, b, c)$ with $a + b + c = 0$. Independent sets in the strong power $C_3^{\boxtimes n}$ are precisely capsets in $\mathbb F_3^n$, and the Shannon capacity $\Theta(C_3) = \sup_{n \ge 1} \alpha(C_3^{\boxtimes n})^{1/n} = \lim_{n \to \infty} r_3(\mathbb F_3^n)^{1/n}$ is the exponential growth rate of the largest capset in $\mathbb F_3^n$.

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower | `> 2.24540232` | Lean 4 | [`Shannon.capset_record`](../formalizations/capset-sunflower/Challenge.lean#L53), [`Shannon.large_capsets`](../formalizations/capset-sunflower/Challenge.lean#L56-L58) |
| Lower | `> 2.245403156` | Pending migration | Exact certificate (full precision in [companion calculation](https://github.com/enaslund/lower-bounds-shannon-capacity/blob/448d7395f38d1ab2e45e783231070b02b32a50f2/data/certificates/2026-12-31-cap-union-independent-audit/REPORT.md)) |
| Upper | `< 2.755104614` ($G$) | Lean 4 & Literature | [`Shannon.Complete.upper_three`](../formalizations/complete-graph/CompleteGraph/Ternary.lean#L102), [`ternary_exact`](../formalizations/complete-graph/CompleteGraph/Ternary.lean#L94); Ellenberg–Gijswijt (2017); zero-Mathlib Lean 4 $2.755105$: Donahue (2026) |

Here $G = \min_{t > 0} (1 + t + t^2) t^{-2/3} = \frac{3}{8}\sqrt[3]{207 + 33\sqrt{33}} \approx 2.755104613\ldots$.

### How the bounds are proved

The lower bound uses **quotient recursion** over a single multiplicative valuation $V$ with $V(C_3) = \Theta(C_3)$. Partitioning codewords into blocks and indexing blocks by an outer quotient hypergraph yields weighted capacity inequalities; for instance, a single seven-coordinate construction already turns $\Theta(\mathrm{SF_3}) \ge 3/2$ into $\Theta(C_3)^7 \ge 268$ ($\Theta(C_3) > 2.222$).

The [capset and sunflower project](../formalizations/capset-sunflower/README.md) combines 1,007 weighted comparisons across $C_3$, $\mathrm{SF_3}$, and $A_2$. They use translated blocks, cuts of binary flags, a recurrence on the Fano plane, and parity classes on up to 63 sites. Lean checks a rational certificate that rules out $\Theta(C_3) \le 2.24540232$. An earlier bundle ([2026-12-28](../formalizations/2026-12-28-capset-sunflower-bound/)) proves `> 2.2453769` together with the explicit sunflower transfer below.

The upper bound $r_3(\mathbb F_3^n) \le 3 G^n$ is the Ellenberg–Gijswijt polynomial / slice-rank bound (sharpened by a $1/\sqrt{n}$ factor by Jiang, 2021).

### Connections and transfers

- **Sunflower-to-capset transfer (Lean 4):** [`Shannon.capset_transfer`](../formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean#L62) proves $\Theta(C_3)^7 \ge 192\thinspace\Theta(\mathrm{SF_3}) - 32 + \frac{6}{\Theta(\mathrm{SF_3}) - 1}$.
- **Capflower transfers (Lean 4):** [`capflower_parabola`](../formalizations/capflower/Capflower/Challenge.lean#L104) ($3\thinspace\Theta(CF) \le \Theta(C_3)^2$) and [`capflower_square`](../formalizations/capflower/Capflower/Challenge.lean#L124-L125) ($729\thinspace\Theta(C_3) < 728\thinspace\Theta(CF)^2$); see [capflower.md](capflower.md).
- **3-term APs:** $C_3$ is the $p = 3$ symmetric special case of [3-term arithmetic progressions](3-term-aps/torus-and-large-p.md) ($x + z = 2y$ in $\mathbb F_p^n$).
- **Key thresholds:** Whether $\Theta(C_3) \ge 9/4 = 2.25$ and $\Theta(C_3) < 2.4$ (in particular $\Theta(C_3) < G$) remain open ([Conjecture 1.1](../OPEN_PROBLEMS.md#conjecture-11-capsets); see also [Question 4.2](../OPEN_PROBLEMS.md#question-42-supermultiplicativity-of-capsets-and-sunflowers)).

## History

### Lower bounds
- **Exact low-dimensional caps (1970–2008):** Pellegrino (1970) proved $r_3(\mathbb F_3^4) = 20$ ($20^{1/4} \approx 2.1147$); Edel–Ferret–Landjev–Storme (2002) proved $r_3(\mathbb F_3^5) = 45$ ($45^{1/5} \approx 2.1411$); Potechin (2008) proved $r_3(\mathbb F_3^6) = 112$ ($112^{1/6} \approx 2.1955$).
- **Calderbank–Fishburn (1994):** Introduced recursive product constructions achieving $\Theta(C_3) > 2.210147$.
- **Edel (2004):** Generalized product caps using admissible sets and a 480-cap to reach $\Theta(C_3) > 2.217389$, standing for 18 years.
- **Tyrrell (2023):** Extended Edel's admissible-set searches to reach $\Theta(C_3) > 2.218021$.
- **LLM-guided admissible-set search (2024–2025):** Google DeepMind's FunSearch (Romera-Paredes et al., 2024) evolved larger symmetric admissible sets to reach `> 2.2202`, refined to `≥ 2.2203` by $X$-evolve (Zhai et al., 2025).
- **Naslund (2024):** Reached $\Theta(C_3) > 2.2208$ via Shannon-capacity methods (cited in Elsholtz–Proske–Sauermann, 2024).
- **Hametner–Tyrrell (2026):** Proved that no fixed finite capset achieves $\Theta(C_3)$ by direct products alone.
- **Lu (Nov–Dec 2026) & AI-assisted / Lean 4 refinements:** Lu introduced two-color recursion with closed-walk synchronization (`> 2.2292`, Nov 2026) and five-leaf chains with a common linear quotient (`> 2.230431461`, Dec 2026, also proving $r_3(n)/\Theta(C_3)^n < 1 - 1.18346 \cdot 10^{-13}$ for all $n \ge 1$). Community AI-assisted and Lean 4 refinements on Lu's two constructions pushed them to `> 2.229716` (v1) and `> 2.23043236` (v2); see [`teorth/optimizationproblems` Entry 4a](https://teorth.github.io/optimizationproblems/constants/4a.html) for the complete leaderboard.
- **This repository (Dec 2026 – Jan 2027)** Quotient recursion jumped past the Lu lineage to Lean 4 kernel-checked bounds of `> 2.2453769` (Dec 28), `> 2.245402145` (Dec 31), and **`> 2.24540232`** (Jan 1).

### Upper bounds
- **Brown–Buhler (1982):** First density theorem, $r_3(\mathbb F_3^n) = o(3^n)$ (see also Frankl–Graham–Rödl, 1987).
- **Meshulam (1995):** Fourier-analytic Roth bound $r_3(\mathbb F_3^n) = O(3^n / n)$.
- **Bateman–Katz (2012):** Improved to $O(3^n / n^{1 + \varepsilon})$ for an absolute constant $\varepsilon > 0$.
- **Ellenberg–Gijswijt (2017):** Extending Croot–Lev–Pach (2017) (and reformulated via slice rank by Tao, 2016), proved $r_3(\mathbb F_3^n) \le 3 G^n$ with $G \approx 2.755104613\ldots$ (sharp decimal ceiling $3 \cdot 2.755105^n$ formalized in zero-Mathlib Lean 4 by Donahue, Dec 2026).
- **Jiang (2021):** Saved a subexponential factor of $\sqrt{n}$, giving $O(G^n / \sqrt{n})$.

## References

- G. Pellegrino, *Sul massimo ordine delle calotte in* $S_{4,3}$, Matematiche (Catania) 25 (1970), 149–157.
- T. C. Brown and J. P. Buhler, *A density version of a geometric Ramsey theorem*, J. Combin. Theory Ser. A 32 (1982), 20–34.
- A. R. Calderbank and P. C. Fishburn, *Maximal three-independent subsets of* $\lbrace 0, 1, 2 \rbrace^n$, Des. Codes Cryptogr. 4 (1994), 203–211.
- R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*, J. Combin. Theory Ser. A 71 (1995), 168–172.
- Y. Edel, S. Ferret, I. Landjev, and L. Storme, *The classification of the largest caps in* $\mathrm{AG}(5,3)$, J. Combin. Theory Ser. A 99 (2002), 95–110.
- Y. Edel, *Extensions of generalized product caps*, Des. Codes Cryptogr. 31 (2004), 5–14.
- A. Potechin, *Maximal caps in* $\mathrm{AG}(6,3)$, Des. Codes Cryptogr. 46 (2008), 243–259.
- M. Bateman and N. H. Katz, *New bounds on cap sets*, J. Amer. Math. Soc. 25 (2012), 585–613 ([arXiv:1101.5851](https://arxiv.org/abs/1101.5851)).
- E. Croot, V. F. Lev, and P. P. Pach, *Progression-free sets in $`\mathbb{Z}_4^n`$ are exponentially small*, Ann. of Math. 185 (2017), 331–337 ([arXiv:1605.01506](https://arxiv.org/abs/1605.01506)).
- J. S. Ellenberg and D. Gijswijt, *On large subsets of $`\mathbb F_q^n`$ with no three-term arithmetic progression*, Ann. of Math. 185 (2017), 339–343 ([arXiv:1605.09223](https://arxiv.org/abs/1605.09223)).
- Z. Jiang, *Improved explicit upper bounds for the Cap Set Problem* (2021), [arXiv:2103.06481](https://arxiv.org/abs/2103.06481).
- F. Tyrrell, *New lower bounds for cap sets*, Discrete Anal. (2023), Paper No. 20 ([arXiv:2209.10045](https://arxiv.org/abs/2209.10045)).
- C. Elsholtz, L. Proske, and L. Sauermann, *New lower bounds for three-term progression free sets in* $\mathbb F_p^n$ (2024), [arXiv:2401.12802](https://arxiv.org/abs/2401.12802).
- B. Romera-Paredes et al. (Google DeepMind), *Mathematical discoveries from program search with large language models*, Nature 625 (2024), 468–475.
- Y. Zhai et al., *$`X`$-evolve: Solution space evolution powered by large language models* (2025), [arXiv:2508.07932](https://arxiv.org/abs/2508.07932).
- P. Hametner and F. Tyrrell, *Beating product constructions for linear equations over finite fields* (2026), [arXiv:2606.12194](https://arxiv.org/abs/2606.12194).
- Z. Lu, *A Constructive Lower Bound for the Growth Constant of Ternary Cap Sets* (Nov–Dec 2026), [arXiv:2611.30110](https://arxiv.org/abs/2611.30110).
- A. S. Donahue, *Ellenberg–Gijswijt Cap-Set Formalization, Torus-Reducible Decay, and Higher-Class Unitriangular Slice-Rank Bounds in Zero-Mathlib Lean 4* (Dec 2026), [PALOMAR-2026-12-19-000037](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000037&version=1).
- Community AI-assisted & Lean 4 tracker: [`teorth/optimizationproblems` Entry 4a](https://teorth.github.io/optimizationproblems/constants/4a.html) (Palomar-archived Lean 4 builds include [Du](https://github.com/PalomarArchive/math-optimization-problems--c4a-cap-set-constant--912c9b2c059a), [Wu](https://github.com/PalomarArchive/deletfsi--cap-set-growth-constant--adb9994da22f), and finite-dimensional caps in [truth-mines](https://github.com/PalomarArchive/truth-mines--affine-cap-set-bounds--3341761d186a)).

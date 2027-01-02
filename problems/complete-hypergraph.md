# Complete 3-Uniform Hypergraphs ($K_n^{(3)}$)

[All problems](../CONTENTS.md) · [Lean entry point](../formalizations/complete-graph/CompleteGraph.lean) · [Proof guide](../formalizations/complete-graph/README.md) · [4-vertex case](k4.md)

## Problem

For $n \ge 3$, the **complete 3-uniform hypergraph** $K_n^{(3)}$ is the symmetric capacity 3-graph on $\lbrace 1, \dots, n \rbrace$ whose edges are all triples $(a, b, c)$ with pairwise distinct entries (so its reflexive closure $E^\bullet(K_n^{(3)})$ consists of the totally diagonal triples and the all-distinct triples).

Equivalently, a code in $(K_n^{(3)})^d$ is a set of words over $\lbrace 1, \dots, n \rbrace$ in which every triple of distinct words has at least one coordinate with **exactly two** equal letters—equivalently, a 3-sunflower-free family of $d$-element transversal sets in $[d] \times [n]$. Write $k_n = \Theta(K_n^{(3)}) = \sup_{d \ge 1} \alpha_d(n)^{1/d}$.

## Current bounds

All finite-$`n`$ bounds below are formalized in [formalizations/complete-graph/](../formalizations/complete-graph/) (namespace `Shannon.Complete`), which also certifies explicit strict lower and upper intervals for every $4 \le n \le 512$ ([bounds.csv](../formalizations/complete-graph/bounds.csv); see [k4.md](k4.md) for $K_4^{(3)}$).

| Quantity | Lower bound | Upper bound | Source |
|---|---:|---:|---|
| $K_n^{(3)}$ (general $n \ge 4$) | $> \sqrt{10}\thinspace e^{-9.36(n + 3 + \frac{9}{8}\log(n+6))^{-\log_2 3}}$ | $< (41.9847\thinspace n - 0.1)^{1/3}$ | [`bounds_refined`](../formalizations/complete-graph/CompleteGraph/Results.lean), [`cube_uniform`](../formalizations/complete-graph/CompleteGraph/Results.lean) (this repo) |
| Limit $c_3 = \sup_n k_n = \lim_n k_n$ | $\ge \sqrt{10} \approx 3.162278$ | $< \infty$ | Abbott–Hanson–Sauer (1972) & [`limits`](../formalizations/complete-graph/CompleteGraph.lean) (this repo); finiteness: OpenAI (Nov 2026) |

For large $n$, [`cube_log`](../formalizations/complete-graph/CompleteGraph/Explicit/Log.lean) lowers the asymptotic cubic upper coefficient to `41.852738838`, and for small $n \ge 3$ the scalar bound $k_n \le 1 + 2\sqrt{n - 2}$ also holds. For the four-vertex base case $2.441271042380505 < k_4 < 3.494075659390222$, see [k4.md](k4.md).

### How the bounds are proved

The exact identification with the uniform 3-petal Erdős–Rado sunflower constant $c_3 = \lim_{r \to \infty} M_3(r)^{1/r}$ is proved unconditionally in extended reals by [`limits`](../formalizations/complete-graph/CompleteGraph.lean) (and in $\mathbb{R}$ given any finite uniform bound by `real_limits`):

$$
c_3 = \lim_{r \to \infty} M_3(r)^{1/r} = \sup_{n \ge 1} k_n = \lim_{n \to \infty} k_n = \lim_{\substack{n \to \infty \cr d \to \infty}} \alpha_d(n)^{1/d},
$$

along with strict monotonicity $k_{n+1} > k_n$ and the finite gap $k_n + c_3^{2-n} \le c_3$ for $n \ge 2$.

On the lower side, finite-alphabet quotient constructions and weighted sunflower inputs break past the Pell baseline $1 + \sqrt{2}$ on $K_4^{(3)}$ and track Abbott–Hanson–Sauer's $\sqrt{10}$ envelope across all $n \ge 4$. On the upper side, Clifford matrix pairings sharpen $`K_4^{(3)}`$–$`K_9^{(3)}`$, finite column tests bound $`K_{10}^{(3)}`$–$`K_{25}^{(3)}`$, and an explicit cubic polynomial/matrix argument improves the asymptotic growth rate on finite alphabets from $O(n^{2/3})$ and $O(n^{1/2})$ to $O(n^{1/3})$. Full details and build targets are in the [proof guide](../formalizations/complete-graph/README.md) and [certificate guide](../formalizations/complete-graph/Certificate.md).

### Connections and transfers

- **Four-vertex case ($K_4^{(3)}$):** See [k4.md](k4.md) for the dedicated bounds and transfers ($2\thinspace\Theta(K_4^{(3)}) \le \Theta(C_3)^2$, `sunflower_of_four`).
- **Weighted sunflower cutoff:** $c_3 = \min\lbrace v \ge 1 : \Theta(\mathrm{SF_3}; v, 1) = v \rbrace$ (see [3-sunflowers.md](3-sunflowers.md)).
- **Ordered unique-maximum variant:** The ordered relation $O_n$ satisfies $o_n \le k_n \le (1 + 1/n)^n o_n$ and converges to the same constant $\lim_n o_n = c_3$ (see [ordered-maximum.md](ordered-maximum.md)).
- **Open problem:** Whether $c_3 = \sup_n \Theta(K_n^{(3)}) = \sqrt{10}$ remains open (Conjecture 1.2 in [OPEN_PROBLEMS.md](../OPEN_PROBLEMS.md)).

## History

### Lower bounds
- **Abbott–Hanson–Sauer (1972):** Constructed a 3-sunflower-free family of 10 triples on 6 elements, proving $M_3(r) \ge 10^{r/2 - O(\log r)}$ and hence $c_3 = \sup_n k_n \ge \sqrt{10} \approx 3.162278$.
- **Pell baseline for $K_4^{(3)}$:** Elementary four-letter recursions give $k_4 \ge 1 + \sqrt{2} \approx 2.414214$.
- **This repository (Dec 2026, Lean 4):** Proved `limits` ($\sup_n k_n = c_3$) with strict monotonicity and finite gap $k_n + c_3^{2-n} \le c_3$; broke past $1 + \sqrt{2}$ on $K_4^{(3)}$ (`> 2.441271042`); reached $k_5 > 2.547825615$ and $k_{20} > 3.006669664$; and proved the uniform lower envelope approaching $\sqrt{10}$.

### Upper bounds
- **Erdős–Rado (1960):** Introduced $r$-sunflowers, proved $M_3(k) \le 2^k k!$, and conjectured $M_3(k) \le C^k$.
- **Alon–Shpilka–Umans (2013):** Showed that the Erdős–Rado 3-sunflower conjecture is equivalent to a uniform bound $\Theta(K_n^{(3)}) \le C$ independent of $n$.
- **Naslund–Sawin (2017):** Using a character-theoretic slice-rank method on $(\mathbb{Z}/n\mathbb{Z})^d$, proved the first sublinear polynomial-method bound $k_n \le \frac{3}{2^{2/3}}(n - 1)^{2/3}$ for every $n \ge 3$.
- **Alweiss–Lovett–Wu–Zhang (2020), Rao (2020), Bell–Chueluecha–Warnke (2021), Stoeckl (2022):** Robust/spread sunflower breakthrough improving $M_3(k)$ to $(C \log k)^k$.
- **OpenAI (Nov 2026):** Proved the fixed-petal Erdős–Rado sunflower conjecture ($M_r(k) \le B_r^k$ independent of the ground set, with Lean 4 formalization of the existence of $B_r$), establishing $c_3 = \sup_n k_n < \infty$.
- **This repository (Dec 2026, Lean 4):** Lowered the explicit finite-alphabet polynomial/matrix growth rate to **$O(n^{1/3})$** ($k_n < (41.9847n - 0.1)^{1/3}$, limiting cubic coefficient `41.852738838`), with explicit intervals certified through $n = 512$.

## References

- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. 35 (1960), 85–90.
- H. L. Abbott, D. Hanson, and N. Sauer, *Intersection theorems for systems of sets*, J. Combin. Theory Ser. A 12 (1972), 381–389.
- N. Alon, A. Shpilka, and C. Umans, *On sunflowers and matrix multiplication*, Comput. Complexity 22 (2013), 219–243.
- E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017), e15 ([arXiv:1606.09575](https://arxiv.org/abs/1606.09575)).
- R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*, Ann. of Math. 194 (2021), 795–815 ([arXiv:1908.08483](https://arxiv.org/abs/1908.08483)).
- A. Rao, *Coding for sunflowers*, Discrete Anal. (2020), Paper No. 2 ([arXiv:1909.04774](https://arxiv.org/abs/1909.04774)).
- T. Bell, S. Chueluecha, and L. Warnke, *Note on sunflowers*, Discrete Math. 344 (2021), 112367 ([arXiv:2009.09327](https://arxiv.org/abs/2009.09327)).
- OpenAI, *An exponential bound for sunflowers* (Nov 2026), [github.com/openai/math](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026).

# 3-Sunflowers ($\mathrm{SF_3}$)

[All problems](../CONTENTS.md) · [Lean statements](../formalizations/capset-sunflower/Challenge.lean) · [Proof guide](../formalizations/capset-sunflower/README.md) · [4-Sunflowers](4-sunflowers.md) · [k-Sunflowers](k-sunflowers.md) · [Tracker](https://teorth.github.io/optimizationproblems/constants/49a.html)

## Problem

The **Erdős–Szemerédi 3-sunflower problem** asks for the largest family $\mathcal{F}$ of subsets of $\lbrace 1, \dots, n \rbrace$ containing no **3-sunflower** ($\Delta$-system): three distinct sets $A, B, C \in \mathcal{F}$ with $A \cap B = A \cap C = B \cap C$.

As a symmetric capacity 3-graph $\mathrm{SF_3} = (\lbrace 0, 1 \rbrace, \mathrm{Sym}(1, 0, 0))$ (denoted `S2` in the Lean 4 formalizations), the edges are the partially degenerate triples $(a, b, c)$ with $a + b + c = 1$ (so the reflexive closure $E^\bullet(\mathrm{SF_3}) = E(\mathrm{SF_3}) \cup \Delta$ consists of all triples with $a + b + c \ne 2$). Across indicator vectors in $\mathrm{SF_3}^{\boxtimes n}$, non-diagonal edges with distinct sets forbid 3-sunflowers and partially repeated edges $(A, A, B)$ forbid containments $A \subsetneq B$. Because passing to the largest uniform layer loses at most a factor of $n + 1$, the Shannon capacity $\Theta(\mathrm{SF_3})$ equals the limiting exponential growth rate of ordinary 3-sunflower-free families. For general $k \ge 3$ ($\mathrm{SF}_k$), see [k-sunflowers.md](k-sunflowers.md).

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower | `> 1.58629136` | Lean 4 | [`Shannon.sunflower_record`](../formalizations/capset-sunflower/Challenge.lean#L66), [`Shannon.large_sunflower_free_families`](../formalizations/capset-sunflower/Challenge.lean#L70-L74) |
| Upper | `< 1.850449507` ($1 + Q$) | Literature (Lean 4) | Della Fiore (2026); prefactor $5/4$: Mitchell (2026) |

Here $Q = (1 - 2/(3\sqrt{3}))^{1/3} \approx 0.8504495064\ldots$.

### How the bounds are proved

The lower bound uses **quotient recursion** over a multiplicative valuation $V$ with $V(\mathrm{SF_3}) = \Theta(\mathrm{SF_3})$, encoding sets by the mask of their zero positions so pairwise intersections become pairwise unions. Grouping masks into code-forming blocks produces weighted quotient alphabets—for instance, partitioning 27 masks on six positions into singletons, the full mask, ten triples, and their complements yields a four-letter quotient with weights $(6, 1, 10, 10)$ that can be reused across larger products.

The [capset and sunflower project](../formalizations/capset-sunflower/README.md) combines Solstice and Parhelion product layouts in 4,020 comparisons using 1,977 supporting contacts. Weighted AM–GM and rational logarithm estimates rule out $\Theta(\mathrm{SF_3}) \le 1.58629136$ in Lean. An earlier bundle ([2026-12-28](../formalizations/2026-12-28-capset-sunflower-bound/)) proves `> 1.5860541` alongside the capset transfer.

The upper bound $B_S = 1 + Q$ is proved by Della Fiore (2026) using local polynomial separators, with the prefactor tightened from $(n + 1) B_S^n$ to $\frac{5}{4} B_S^n$ by Mitchell (2026), both formalized in Lean 4.

### Connections and transfers

- **Higher-$`k`$ sunflowers (Lean 4):** [`Shannon.sf_three`](../formalizations/ksunflower-lower/Petals/Challenge.lean#L83) identifies $\mathrm{SF_3}$ with the $k = 3$ specialization of $\mathrm{SF}_k$; see [4-sunflowers.md](4-sunflowers.md) and [k-sunflowers.md](k-sunflowers.md).
- **Capset transfer (Lean 4):** [`Shannon.capset_transfer`](../formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean#L62) gives $\Theta(C_3)^7 \ge 192\thinspace\Theta(\mathrm{SF_3}) - 32 + \frac{6}{\Theta(\mathrm{SF_3}) - 1}$ (see [capsets.md](capsets.md)).
- **Capflower comparisons (Lean 4):** [`sunflower_le_capflower`](../formalizations/capflower/Capflower/Challenge.lean#L107) and [`capflower_lt_sunflower_add_one`](../formalizations/capflower/Capflower/Challenge.lean#L203) give $\Theta(\mathrm{SF_3}) \le \Theta(CF) < \Theta(\mathrm{SF_3}) + 1$ (see [capflower.md](capflower.md)).
- **Complete hypergraphs (Lean 4):** [`Shannon.Complete.limits`](../formalizations/complete-graph/CompleteGraph.lean) identifies the Erdős–Rado constant $c_3 = \sup_n \Theta(K_n^{(3)}) = \min\lbrace v \ge 1 : \Theta(\mathrm{SF_3}; v, 1) = v \rbrace$ (see [complete-hypergraph.md](complete-hypergraph.md)).
- **Open problems:** Asymptotics of $\Theta(\mathrm{SF}_k)$ as $k \to \infty$ ([Conjecture 1.3](../OPEN_PROBLEMS.md#conjecture-13-asymptotics-of-k-sunflowers)), strict separation $\Theta(\mathrm{SF_3}) < \Theta(CF)$ ([Conjecture 1.4](../OPEN_PROBLEMS.md#conjecture-14-sunflowers-vs-capflower)), and supermultiplicativity $\Theta(C_3 \boxtimes \mathrm{SF_3}) > \Theta(C_3)\thinspace\Theta(\mathrm{SF_3})$ ([Question 4.2](../OPEN_PROBLEMS.md#question-42-supermultiplicativity-of-capsets-and-sunflowers)).

## History

### Lower bounds
- **Abbott–Hanson–Sauer (1972) & Abbott–Hanson (1977):** Developed direct-sum and recursive composition constructions for $\Delta$-system-free families on small ground sets.
- **Deuber–Erdős–Gunderson–Kostochka–Meyer (1997):** Constructed 3-sunflower-free families growing faster than $1.551^n$ ($\Theta(\mathrm{SF_3}) > 1.551$), the standard published benchmark for nearly three decades (an unpublished `≥ 1.554` was noted in the Naslund–Sawin 2016 preprint; cf. Frankl–Pach–Pálvölgyi, 2024, and Tang–Zhang, 2025, linking $\Theta(\mathrm{SF_3})$ to Erdős's harmonic LCM-3-free reciprocal-sum problem).
- **AI-assisted & Lean 4 lower-bound waves (Sep–Dec 2026; full leaderboard at [`teorth/optimizationproblems` Entry 49a](https://teorth.github.io/optimizationproblems/constants/49a.html)):**
  - *DEGKM gluing & pendant chains (Sep–Dec 12):* Automated searches and transfer-matrix counts (IRSI, Claude Opus 5.5, Sylla, Koshta, Pinho, Tilley, Röhrig, Sparks, Kawane) pushed glued Sperner blocks from `1.56178` to `> 1.5678696` (Lean 4 and Zenodo certificates).
  - *26-point blocks, weighted erasures & 15-bit automata (Dec 12–23):* Opposite-port 26-point blocks (Du `> 1.570428`, Kawane `> 1.570659`) and weighted erasures (Uyar `> 1.570732`, Kamieth `> 1.570750`) gave way to Kirschenman's 15-bit walk (`> 1.571625`), generalized via multi-state automata (Du, Wright, Tiruviluamala, Gupta, Arifuddin, Kamieth) to `> 1.57169002` in Lean 4 (`PALOMAR-2026-12-22-000021 v2`) and `> 1.57169010` (44 states).
  - *24-point exceptional blocks & multi-joins (Dec 24–28):* Mitchell (`> 1.574007` → `> 1.574260`, Lean 4) and Yamaguchi (`≥ 1.574938`, Lean 4).
- **Quotient recursion in Lean 4 (Dec 2026 – Jan 2027)** This repository's Dec 28 quotient recursion jumped to `> 1.5860541` in Lean 4; direct logarithmic pricing on those comparisons by Mitchell (`> 1.5860586`, Lean 4) and weighted finite-alphabet codes by Yamaguchi (`> 1.5861010`, Lean 4) followed before this repository's Solstice/Parhelion upgrades reached `> 1.5862752` and **`> 1.58629136`** (Jan 1) in Lean 4.

### Upper bounds
- **Erdős–Szemerédi (1978):** Introduced the problem of bounding the largest $k$-sunflower-free family in $2^{[n]}$, gave a sub-$`2^n`$ bound, and conjectured $|\mathcal{F}| \le c_k^n$ with $c_k < 2$.
- **Alon–Shpilka–Umans (2013):** Showed that an exponential upper bound for capsets in $\mathbb F_3^n$ implies the 3-petal Erdős–Szemerédi conjecture.
- **Naslund–Sawin (2017):** Applied the slice-rank / polynomial method directly to prove $|\mathcal{F}| \le 3n \sum_{k \le n/3} \binom{n}{k} \le (3 / 2^{2/3})^{n(1 + o(1))} \approx 1.889882^n$, resolving the 3-petal conjecture explicitly.
- **Bucić–He–Lee (Oct 2026):** Proved the full Erdős–Szemerédi $k$-sunflower conjecture ($\Theta(\mathrm{SF}_k) < 2$ for every fixed $k \ge 3$) in *Proof of the Erdős–Szemerédi sunflower conjecture* ([arXiv:2610.26686](https://arxiv.org/abs/2610.26686)).
- **Della Fiore (Dec 2026):** Proved both the capset reduction $s_3(n) \le (n+1)((1 + \Theta(C_3))/2)^n$ and an unconditional local polynomial separator bound in Lean 4 (`PALOMAR-2026-12-20-000072`), lowering the $k = 3$ base to **$B_S = 1 + (1 - 2/(3\sqrt{3}))^{1/3} \approx 1.8504495064\ldots$**.
- **Mitchell (Dec 2026):** Sharpened Della Fiore's $(n+1) B_S^n$ prefactor to the constant multiplier **$s_3(n) \le \frac{5}{4} B_S^n$** for all $n \ge 1$ (and eventually $< 1.14302\thinspace B_S^n$) in Lean 4 (`PALOMAR-2026-12-25-000027`), with the same limiting base $B_S = 1 + Q$.

## References

- H. L. Abbott, D. Hanson, and N. Sauer, *Intersection theorems for systems of sets*, J. Combin. Theory Ser. A 12 (1972), 381–389.
- H. L. Abbott and D. Hanson, *On finite $`\Delta`$-systems II*, Discrete Math. 17 (1977), 121–126.
- P. Erdős and E. Szemerédi, *Combinatorial properties of systems of sets*, J. Combin. Theory Ser. A 24 (1978), 308–313.
- W. A. Deuber, P. Erdős, D. S. Gunderson, A. V. Kostochka, and A. G. Meyer, *Intersection statements for systems of sets*, J. Combin. Theory Ser. A 79 (1997), 118–132.
- N. Alon, A. Shpilka, and C. Umans, *On sunflowers and matrix multiplication*, Comput. Complexity 22 (2013), 219–243.
- E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017), e15 ([arXiv:1606.09575](https://arxiv.org/abs/1606.09575)).
- P. Frankl, J. Pach, and D. Pálvölgyi, *Odd-sunflowers*, J. Combin. Theory Ser. A 206 (2024), 105889 ([arXiv:2310.16701](https://arxiv.org/abs/2310.16701)).
- Q. Tang and S. Zhang, *Harmonic LCM patterns and sunflower-free capacity* (2025), [arXiv:2512.20055](https://arxiv.org/abs/2512.20055).
- M. Bucić, F. He, and H. Lee, *Proof of the Erdős–Szemerédi sunflower conjecture* (Oct 2026), [arXiv:2610.26686](https://arxiv.org/abs/2610.26686).
- S. Della Fiore, *Improved bounds for the Erdős–Szemerédi sunflower problem* (Dec 2026), DOI: [10.5281/zenodo.25411724](https://doi.org/10.5281/zenodo.25411724) · [PALOMAR-2026-12-20-000072](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000072&version=1) · Lean 4: [stedellafiore/sunflower-lean](https://github.com/PalomarArchive/stedellafiore--sunflower-lean--3ceb65aa3015).
- C. Mitchell, *Finite and asymptotic bounds for families avoiding sunflowers* (Dec 2026), [PALOMAR-2026-12-25-000027](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000027&version=1) · Lean 4: [SproutSeeds/sunflower-lean](https://github.com/PalomarArchive/SproutSeeds--sunflower-lean--d179b7ba1e9a); and lower-bound preprints DOI: [10.5281/zenodo.25586311](https://doi.org/10.5281/zenodo.25586311), [10.5281/zenodo.25673904](https://doi.org/10.5281/zenodo.25673904), and [10.5281/zenodo.25736428](https://doi.org/10.5281/zenodo.25736428).
- Selected Dec 2026 Zenodo / Palomar Lean 4 milestones: R. F. Tilley Jr. ([10.5281/zenodo.24405229](https://doi.org/10.5281/zenodo.24405229)), R. R. Kawane ([10.5281/zenodo.25132853](https://doi.org/10.5281/zenodo.25132853), [10.5281/zenodo.25244557](https://doi.org/10.5281/zenodo.25244557)), A. Uyar ([10.5281/zenodo.25246624](https://doi.org/10.5281/zenodo.25246624)), G. Du ([PALOMAR-2026-12-16-000034](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000034&version=2)), F. Kamieth ([10.5281/zenodo.25523940](https://doi.org/10.5281/zenodo.25523940), [PALOMAR-2026-12-22-000021](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000021&version=2)), and N. Yamaguchi ([copull-ai/proofs](https://github.com/copull-ai/proofs/tree/d259f5f6559ee3c3d094f243cd442639eeca72f8/certificates/sunflower-capacity)).
- Community AI-assisted & Lean 4 tracker: [`teorth/optimizationproblems` Entry 49a](https://teorth.github.io/optimizationproblems/constants/49a.html).

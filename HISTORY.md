# History

Chronological log of repository releases, catalogue additions, and Lean 4 formalization bundles. For the mathematical timeline of each constant, see the `History` section of its page in [`problems/`](problems/).

## 2027-01-02
- Renamed [problems/3-sunflowers.md](problems/3-sunflowers.md), created [problems/4-sunflowers.md](problems/4-sunflowers.md) and [problems/k-sunflowers.md](problems/k-sunflowers.md), and added [formalizations/ksunflower-lower/](formalizations/ksunflower-lower/) (14 Lean 4 theorems proving $`\Theta(\mathrm{SF}_k) \ge \Theta^{\mathrm{frac}}(\mathrm{SF}_k) \ge 2 - 1/k - 1000/k^{3/2}`$, $`\lim_{k \to \infty} k(2 - \Theta^{\mathrm{frac}}(\mathrm{SF}_k)) = 1`$, $`\limsup_{k \to \infty} k(2 - \Theta(\mathrm{SF}_k)) \le 1`$, $`S^{\mathrm{frac}}_k(u, v) \le \max\{u, u + v - u/k\}`$, $`\Theta(\mathrm{SF}_4) > 1.65372`$, $`\Theta(\mathrm{SF}_5) > 1.72643`$, and $`\Theta(\mathrm{SF_3}) = \Theta(S_2)`$).
- Added end-to-end Lean 4 formalization bundles for $\mathrm{Cyclic_3}$ and Seva Lev's binary-difference 3-APs and updated [problems/cyclic3.md](problems/cyclic3.md), [problems/3-term-aps/seva-lev-f3.md](problems/3-term-aps/seva-lev-f3.md), and [CONTENTS.md](CONTENTS.md):
  - [formalizations/cyclic3/](formalizations/cyclic3/) ($\Theta(\mathrm{Cyclic_3}) > 1.902864213691959$, 19 theorems including `cyclic3_record` `> 1.902864213689987`, $\sqrt{3}$, $6^{1/3}$, $(9 + 18\sqrt{2 + \sqrt{2}})^{1/6}$, `valuation_lemma`, `three_arm_identity`, `slope_inequality`, 15-word translates, and `cyclic3_recursion`)
  - [formalizations/seva-lev-f3/](formalizations/seva-lev-f3/) (23 Mathlib-only theorems proving $\Theta(L_3)^2 \ge 3\thinspace\Theta(C_3)$, $\Theta(L_3)^8 \ge 189\thinspace\Theta(C_3)^3$, the weighted binary sunflower transfer, unconditional $\Theta(L_3) > 2.58729124$ from the 112-point Hill cap, $\Theta(L_3) > 2.60900157$ from $\Theta(C_3) \ge 2.24540232$, and $\Theta(L_3) > 2.60900193$ from $\Theta(C_3) \ge 2.2454031561$)
- Added four end-to-end Lean 4 formalization bundles for 4-term and 5-term arithmetic progressions, updated [problems/4-term-aps/f5.md](problems/4-term-aps/f5.md), and created [problems/4-term-aps/f7.md](problems/4-term-aps/f7.md), [problems/5-term-aps/f5.md](problems/5-term-aps/f5.md), and [problems/5-term-aps/f7.md](problems/5-term-aps/f7.md):
  - [formalizations/f5-4ap/](formalizations/f5-4ap/) ($\Theta(P_{5,4}) > 3.8487917777767849$, 7 theorems including an independent formalization of the Führer–Taranchuk $5^{5/6}$ norm graph)
  - [formalizations/f7-4ap/](formalizations/f7-4ap/) ($\Theta(P_{7,4}) > 5.1582062477145313$, 10 theorems including $\ge \sqrt{26}$ and the exact spectral root $`r^{238} = \rho(A(r))`$)
  - [formalizations/f5-5ap/](formalizations/f5-5ap/) ($\Theta(P_{5,5}) > 4.3633294466140932$, 5 theorems including $\Theta(Z) > 2.2082996731$ and $`\Theta(P_{5,5})^6 \ge 5^5\thinspace\Theta(Z)`$)
  - [formalizations/f7-5ap/](formalizations/f7-5ap/) ($\Theta(P_{7,5}) > 5.767241112198$, 8 theorems including single quartic block $> 5.76530$ and punctured cube $\ge 169^{1/3}$)
- Finalized [formalizations/torus-and-large-p-3ap/](formalizations/torus-and-large-p-3ap/) (50 kernel-checked Lean 4 theorems proving $\Theta(P_m) > 0.584400\thinspace m$ for all odd $m \ge 3$, $c_{\mathbb T} > 0.583100$, explicit Behrend sets $> N \cdot 2^{-2.495091\sqrt{\log_2 N}}$, and the limiting slice-rank upper bound $J_\infty$) and updated [problems/3-term-aps/torus-and-large-p.md](problems/3-term-aps/torus-and-large-p.md) and [CONTENTS.md](CONTENTS.md).

## 2027-01-01
- Added [corners on the torus](problems/corners/torus-and-large-p.md) and for large $p$, the [paper](notes/corners-torus-and-large-p.pdf) ([LaTeX](notes/corners-torus-and-large-p.tex)), and [39 Lean 4 statements and proofs](formalizations/corners-torus-and-large-p/). The rate for lifting sums is $\sqrt{3}/2$, and $\Theta_\angle(p)/p^2>\sqrt{3}/2$ for every prime $p$ (including $\Theta_\angle(2)>3.465$).
- Standardized $k$-sunflower notation to $\mathrm{SF}_k$ (so 3-sunflowers are $\mathrm{SF_3}$) across the documentation, reformatted [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md), and updated all cross-references.
- Split $K_4^{(3)}$ into its own problem page ([problems/k4.md](problems/k4.md)) separate from general $K_n^{(3)}$ ([problems/complete-hypergraph.md](problems/complete-hypergraph.md)), and cleaned up bound attributions across [CONTENTS.md](CONTENTS.md).
- Added problem pages for [problems/cyclic3.md](problems/cyclic3.md) ($\mathrm{Cyclic_3}$) and [problems/ordered-maximum.md](problems/ordered-maximum.md) ($O_n$).
- Added problem pages for Seva Lev's $`\{0, 1\}`$-difference 3-APs ([problems/3-term-aps/seva-lev-f3.md](problems/3-term-aps/seva-lev-f3.md)) and 4-term arithmetic progressions in $\mathbb F_5^n$ ([problems/4-term-aps/f5.md](problems/4-term-aps/f5.md)).
- Added six end-to-end Lean 4 formalization bundles with comparator checks and updated problem pages:
  - [formalizations/f2-corners/](formalizations/f2-corners/) (`X > 3.53915`, `corners_record`, `large_corner_free_sets`, `corners_bound`)
  - [formalizations/f3-corners/](formalizations/f3-corners/) (`X > 7.7945850428046`, `corner_record_improved`, `corner_record`, `large_corner_free_sets`)
  - [formalizations/z4-3ap/](formalizations/z4-3ap/) (`T > 3.0278865169395296`, six theorems including `quotient_bound`, `ordered_bound`, and `finite_bound`)
  - [formalizations/f5-3ap/](formalizations/f5-3ap/) ($\Theta(P_{5,3}) > 3.3414732762517136$, seven theorems including punctured $(\mathbb F_5^\times)^n > 3.3035633513$)
  - [formalizations/f7-3ap/](formalizations/f7-3ap/) ($\Theta(P_{7,3}) > 4.4552977662533764$, `f7_threeAP_record`, `f7_threeAP_rate`, `large_f7_threeAP_free_sets`)
  - [formalizations/f11-3ap/](formalizations/f11-3ap/) ($\Theta(P_{11,3}) > 6.7219410381784628$, `f11_record`, `f11_rate_tendsto`, `large_f11_three_ap_free`) and [problems/3-term-aps/f11.md](problems/3-term-aps/f11.md)
- Renamed the [capset and sunflower project](formalizations/capset-sunflower/) and strengthened the Lean bounds to $\Theta(C_3)>2.24540232$ and $\Theta(\mathrm{SF_3})>1.58629136$. Both hold for ordinary sets in all sufficiently large dimensions.
- Standardized all pages under [`problems/`](problems/) to a common four-section layout (`Problem`, `Current bounds` with proof overview and transfers, `History`, `References`), added [problems/3-term-aps/z4.md](problems/3-term-aps/z4.md), and synced catalogue bounds across [CONTENTS.md](CONTENTS.md) and [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md).

## 2026-12-31
- Added repository catalogue structure: [CONTENTS.md](CONTENTS.md), [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md), [HISTORY.md](HISTORY.md), and per-graph pages under [`problems/`](problems/) covering capsets, sunflowers, admissible sets, complete 3-uniform hypergraphs, capflower, corners ($\mathbb F_2$, $\mathbb F_3$), and 3-term arithmetic progressions ($\mathbb F_5$, $\mathbb F_7$, large $p$).
- Upgraded [formalizations/capset-sunflower/](formalizations/capset-sunflower/) to prove $\Theta(C_3) > 2.2454023$ (`capset_record`, `large_capsets`) and $\Theta(\mathrm{SF_3}) > 1.58629132$ (`sunflower_record`, `large_sunflower_free_families`) in Lean 4.

## 2026-12-30
- Added [formalizations/capset-sunflower/](formalizations/capset-sunflower/) (`1e7bc01`), initially certifying $\Theta(\mathrm{SF_3}) > 1.5862752$ (Solstice) and $\Theta(C_3) > 2.24539135$ in Lean 4.
- Added [formalizations/capflower/](formalizations/capflower/), proving $\Theta(CF) > 1.60930480$ unconditionally, the parameterized transfer `capflower_of_capset`, $4\Theta(CF)^3 \le 27$, and $3\Theta(CF) \le \Theta(C_3)^2$ in Lean 4.
- Added [formalizations/complete-graph/](formalizations/complete-graph/), proving $\sup_n \Theta(K_n^{(3)}) = c_3$, strict lower/upper intervals for all $4 \le n \le 512$ (including $2.441271042 < \Theta(K_4^{(3)}) < 3.494075660$), and uniform $O(n^{1/3})$ upper bounds in Lean 4.

## 2026-12-28
- Finalized [formalizations/2026-12-28-capset-sunflower-bound/](formalizations/2026-12-28-capset-sunflower-bound/) (`6e1c7b0`, `69afb6a`, `6dffc92`), certifying five kernel-checked theorems in Lean 4:
  - $\Theta(C_3) > 2.2453769$
  - $\Theta(\mathrm{SF_3}) > 1.5860541$
  - $\Theta(C_3)^7 \ge 192\thinspace\Theta(\mathrm{SF_3}) - 32 + 6/(\Theta(\mathrm{SF_3}) - 1)$
  - $\Theta(A_2) > 1.929389206$
  - $\Theta(A_k) = 2$ for every integer $k \ge 3$

## 2026-12-26 – 2026-12-27
- Initial repository setup and first Lean 4 quotient-recursion formalizations for hypergraph Shannon capacity (`3435c1a`–`d3f7dfb`).

# Contents

This catalogue maps each hypergraph Shannon capacity problem to its overview page in [`problems/`](problems/) and to the Lean 4 formalizations in [`formalizations/`](formalizations/). Following the conventions of our capacity-hypergraph framework, a **capacity $r$-graph** $H = (V, E)$ has edge set $E \subseteq V^r \setminus \Delta_V$ (excluding totally diagonal tuples while allowing partially degenerate edges); in the strong product $H^{\boxtimes n}$, a non-diagonal $r$-tuple of words is an edge iff every coordinate lies in the reflexive closure $E^\bullet(H) = E \cup \Delta_V$. Because coupled quotient-recursion constructions often bound several hypergraphs in one valuation, a single formalization bundle can cover multiple problems, and a single problem can link to multiple bundles.

---

## Symmetric capacity hypergraphs

| Problem | Edges ($E \subseteq V^r \setminus \Delta_V$) | Lower bound | Upper bound | Formalization(s) | Updated |
|---|---|---|---|---|---|
| [**Capsets**](problems/capsets.md) ($C_3$) | $\mathrm{Sym}(0, 1, 2)$ ($a + b + c = 0$ in $\mathbb F_3$, non-diagonal) | > 2.24540232 (this work) | < 2.755104614 ([Ellenberg–Gijswijt 2017][eg17]) | [capset-sunflower](formalizations/capset-sunflower/), [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/), [complete-graph](formalizations/complete-graph/) | 2027-01-01 |
| [**3-Sunflowers**](problems/3-sunflowers.md) ($\mathrm{SF_3}$) | $\mathrm{Sym}(1, 0, 0)$ ($a + b + c = 1$ in $\lbrace 0, 1 \rbrace$) | > 1.58629136 (this work) | < 1.850449507 ([Della Fiore 2026][df26]) | [capset-sunflower](formalizations/capset-sunflower/), [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/), [ksunflower-lower](formalizations/ksunflower-lower/) | 2027-01-01 |
| [**4-Sunflowers**](problems/4-sunflowers.md) ($\mathrm{SF}_4$) | $\mathrm{Sym}(1, 0, 0, 0)$ (quadruples of sum $1$ in $\lbrace 0, 1 \rbrace$) | > 1.65372 (this work) | < 1.93060486 ($1 + (3/4)^{1/4}$, [Costa–Della Fiore 2026][cdf26]) | [ksunflower-lower](formalizations/ksunflower-lower/) | 2027-01-02 |
| [**k-Sunflowers**](problems/k-sunflowers.md) ($\mathrm{SF}_k$, general $k$) | $\mathrm{Sym}(1, 0, \dots, 0)$ ($k$-tuples of sum $1$ in $\lbrace 0, 1 \rbrace$) | $\ge 2 - \frac{1}{k} - \frac{1000}{k^{3/2}}$; $\mathrm{SF}_5 > 1.72643$ (this work) | $< 2$ ([Bucić–He–Lee 2026][bhl26]); $\le B_k$ ([Costa–Della Fiore 2026][cdf26]) | [ksunflower-lower](formalizations/ksunflower-lower/) | 2027-01-02 |
| [**Admissible sets**](problems/admissible.md) ($A_2, A_k$) | $\mathrm{Sym}(0, a, a)$ or non-diagonal positive $(a, b, c)$ | $A_2 > 1.9293892$, $A_{k \ge 3} = 2$ (this work) | ≤ 2 (trivial) | [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/) | 2027-01-01 |
| [**Complete 3-uniform on 4 vertices**](problems/k4.md) ($K_4^{(3)}$) | all three entries pairwise distinct | > 2.441271042380505 (this work) | < 3.494075659390222 (this work) | [complete-graph](formalizations/complete-graph/) | 2027-01-01 |
| [**Complete 3-uniform**](problems/complete-hypergraph.md) ($K_n^{(3)}$, general $n$) | all three entries pairwise distinct | $c_3 \ge \sqrt{10}$ ([Abbott–Hanson–Sauer 1972][ahs72]); finite-$`n`$ envelope (this work) | $< (41.9847n - 0.1)^{1/3}$ (this work); $c_3 < \infty$ ([OpenAI 2026][openai26]) | [complete-graph](formalizations/complete-graph/) | 2027-01-01 |
| [**Ordered unique-maximum**](problems/ordered-maximum.md) ($O_n$) | unique maximum (one strictly largest entry) | $O_2 = \mathrm{SF_3}$, $O_3 > 1.9300289$, $\lim_n o_n = c_3$ (this work) | $O_3 < 2.683447$ ([Costa–Della Fiore 2026][cdf26]); $o_n \le k_n$ | [complete-graph](formalizations/complete-graph/) | 2027-01-01 |
| [**Capflower**](problems/capflower.md) ($CF$) | $\mathrm{Sym}$ of $(0, 1, 2), (0, 0, 1), (1, 1, 2), (2, 2, 0)$ | > 1.609310288 (this work) | ≤ 1.889881575 (this work) | [capflower](formalizations/capflower/) | 2027-01-01 |
| [**Cyclic3**](problems/cyclic3.md) ($\mathrm{Cyclic_3}$) | $\mathrm{Sym}$ of $(0, 0, 1), (1, 1, 2), (2, 2, 0)$ ($a + b + c \equiv 1$ in $\mathbb F_3$) | > 1.902864213691959 (this work) | ≤ 2 ([Calderbank et al. 1993][cfgls93]; [Blokhuis 1993][blok93]) | [cyclic3](formalizations/cyclic3/), [capflower](formalizations/capflower/) | 2027-01-02 |

---

## Corners (ordered capacity 3-graphs)

Ordered capacity 3-graph on $G \times G$ with edges $((x, y), (x + d, y), (x, y + d))$ for $d \ne 0$.

| Problem | Lower bound | Upper bound | Formalization(s) | Updated |
|---|---|---|---|---|
| [**Corners**](problems/corners/f2.md) in $\mathbb F_2^n \times \mathbb F_2^n$ | > 3.53915 (this work) | ≤ 4 ($o(4^n)$: [Jaber et al. 2025][jllos25]) | [f2-corners](formalizations/f2-corners/) | 2027-01-01 |
| [**Corners**](problems/corners/f3.md) in $\mathbb F_3^n \times \mathbb F_3^n$ | > 7.7945850428046 (this work) | ≤ 9 ($o(9^n)$: [Jaber et al. 2025][jllos25]) | [f3-corners](formalizations/f3-corners/) | 2027-01-01 |
| [**Torus & large-p corners**](problems/corners/torus-and-large-p.md) ($\mathbb T^d$, $\mathrm{Corners_p}$) | $c_{\mathbb T,\angle}\ge\sqrt{3}/2$, $\Theta_\angle(p)>(\sqrt{3}/2)p^2$ for every prime (this work) | $c_{\mathbb T,\angle}\le 1$, $\Theta_\angle(p)\le p^2$ ($o(p^{2n})$: [Jaber et al. 2025][jllos25]) | [corners-torus-and-large-p](formalizations/corners-torus-and-large-p/) | 2027-01-01 |

---

## 3-term arithmetic progressions (ordered capacity 3-graphs)

Ordered capacity 3-graph on $\mathbb{Z}/m\mathbb{Z}$ with edges $(x, y, z)$ satisfying $x + z = 2y$ (non-diagonal for odd $m$, and with $x \ne z$ for even $m$; for $p = 3$, this reduces to [capsets.md](problems/capsets.md)).

| Problem | Lower bound | Upper bound | Formalization(s) | Updated |
|---|---|---|---|---|
| [**3-APs**](problems/3-term-aps/z4.md) in $(\mathbb{Z}/4\mathbb{Z})^n$ ($P_{4,3}$) | > 3.0278865169 (this work) | < 3.610718614 ([Croot–Lev–Pach 2017][clp17]) | [z4-3ap](formalizations/z4-3ap/) | 2027-01-01 |
| [**3-APs**](problems/3-term-aps/f5.md) in $\mathbb F_5^n$ ($P_{5,3}$) | > 3.3414732762 (this work) | < 4.461577766 ([Ellenberg–Gijswijt 2017][eg17]) | [f5-3ap](formalizations/f5-3ap/) | 2027-01-01 |
| [**3-APs**](problems/3-term-aps/f7.md) in $\mathbb F_7^n$ ($P_{7,3}$) | > 4.4552977662 (this work) | < 6.156204864 ([Ellenberg–Gijswijt 2017][eg17]) | [f7-3ap](formalizations/f7-3ap/) | 2027-01-01 |
| [**3-APs**](problems/3-term-aps/f11.md) in $\mathbb F_{11}^n$ ($P_{11,3}$) | > 6.7219410381 (this work) | < 9.533685393 ([Ellenberg–Gijswijt 2017][eg17]) | [f11-3ap](formalizations/f11-3ap/) | 2027-01-01 |
| [**Seva Lev 3-APs**](problems/3-term-aps/seva-lev-f3.md) ($`\{0, 1\}`$-diff. in $\mathbb F_3^n$, $L_3$) | > 2.60900157 (this work; > 2.58729124 unconditional) | ≤ 3 ($o(3^n)$: [Furstenberg–Katznelson 1991][fk91]) | [seva-lev-f3](formalizations/seva-lev-f3/) | 2027-01-02 |
| [**Torus & large-p 3-APs**](problems/3-term-aps/torus-and-large-p.md) ($\mathbb T^d$, $P_m$) | $\Theta(P_m) > 0.584400\thinspace m$, $c_{\mathbb T} > 0.583100$ (this work) | $\limsup_{p \to \infty} \Theta(P_p)/p \le 0.8414343724$ ([Ellenberg–Gijswijt 2017][eg17]; [Blasiak et al. 2017][bccgnsu17]) | [torus-and-large-p-3ap](formalizations/torus-and-large-p-3ap/) | 2027-01-02 |

---

## 4-term arithmetic progressions (ordered capacity 4-graphs)

Ordered capacity 4-graph $P_{p,4}$ on $\mathbb F_p$ with edges $\lbrace (a, a + d, a + 2d, a + 3d) : a \in \mathbb F_p, d \ne 0 \rbrace$ for primes $p \ge 5$.

| Problem | Lower bound | Upper bound | Formalization(s) | Updated |
|---|---|---|---|---|
| [**4-APs**](problems/4-term-aps/f5.md) in $\mathbb F_5^n$ ($P_{5,4}$) | > 3.8487917777 (this work) | ≤ 5 ($O(5^n / n^c)$: [Green–Tao 2009][gt09]) | [f5-4ap](formalizations/f5-4ap/) | 2027-01-02 |
| [**4-APs**](problems/4-term-aps/f7.md) in $\mathbb F_7^n$ ($P_{7,4}$) | > 5.1582062477 (this work) | ≤ 7 ($O(7^n / n^c)$: [Green–Tao 2009][gt09]) | [f7-4ap](formalizations/f7-4ap/) | 2027-01-02 |

---

## 5-term arithmetic progressions (ordered capacity 5-graphs)

Ordered capacity 5-graph $P_{p,5}$ on $\mathbb F_p$ with edges $`\{(a + id)_{i=0}^4 : a \in \mathbb F_p, d \ne 0\}`$ for primes $p \ge 5$ (for $p = 5$, independent sets in $P_{5,5}^{\boxtimes n}$ coincide with line-free sets in $\mathbb F_5^n$).

| Problem | Lower bound | Upper bound | Formalization(s) | Updated |
|---|---|---|---|---|
| [**5-APs (lines)**](problems/5-term-aps/f5.md) in $\mathbb F_5^n$ ($P_{5,5}$) | > 4.3633294466 (this work) | ≤ 5 ($o(5^n)$: [Szemerédi 1975][sz75]; quantitative $U^4$: [Milićević 2024][mil24]) | [f5-5ap](formalizations/f5-5ap/) | 2027-01-02 |
| [**5-APs**](problems/5-term-aps/f7.md) in $\mathbb F_7^n$ ($P_{7,5}$) | > 5.7672411121 (this work) | ≤ 7 ($o(7^n)$: [Szemerédi 1975][sz75]; quantitative $U^4$: [Milićević 2024][mil24]) | [f7-5ap](formalizations/f7-5ap/) | 2027-01-02 |

---

## Cross-problem transfers and identities

| Statement | Reference |
|---|---|
| $\Theta(C_3)^7 \ge 192\thinspace\Theta(\mathrm{SF_3}) - 32 + \frac{6}{\Theta(\mathrm{SF_3}) - 1}$ | [`Shannon.capset_transfer`](formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean#L62) |
| $3\thinspace\Theta(CF) \le \Theta(C_3)^2$, $729\thinspace\Theta(C_3) < 728\thinspace\Theta(CF)^2$, $\Theta(CF) > \max\lbrace \frac{4613\Gamma}{2866\Gamma+1}, (85\Gamma/29)^{1/4} \rbrace$ | [`Capflower/Challenge.lean`](formalizations/capflower/Capflower/Challenge.lean) |
| $\sup_n \Theta(K_n^{(3)}) = \lim_n \Theta(K_n^{(3)}) = \sup_n \Theta(O_n) = c_3$ | [`Shannon.Complete.limits`](formalizations/complete-graph/CompleteGraph.lean) |
| $\Theta(P_{5,5})^6 \ge 5^5\thinspace\Theta(Z)$ (5-ary zero-sum lift) | [`Shannon.f5_5ap_lift`](formalizations/f5-5ap/F5Lines/Challenge.lean#L57) |
| $\Theta(L_3)^2 \ge 3\thinspace\Theta(C_3)$, $\Theta(L_3)^8 \ge 189\thinspace\Theta(C_3)^3$, and weighted $\mathrm{SF_3}$ transfer | [`SevaLev/Challenge.lean`](formalizations/seva-lev-f3/SevaLev/Challenge.lean#L85-L117) |
| $\Theta(\mathrm{SF}_4)^{40} \ge R^4 + 108\thinspace R^2$ for $1 \le R < 116\thinspace\Theta(A_2) - 71$ | [`Petals/Four.lean`](formalizations/ksunflower-lower/Petals/Four.lean#L74-L75) |

---

## Formalization bundles

| Bundle | Theorems proved | Problems covered |
|---|---|---|
| [formalizations/capset-sunflower/](formalizations/capset-sunflower/) | `capset_record` (> 2.24540232), `large_capsets`, `sunflower_record` (> 1.58629136), `large_sunflower_free_families` | [Capsets](problems/capsets.md), [3-Sunflowers](problems/3-sunflowers.md) |
| [formalizations/ksunflower-lower/](formalizations/ksunflower-lower/) | `sf_lower` ($\ge 2 - 1/k - 1000/k^{3/2}$), `sf_fractional_limit`, `sf_limsup`, `sf_fractional_upper`, `sf4_marked` (> 1.65372), `sf5_periodic` (> 1.72643), `sf_three` (14 theorems) | [k-Sunflowers](problems/k-sunflowers.md), [4-Sunflowers](problems/4-sunflowers.md), [3-Sunflowers](problems/3-sunflowers.md) |
| [formalizations/capflower/](formalizations/capflower/) | `capflower_unconditional` (> 1.60930480), `capflower_of_capset`, `capflower_upper` ($4C^3 \le 27$), `capflower_parabola` ($3C \le \Gamma^2$), `cyclic3_le_two`, and transfer bounds | [Capflower](problems/capflower.md), [Cyclic3](problems/cyclic3.md), [Capsets](problems/capsets.md), [3-Sunflowers](problems/3-sunflowers.md) |
| [formalizations/cyclic3/](formalizations/cyclic3/) | `cyclic3_sharpened` (> 1.902864213691959), `cyclic3_record` (> 1.902864213689987), `cyclic3_radical`, `cyclic3_cube_root`, `cyclic3_recursion`, `three_arm_identity`, `slope_inequality` (19 theorems) | [Cyclic3](problems/cyclic3.md) |
| [formalizations/complete-graph/](formalizations/complete-graph/) | `interval_4` ($2.441271042 < k_4 < 3.494075660$), `limits` ($\sup_n k_n = c_3$), `c₃_eq_ordered` ($\sup_n o_n = c_3$), `bounds_refined`, `cube_uniform`, `cube_log`, `upper_three` ($G$) | [4-vertex complete](problems/k4.md) ($K_4^{(3)}$), [Complete 3-uniform](problems/complete-hypergraph.md), [Ordered unique-maximum](problems/ordered-maximum.md), [Capsets](problems/capsets.md), [3-Sunflowers](problems/3-sunflowers.md) |
| [formalizations/f2-corners/](formalizations/f2-corners/) | `corners_record` (> 3.53915), `large_corner_free_sets`, `corners_bound` (> 3.539106292) | [Corners](problems/corners/f2.md) in $\mathbb F_2^n \times \mathbb F_2^n$ |
| [formalizations/f3-corners/](formalizations/f3-corners/) | `corner_record_improved` (> 7.7945850428046), `corner_record` (> 7.7945842860320), `large_corner_free_sets` | [Corners](problems/corners/f3.md) in $\mathbb F_3^n \times \mathbb F_3^n$ |
| [formalizations/corners-torus-and-large-p/](formalizations/corners-torus-and-large-p/) | `sum_lifting` ($c_{\mathbb T,\angle}^{\mathrm{sum}}=\sqrt{3}/2$), `comparison`, `strict_gain`, `binary_gain` ($\Theta_\angle(2)>3.465$), `large_prime_gain`, `finite_group`, `behrend`, and the [integer characterizations](formalizations/corners-torus-and-large-p/PROPOSITIONS.md) | [Corners on the torus](problems/corners/torus-and-large-p.md) and for large $p$ |
| [formalizations/z4-3ap/](formalizations/z4-3ap/) | `quotient_bound` (> 3.0278865169), `large_sets`, `rate_tendsto`, `ordered_bound` ($6980^{1/8}$), `eight_blocks`, `finite_bound` | [3-APs](problems/3-term-aps/z4.md) in $(\mathbb{Z}/4\mathbb{Z})^n$ |
| [formalizations/f5-3ap/](formalizations/f5-3ap/) | `f5_3ap_record` (> 3.3414732762), `f5_3ap_growth`, `large_f5_3ap_free`, `f5_singleton_bound`, `f5_nonzero_record` (> 3.3035633513), `f5_nonzero_growth`, `large_f5_nonzero_3ap_free` | [3-APs](problems/3-term-aps/f5.md) in $\mathbb F_5^n$ |
| [formalizations/f7-3ap/](formalizations/f7-3ap/) | `f7_threeAP_record` (> 4.4552977662), `f7_threeAP_rate`, `large_f7_threeAP_free_sets` | [3-APs](problems/3-term-aps/f7.md) in $\mathbb F_7^n$ |
| [formalizations/f11-3ap/](formalizations/f11-3ap/) | `f11_record` (> 6.7219410381), `f11_rate_tendsto`, `large_f11_three_ap_free` | [3-APs](problems/3-term-aps/f11.md) in $\mathbb F_{11}^n$ |
| [formalizations/seva-lev-f3/](formalizations/seva-lev-f3/) | `seva_lev_design_short` (> 2.60900157 from $C \ge 2.24540232$), `seva_lev_design_decimal` (> 2.60900193), `seva_lev_unconditional` (> 2.58729124), `seva_lev_transfer` ($L^8 \ge 189 C^3$), `seva_lev_sunflower` (23 theorems) | [Seva Lev 3-APs](problems/3-term-aps/seva-lev-f3.md), [Capsets](problems/capsets.md), [3-Sunflowers](problems/3-sunflowers.md) |
| [formalizations/torus-and-large-p-3ap/](formalizations/torus-and-large-p-3ap/) | `odd_capacity` ($\Theta(P_m) > 0.584400\thinspace m$), `large_prime_lower`, `torus_lower` ($c_{\mathbb T} > 0.583100$), `behrend_sets` (< 2.495091), `dyadic_conditional`, `prime_upper_bounds` ($J_\infty$) (50 theorems) | [3-APs on the torus](problems/3-term-aps/torus-and-large-p.md) & for large $p$ |
| [formalizations/f5-4ap/](formalizations/f5-4ap/) | `f5_4ap_record` (> 3.8487917777), `f5_4ap_growth`, `large_f5_4ap_free`, `f5_4ap_norm_graph`, `f5_4ap_norm_powers`, `f5_4ap_norm_bound` ($5^{5/6}$), `f5_4ap_improvement` | [4-APs](problems/4-term-aps/f5.md) in $\mathbb F_5^n$ |
| [formalizations/f7-4ap/](formalizations/f7-4ap/) | `f7_4ap_record` (> 5.1582062477), `f7_4ap_growth`, `large_f7_4ap_free`, `f7_4ap_plane` ($\sqrt{26}$), `f7_4ap_matrix`, `f7_4ap_exact` ($`r^{238} = \rho(A(r))`$) (10 theorems) | [4-APs](problems/4-term-aps/f7.md) in $\mathbb F_7^n$ |
| [formalizations/f5-5ap/](formalizations/f5-5ap/) | `f5_5ap_record` (> 4.3633294466), `f5_zero_sum_record` ($\Theta(Z) > 2.2082996731$), `f5_5ap_lift` ($`\Theta(P_{5,5})^6 \ge 5^5\thinspace\Theta(Z)`$), `f5_5ap_growth`, `large_f5_5ap_free` | [5-APs (lines)](problems/5-term-aps/f5.md) in $\mathbb F_5^n$ |
| [formalizations/f7-5ap/](formalizations/f7-5ap/) | `f7_5ap_improved` (> 5.767241112198), `f7_5ap_record` (> 5.767117060902), `f7_5ap_growth`, `large_f7_5ap_free`, `f7_5ap_quartic_bound` (> 5.76530), `f7_5ap_nonzero` ($169^{1/3}$) (8 theorems) | [5-APs](problems/5-term-aps/f7.md) in $\mathbb F_7^n$ |
| [formalizations/2026-12-28-capset-sunflower-bound/](formalizations/2026-12-28-capset-sunflower-bound/) | `capset_record` (> 2.2453769), `sunflower_record` (> 1.5860541), `capset_transfer`, `admissible_two_record` (> 1.9293892), `admissible` ($\Theta(A_{k \ge 3}) = 2$) | [Capsets](problems/capsets.md), [3-Sunflowers](problems/3-sunflowers.md), [Admissible](problems/admissible.md) |

See also [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md), [HISTORY.md](HISTORY.md), and [notes/](notes/).

[ahs72]: https://doi.org/10.1016/0097-3165(72)90103-3
[sz75]: https://doi.org/10.4064/aa-27-1-199-245
[fk91]: https://doi.org/10.1007/BF03041066
[cfgls93]: https://doi.org/10.1023/A:1022424630332
[blok93]: https://doi.org/10.1023/A:1022455407000
[gt09]: https://arxiv.org/abs/math/0509560
[clp17]: https://arxiv.org/abs/1605.01506
[bccgnsu17]: https://arxiv.org/abs/1605.06702
[eg17]: https://arxiv.org/abs/1605.09223
[mil24]: https://arxiv.org/abs/2410.08966
[jllos25]: https://arxiv.org/abs/2504.07006
[bhl26]: https://arxiv.org/abs/2610.26686
[openai26]: https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026
[df26]: https://doi.org/10.5281/zenodo.25411724
[cdf26]: https://arxiv.org/abs/2612.41326

# Contents

This catalogue maps each hypergraph Shannon capacity problem to its overview page in [`problems/`](problems/) and to the Lean 4 formalizations in [`formalizations/`](formalizations/). Because coupled quotient-recursion constructions often bound several hypergraphs in one valuation, a single formalization bundle can cover multiple problems, and a single problem can link to multiple bundles.

---

## Symmetric hypergraphs

| Problem | Weak triples | Best lower bound | Best upper bound | Page | Formalization(s) |
|---|---|---|---|---|---|
| **Capsets** ($C_3$) | $a + b + c = 0$ in $\mathbb{F}_3$ | > 2.24540232 (this repo) | < 2.755104614 (Ellenberg–Gijswijt 2017; this repo) | [capsets.md](problems/capsets.md) | [capset-sunflower](formalizations/capset-sunflower/), [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/), [complete-graph](formalizations/complete-graph/) |
| **Sunflowers** ($S_2$) | $a + b + c \ne 2$ in $\{0, 1\}$ | > 1.58629136 (this repo) | < 1.850449507 (Della Fiore 2026) | [sunflowers.md](problems/sunflowers.md) | [capset-sunflower](formalizations/capset-sunflower/), [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/) |
| **Admissible sets** ($A_2, A_k$) | diagonal, all nonzero, or $(0, i, i)$ | $A_2 > 1.9293892$, $A_{k \ge 3} = 2$ (this repo) | ≤ 2 (this repo) | [admissible.md](problems/admissible.md) | [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/) |
| **Complete 3-uniform on 4 vertices** ($K_4^{(3)}$) | constant or all distinct | > 2.441271042380505 (this repo) | < 3.494075659390222 (this repo) | [k4.md](problems/k4.md) | [complete-graph](formalizations/complete-graph/) |
| **Complete 3-uniform** ($K_n^{(3)}$, general $n$) | constant or all distinct | $\sup_n k_n = c_3 \ge \sqrt{10}$ (Abbott–Hanson–Sauer 1972; explicit finite-$n$ envelope in this repo) | $< (41.9847n - 0.1)^{1/3}$ (this repo); $c_3 < \infty$ (OpenAI 2026) | [complete-hypergraph.md](problems/complete-hypergraph.md) | [complete-graph](formalizations/complete-graph/) |
| **Ordered unique-maximum** ($O_n$) | constant or unique max | $O_2 = S_2$, $O_3 > 1.9300289$, $\lim_n o_n = c_3$ (this repo) | $O_3 < 2.683447$ (Costa–Della Fiore 2026); $o_n \le k_n$ (this repo) | [ordered-maximum.md](problems/ordered-maximum.md) | [complete-graph](formalizations/complete-graph/) |
| **Capflower** ($CF$) | $a + b + c \ne 2$ in $\mathbb{F}_3$ | > 1.609310288 (this repo) | ≤ 1.889881575 (this repo) | [capflower.md](problems/capflower.md) | [capflower](formalizations/capflower/) |
| **Cyclic3** ($\mathrm{Cyclic}_3$) | diagonal or $a + b + c \equiv 1$ in $\mathbb{F}_3$ | ≥ 1.7320508 ($\sqrt{3}$, elementary) | ≤ 2 (this repo) | [cyclic3.md](problems/cyclic3.md) | [capflower](formalizations/capflower/) |

---

## Corners (role-ordered)

Role-ordered ternary relation on $G \times G$ excluding nontrivial $(x, y), (x + d, y), (x, y + d)$.

| Problem | Best lower bound | Best upper bound | Page | Formalization(s) |
|---|---|---|---|---|
| **Corners in $\mathbb{F}_2^n \times \mathbb{F}_2^n$** | > 3.53915 (this repo) | ≤ 4 ($o(4^n)$: Jaber et al. 2025) | [corners/f2.md](problems/corners/f2.md) | [f2-corners](formalizations/f2-corners/) |
| **Corners in $\mathbb{F}_3^n \times \mathbb{F}_3^n$** | > 7.7945850428046 (this repo) | ≤ 9 ($o(9^n)$: Jaber et al. 2025) | [corners/f3.md](problems/corners/f3.md) | [f3-corners](formalizations/f3-corners/) |

---

## 3-term arithmetic progressions (role-ordered)

Role-ordered ternary relation $x + z = 2y$ on $\mathbb{Z}/m\mathbb{Z}$ with fixed midpoint role $y$ (forbidding distinct endpoints $x \ne z$ for even $m$, and nonconstant triples for odd $m$; for $p = 3$, this reduces to [capsets.md](problems/capsets.md)).

| Problem | Best lower bound | Best upper bound | Page | Formalization(s) |
|---|---|---|---|---|
| **3-APs in $(\mathbb{Z}/4\mathbb{Z})^n$** ($P_{4,3}$) | > 3.0278865169 (this repo) | < 3.610718614 (Croot–Lev–Pach 2017) | [3-term-aps/z4.md](problems/3-term-aps/z4.md) | [z4-3ap](formalizations/z4-3ap/) |
| **3-APs in $\mathbb{F}_5^n$** ($P_{5,3}$) | > 3.3414732762 (this repo) | < 4.461577766 (Ellenberg–Gijswijt 2017) | [3-term-aps/f5.md](problems/3-term-aps/f5.md) | [f5-3ap](formalizations/f5-3ap/) |
| **3-APs in $\mathbb{F}_7^n$** ($P_{7,3}$) | > 4.4552977662 (this repo) | < 6.156204864 (Ellenberg–Gijswijt 2017) | [3-term-aps/f7.md](problems/3-term-aps/f7.md) | [f7-3ap](formalizations/f7-3ap/) |
| **3-APs in $\mathbb{F}_{11}^n$** ($P_{11,3}$) | > 6.7219410381 (this repo) | < 9.533685393 (Ellenberg–Gijswijt 2017) | [3-term-aps/f11.md](problems/3-term-aps/f11.md) | [f11-3ap](formalizations/f11-3ap/) |
| **Seva Lev $\{0, 1\}$-difference 3-APs in $\mathbb{F}_3^n$** ($L_3$) | > 2.6079126 (from $C_3$, see page) | ≤ 3 ($o(3^n)$: Furstenberg–Katznelson 1991) | [3-term-aps/seva-lev-f3.md](problems/3-term-aps/seva-lev-f3.md) | — |
| **3-APs on the torus & for large $p$** ($\mathbb{T}^d$, $P_m$) | $\Theta(P_m) \ge 0.580517\,m$, $c_{\mathbb{T}} \ge 0.58064$ (Donahue 2026) | $\limsup_{p \to \infty} \Theta(P_p)/p \le 0.841434373$ (Ellenberg–Gijswijt 2017; Blasiak et al. 2017) | [3-term-aps/torus-and-large-p.md](problems/3-term-aps/torus-and-large-p.md) | — |

---

## 4-term arithmetic progressions (role-ordered)

Role-ordered 4-ary relation $P_{p,4} = \{(a, a + d, a + 2d, a + 3d) : a, d \in \mathbb{F}_p\}$ for primes $p \ge 5$.

| Problem | Best lower bound | Best upper bound | Page | Formalization(s) |
|---|---|---|---|---|
| **4-APs in $\mathbb{F}_5^n$** ($P_{5,4}$) | ≥ 3.823622456 ($5^{5/6}$, Führer–Taranchuk 2024) | ≤ 5 ($O(5^n / n^c)$: Green–Tao 2009) | [4-term-aps/f5.md](problems/4-term-aps/f5.md) | — |

---

## Cross-problem transfers and identities

| Statement | Reference |
|---|---|
| $\Theta(C_3)^7 \ge 192\,\Theta(S_2) - 32 + \frac{6}{\Theta(S_2) - 1}$ | [`Shannon.capset_transfer`](formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean#L62) |
| $3\,\Theta(CF) \le \Theta(C_3)^2$, $729\,\Theta(C_3) < 728\,\Theta(CF)^2$, $\Theta(CF) > \max\{\frac{4613\Gamma}{2866\Gamma+1}, (85\Gamma/29)^{1/4}\}$ | [`Capflower/Challenge.lean`](formalizations/capflower/Capflower/Challenge.lean) |
| $\sup_n \Theta(K_n^{(3)}) = \lim_n \Theta(K_n^{(3)}) = \sup_n \Theta(O_n) = c_3$ | [`Shannon.Complete.limits`](formalizations/complete-graph/CompleteGraph.lean) |

---

## Formalization bundles

| Bundle | Theorems proved | Problems covered |
|---|---|---|
| [formalizations/capset-sunflower/](formalizations/capset-sunflower/) | `capset_record` (> 2.24540232), `large_capsets`, `sunflower_record` (> 1.58629136), `large_sunflower_free_families` | [Capsets](problems/capsets.md), [Sunflowers](problems/sunflowers.md) |
| [formalizations/capflower/](formalizations/capflower/) | `capflower_unconditional` (> 1.60930480), `capflower_of_capset`, `capflower_upper` ($4C^3 \le 27$), `capflower_parabola` ($3C \le \Gamma^2$), `cyclic3_le_two`, and transfer bounds | [Capflower](problems/capflower.md), [Cyclic3](problems/cyclic3.md), [Capsets](problems/capsets.md), [Sunflowers](problems/sunflowers.md) |
| [formalizations/complete-graph/](formalizations/complete-graph/) | `interval_4` ($2.441271042 < k_4 < 3.494075660$), `limits` ($\sup_n k_n = c_3$), `c₃_eq_ordered` ($\sup_n o_n = c_3$), `bounds_refined`, `cube_uniform`, `cube_log`, `upper_three` ($G$) | [$K_4^{(3)}$](problems/k4.md), [Complete 3-uniform](problems/complete-hypergraph.md), [Ordered unique-maximum](problems/ordered-maximum.md), [Capsets](problems/capsets.md), [Sunflowers](problems/sunflowers.md) |
| [formalizations/f2-corners/](formalizations/f2-corners/) | `corners_record` (> 3.53915), `large_corner_free_sets`, `corners_bound` (> 3.539106292) | [Corners in $\mathbb{F}_2^n \times \mathbb{F}_2^n$](problems/corners/f2.md) |
| [formalizations/f3-corners/](formalizations/f3-corners/) | `corner_record_improved` (> 7.7945850428046), `corner_record` (> 7.7945842860320), `large_corner_free_sets` | [Corners in $\mathbb{F}_3^n \times \mathbb{F}_3^n$](problems/corners/f3.md) |
| [formalizations/z4-3ap/](formalizations/z4-3ap/) | `quotient_bound` (> 3.0278865169), `large_sets`, `rate_tendsto`, `ordered_bound` ($6980^{1/8}$), `eight_blocks`, `finite_bound` | [3-APs in $(\mathbb{Z}/4\mathbb{Z})^n$](problems/3-term-aps/z4.md) |
| [formalizations/f5-3ap/](formalizations/f5-3ap/) | `f5_3ap_record` (> 3.3414732762), `f5_3ap_growth`, `large_f5_3ap_free`, `f5_singleton_bound`, `f5_nonzero_record` (> 3.3035633513), `f5_nonzero_growth`, `large_f5_nonzero_3ap_free` | [3-APs in $\mathbb{F}_5^n$](problems/3-term-aps/f5.md) |
| [formalizations/f7-3ap/](formalizations/f7-3ap/) | `f7_threeAP_record` (> 4.4552977662), `f7_threeAP_rate`, `large_f7_threeAP_free_sets` | [3-APs in $\mathbb{F}_7^n$](problems/3-term-aps/f7.md) |
| [formalizations/f11-3ap/](formalizations/f11-3ap/) | `f11_record` (> 6.7219410381), `f11_rate_tendsto`, `large_f11_three_ap_free` | [3-APs in $\mathbb{F}_{11}^n$](problems/3-term-aps/f11.md) |
| [formalizations/2026-12-28-capset-sunflower-bound/](formalizations/2026-12-28-capset-sunflower-bound/) | `capset_record` (> 2.2453769), `sunflower_record` (> 1.5860541), `capset_transfer`, `admissible_two_record` (> 1.9293892), `admissible` ($\Theta(A_{k \ge 3}) = 2$) | [Capsets](problems/capsets.md), [Sunflowers](problems/sunflowers.md), [Admissible](problems/admissible.md) |

See also [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md), [HISTORY.md](HISTORY.md), and [notes/](notes/).

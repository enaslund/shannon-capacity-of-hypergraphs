# Contents

This catalogue maps each hypergraph Shannon capacity problem to its overview page in [`problems/`](problems/) and to the Lean 4 proof bundles in [`formalizations/`](formalizations/). Because coupled quotient-recursion constructions often bound several hypergraphs in one valuation, a single formalization bundle can cover multiple problems, and a single problem can link to multiple bundles.

**Evidence labels:** `Lean 4` = kernel-checked in this repository (`propext`, `Classical.choice`, `Quot.sound` only); `Lean 4 (two bundles)` = combines a parameterized Lean 4 transfer in one bundle with a Lean 4 input bound from another; `Literature` = published, arXiv, Zenodo, or external Lean 4 result; `Pending migration` = exact computational checker or Lean proof awaiting migration into this repository.

---

## Symmetric hypergraphs

| Problem | Weak triples | Best lower bound | Best upper bound | Page | Formalization(s) |
|---|---|---|---|---|---|
| **Capsets** ($C_3$) | $a + b + c = 0$ in $\mathbb{F}_3$ | `> 2.24540232` (`Lean 4`) · `> 2.245403156` (`Pending migration`) | `< 2.755104614` (`Lean 4` & `Literature`) | [capsets.md](problems/capsets.md) | [capset-sunflower](formalizations/capset-sunflower/), [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/), [complete-graph](formalizations/complete-graph/) |
| **Sunflowers** ($S_2$) | $a + b + c \ne 2$ in $\{0, 1\}$ | `> 1.58629136` (`Lean 4`) | `< 1.850449507` (`Literature`, Lean 4) | [sunflowers.md](problems/sunflowers.md) | [capset-sunflower](formalizations/capset-sunflower/), [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/) |
| **Admissible sets** ($A_2, A_k$) | diagonal, all nonzero, or $(0, i, i)$ | $A_2 > 1.929389206$ (`Lean 4`), `> 1.929405544` (`Pending migration`); $A_{k \ge 3} = 2$ (`Lean 4`) | `≤ 2` (`Lean 4`) | [admissible.md](problems/admissible.md) | [2026-12-28](formalizations/2026-12-28-capset-sunflower-bound/) |
| **Complete 3-uniform** ($K_n^{(3)}$) | constant or all distinct | $K_4 > 2.441271042$, $K_{20} > 3.006669$, $K_{512} > 3.160826$ (`Lean 4`) | $K_4 < 3.494075660$; $(41.9847n - 0.1)^{1/3}$ (`Lean 4`) | [complete-hypergraph.md](problems/complete-hypergraph.md) | [complete-graph](formalizations/complete-graph/) |
| **Ordered unique-maximum** ($O_n$) | constant or unique max | $O_2 = S_2$, $O_3 > 1.9300289$, $\lim_n o_n = c_3$ (`Lean 4`) | $O_3 < 2.683447$ (`Literature`); $o_n \le k_n$ (`Lean 4`) | [ordered-maximum.md](problems/ordered-maximum.md) | [complete-graph](formalizations/complete-graph/) |
| **Capflower** ($CF$) | $a + b + c \ne 2$ in $\mathbb{F}_3$ | `> 1.60930480` (`Lean 4`) · `> 1.609310288` (`Lean 4 (two bundles)`) | `≤ 1.889881575` (`Lean 4`) | [capflower.md](problems/capflower.md) | [capflower](formalizations/capflower/) |
| **Cyclic3** ($\mathrm{Cyclic}_3$) | diagonal or $a + b + c \equiv 1$ in $\mathbb{F}_3$ | `≥ 1.732050807` ($\sqrt{3}$, elementary) · `> 1.609310288` (`Lean 4`) | `≤ 2` (`Lean 4`) | [cyclic3.md](problems/cyclic3.md) | [capflower](formalizations/capflower/) |

---

## Corners (role-ordered)

Role-ordered ternary relation on $G \times G$ excluding nontrivial $(x, y), (x + d, y), (x, y + d)$.

| Problem | Best lower bound | Best upper bound | Page | Formalization(s) |
|---|---|---|---|---|
| **Corners in $\mathbb{F}_2^n \times \mathbb{F}_2^n$** | `> 3.53915` (`Lean 4`) · `≥ 3.464101615` (`Literature`, Lean 4) | `≤ 4` (quasipolynomial density `Literature`) | [corners/f2.md](problems/corners/f2.md) | [f2-corners](formalizations/f2-corners/) |
| **Corners in $\mathbb{F}_3^n \times \mathbb{F}_3^n$** | `> 7.7945850428046` (`Lean 4`) · `≥ 7.794228634` (`Literature`, Lean 4) | `≤ 9` (quasipolynomial density `Literature`) | [corners/f3.md](problems/corners/f3.md) | [f3-corners](formalizations/f3-corners/) |

---

## 3-term arithmetic progressions (role-ordered)

Role-ordered ternary relation $x + z = 2y$ on $\mathbb{Z}/m\mathbb{Z}$ with fixed midpoint role $y$ (forbidding distinct endpoints $x \ne z$ for even $m$, and nonconstant triples for odd $m$; for $p = 3$, this reduces to the symmetric capset hypergraph [capsets.md](problems/capsets.md)).

| Problem | Best lower bound | Best upper bound | Page | Formalization(s) |
|---|---|---|---|---|
| **3-APs in $(\mathbb{Z}/4\mathbb{Z})^n$** ($P_{4,3}$) | `> 3.0278865169395296` (`Lean 4`) | `< 3.610718614` (`Literature`, CLP) | [3-term-aps/z4.md](problems/3-term-aps/z4.md) | [z4-3ap](formalizations/z4-3ap/) |
| **3-APs in $\mathbb{F}_5^n$** ($P_{5,3}$) | `> 3.3414732762517136` (`Lean 4`); $(\mathbb{F}_5^\times)^n > 3.3035633513$ (`Lean 4`) | `< 4.461577766` (`Literature`) | [3-term-aps/f5.md](problems/3-term-aps/f5.md) | [f5-3ap](formalizations/f5-3ap/) |
| **3-APs in $\mathbb{F}_7^n$** ($P_{7,3}$) | `> 4.4552977662533764` (`Lean 4`) | `< 6.156204864` (`Literature`) | [3-term-aps/f7.md](problems/3-term-aps/f7.md) | [f7-3ap](formalizations/f7-3ap/) |
| **3-APs in $\mathbb{F}_{11}^n$** ($P_{11,3}$) | `> 6.7219410381784628` (`Lean 4`) | `< 9.533685393` (`Literature`) | [3-term-aps/f11.md](problems/3-term-aps/f11.md) | [f11-3ap](formalizations/f11-3ap/) |
| **Seva Lev $\{0, 1\}$-difference 3-APs in $\mathbb{F}_3^n$** ($L_3$) | `> 2.607912997` (`Pending migration`) · `> 2.595420382` (pair-sum + `Lean 4`) | `≤ 3` ($o(3^n)$ density `Literature`) | [3-term-aps/seva-lev-f3.md](problems/3-term-aps/seva-lev-f3.md) | — |
| **3-APs on the torus & for large $p$** ($\mathbb{T}^d$, $P_m$) | $\Theta(P_m) > 0.584400\,m$, $c_{\mathbb{T}} \ge 0.583100$ (`Pending migration`) · $\ge 0.580517\,m$ (`Literature`, Lean 4) | $\limsup_{p \to \infty} \Theta(P_p)/p \le 0.841434373$ (`Literature`) | [3-term-aps/torus-and-large-p.md](problems/3-term-aps/torus-and-large-p.md) | — |

---

## 4-term arithmetic progressions (role-ordered)

Role-ordered 4-ary relation $P_{p,4} = \{(a, a + d, a + 2d, a + 3d) : a, d \in \mathbb{F}_p\}$ for primes $p \ge 5$.

| Problem | Best lower bound | Best upper bound | Page | Formalization(s) |
|---|---|---|---|---|
| **4-APs in $\mathbb{F}_5^n$** ($P_{5,4}$) | `> 3.823779326303925` (`Pending migration`) · `≥ 3.823622456` ($5^{5/6}$, `Literature`) | `≤ 5` ($O(5^n / n^c)$ `Literature`) | [4-term-aps/f5.md](problems/4-term-aps/f5.md) | — |
| **4-APs on the torus & for large $p$** ($\mathbb{T}^d$, $P_{p,4}$) | $\Theta(P_{p,4}) > 0.584400\,p$, $c_{\mathbb{T},4} \ge 0.583100$ (`Pending migration`, via 3-APs; higher 4-AP bounds for $7 \le p \le 83$) | $\Theta(P_{p,4}) \le p$ ($O_p(p^n / n^c)$ `Literature`) | [4-term-aps/torus-and-large-p.md](problems/4-term-aps/torus-and-large-p.md) | — |

---

## Cross-problem transfers and identities (Lean 4)

| Statement | Reference |
|---|---|
| $\Theta(C_3)^7 \ge 192\,\Theta(S_2) - 32 + \frac{6}{\Theta(S_2) - 1}$ | [`Shannon.capset_transfer`](formalizations/2026-12-28-capset-sunflower-bound/Challenge.lean#L62) |
| $3\,\Theta(CF) \le \Theta(C_3)^2$, $729\,\Theta(C_3) < 728\,\Theta(CF)^2$, $\Theta(CF) > \max\{\frac{4613\Gamma}{2866\Gamma+1}, (85\Gamma/29)^{1/4}\}$ | [`Capflower/Challenge.lean`](formalizations/capflower/Capflower/Challenge.lean) |
| $\sup_n \Theta(K_n^{(3)}) = \lim_n \Theta(K_n^{(3)}) = c_3$ | [`Shannon.Complete.limits`](formalizations/complete-graph/CompleteGraph.lean) |

---

## Lean 4 formalization bundles

| Bundle | Theorems proved | Problems covered |
|---|---|---|
| [formalizations/capset-sunflower/](formalizations/capset-sunflower/) | `capset_record` (`> 2.24540232`), `large_capsets`, `sunflower_record` (`> 1.58629136`), `large_sunflower_free_families` | [Capsets](problems/capsets.md), [Sunflowers](problems/sunflowers.md) |
| [formalizations/capflower/](formalizations/capflower/) | `capflower_unconditional` (`> 1.60930480`), `capflower_of_capset`, `capflower_upper` ($4C^3 \le 27$), `capflower_parabola` ($3C \le \Gamma^2$), `cyclic3_le_two`, and transfer bounds | [Capflower](problems/capflower.md), [Cyclic3](problems/cyclic3.md), [Capsets](problems/capsets.md), [Sunflowers](problems/sunflowers.md) |
| [formalizations/complete-graph/](formalizations/complete-graph/) | `limits` ($\sup_n k_n = c_3$), `c₃_eq_ordered` ($\sup_n o_n = c_3$), `interval_table` ($4 \le n \le 512$ lower & upper), `bounds_refined`, `cube_uniform`, `cube_log`, `upper_three` ($G$) | [Complete 3-uniform](problems/complete-hypergraph.md), [Ordered unique-maximum](problems/ordered-maximum.md), [Capsets](problems/capsets.md), [Sunflowers](problems/sunflowers.md) |
| [formalizations/f2-corners/](formalizations/f2-corners/) | `corners_record` (`> 3.53915`), `large_corner_free_sets`, `corners_bound` (`> 3.539106292`) | [Corners in $\mathbb{F}_2^n \times \mathbb{F}_2^n$](problems/corners/f2.md) |
| [formalizations/f3-corners/](formalizations/f3-corners/) | `corner_record_improved` (`> 7.7945850428046`), `corner_record` (`> 7.7945842860320`), `large_corner_free_sets` | [Corners in $\mathbb{F}_3^n \times \mathbb{F}_3^n$](problems/corners/f3.md) |
| [formalizations/z4-3ap/](formalizations/z4-3ap/) | `quotient_bound` (`> 3.0278865169395296`), `large_sets`, `rate_tendsto`, `ordered_bound` ($6980^{1/8}$), `eight_blocks`, `finite_bound` | [3-APs in $(\mathbb{Z}/4\mathbb{Z})^n$](problems/3-term-aps/z4.md) |
| [formalizations/f5-3ap/](formalizations/f5-3ap/) | `f5_3ap_record` (`> 3.3414732762517136`), `f5_3ap_growth`, `large_f5_3ap_free`, `f5_singleton_bound`, `f5_nonzero_record` (`> 3.3035633513`), `f5_nonzero_growth`, `large_f5_nonzero_3ap_free` | [3-APs in $\mathbb{F}_5^n$](problems/3-term-aps/f5.md) |
| [formalizations/f7-3ap/](formalizations/f7-3ap/) | `f7_threeAP_record` (`> 4.4552977662533764`), `f7_threeAP_rate`, `large_f7_threeAP_free_sets` | [3-APs in $\mathbb{F}_7^n$](problems/3-term-aps/f7.md) |
| [formalizations/f11-3ap/](formalizations/f11-3ap/) | `f11_record` (`> 6.7219410381784628`), `f11_rate_tendsto`, `large_f11_three_ap_free` | [3-APs in $\mathbb{F}_{11}^n$](problems/3-term-aps/f11.md) |
| [formalizations/2026-12-28-capset-sunflower-bound/](formalizations/2026-12-28-capset-sunflower-bound/) | `capset_record` (`> 2.2453769`), `sunflower_record` (`> 1.5860541`), `capset_transfer`, `admissible_two_record` (`> 1.929389206`), `admissible` ($\Theta(A_{k \ge 3}) = 2$) | [Capsets](problems/capsets.md), [Sunflowers](problems/sunflowers.md), [Admissible](problems/admissible.md) |

See also [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md), [HISTORY.md](HISTORY.md), and [notes/](notes/).

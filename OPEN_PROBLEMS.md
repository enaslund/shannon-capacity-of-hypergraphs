# Open Problems

Conjectures and open questions on the hypergraph Shannon capacities catalogued in [CONTENTS.md](CONTENTS.md).

## 1. Capsets and Sunflowers

- **Conjecture 1.1 (Capsets, $C_3$):**
  - (a) $2.25 \le \Theta(C_3)$.
  - (b) $\Theta(C_3) < 2.4$. In particular, the Ellenberg–Gijswijt bound ($\approx 2.7551$) is not tight ([capsets.md](problems/capsets.md); reasoning: [1](https://x.com/Eric_Naslund/status/2138648283840925804), [2](https://x.com/Eric_Naslund/status/2138659916579840225)).
  - *Bounty:* \$1,000 for (a).

- **Conjecture 1.2 (Erdős–Rado 3-sunflowers, $K_n^{(3)}$):** The Erdős–Rado 3-sunflower constant equals $\sqrt{10}$; that is, $c_3 = \sup_n \Theta(K_n^{(3)}) = \sqrt{10}$ ([complete-hypergraph.md](problems/complete-hypergraph.md)).
  - *Bounty:* \$1,000 for a proof or disproof.

- **Conjecture 1.3 (Sunflowers vs. capflower, $S_2, CF$):** $\Theta(S_2) < \Theta(CF)$ ([sunflowers.md](problems/sunflowers.md), [capflower.md](problems/capflower.md); $\Theta(S_2) \le \Theta(CF)$ is proved in Lean 4).

## 2. Arithmetic Progressions

- **Conjecture 2.1 (3-AP torus vs. large-$p$ limit):** The 3-AP torus lifting capacity $c_{\mathbb{T}}$ equals the large-$p$ limit of the finite-field capacities: $c_{\mathbb{T}} = \lim_{p \to \infty} \Theta(P_{p,3})/p$ ([torus-and-large-p.md](problems/3-term-aps/torus-and-large-p.md), [notes/torus-capacity.md](notes/torus-capacity.md)).

- **Conjecture 2.2 (3-APs in $\mathbb{Z}/N\mathbb{Z}$):** $c_{\mathbb{T}}$ determines the exact sharp Behrend constant:
  $$r_3(\mathbb{Z}/N\mathbb{Z}) = N\exp\Bigl(-\bigl(2\sqrt{2\ln(1/c_{\mathbb{T}})} + o(1)\bigr)\sqrt{\ln N}\Bigr).$$

- **Conjecture 2.3 (4-APs in $\mathbb{F}_p^n$):** $\Theta(P_{p,4}) < p$ for every prime $p \ge 5$, where $P_{p,4}$ forbids nonconstant 4-term arithmetic progressions $x, x + d, x + 2d, x + 3d$.

- **Conjecture 2.4 (Seva Lev's $\{0, 1\}$-difference 3-APs in $\mathbb{F}_3^n$):** $\Theta(L_3) < 3$, where the role-ordered relation $L_3$ forbids $x, x + d, x + 2d$ with $d \in \{0, 1\}^n \setminus \{0\}$.

## 3. Corners

- **Conjecture 3.1 (Large-$p$ limit):** The corners torus capacity $c_{\mathbb{T},\angle} = \sqrt{3}/2$ equals the large-$p$ limit of the finite-field capacities: $\lim_{p \to \infty} \Theta(\mathrm{Corners}_p)/p^2 = \sqrt{3}/2$ ([f2.md](problems/corners/f2.md), [f3.md](problems/corners/f3.md)).

- **Conjecture 3.2 (Corners in $(\mathbb{Z}/N\mathbb{Z})^2$):** The torus corners capacity $c_{\mathbb{T},\angle} = \sqrt{3}/2$ determines the exact sharp Behrend-type constant for corner-free sets in $(\mathbb{Z}/N\mathbb{Z})^2$.

- **Conjecture 3.3 (Fixed-$p$ corners):** $\Theta(\mathrm{Corners}_p) < p^2$ for every fixed prime $p$—in particular for $p = 2$ and $p = 3$ ([f2.md](problems/corners/f2.md), [f3.md](problems/corners/f3.md)).

## 4. Open Questions

Questions where we do not yet conjecture the answer.

- **Question 4.1 (Admissible sets, $A_2$):** Is $\Theta(A_2) = 2$? ([admissible.md](problems/admissible.md); currently $1.929389 < \Theta(A_2) \le 2$, while $\Theta(A_k) = 2$ for all $k \ge 3$.)

- **Question 4.2 (Supermultiplicativity for $C_3 \boxtimes S_2$):** Is $\Theta(C_3 \boxtimes S_2) > \Theta(C_3)\,\Theta(S_2)$? ([capsets.md](problems/capsets.md), [sunflowers.md](problems/sunflowers.md).)

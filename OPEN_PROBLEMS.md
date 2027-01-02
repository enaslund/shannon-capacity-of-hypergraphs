# Open Problems

Conjectures and open questions on the hypergraph Shannon capacities catalogued in [CONTENTS.md](CONTENTS.md) and closely related problems.

## 1. Capsets and Sunflowers

### Conjecture 1.1: Capsets

- (a) $2.25 \le \Theta(C_3)$.
- (b) $\Theta(C_3) < 2.4$. In particular, the Ellenberg–Gijswijt bound ($\approx 2.7551$) is not tight ([capsets.md](problems/capsets.md); reasoning: [1](https://x.com/Eric_Naslund/status/2138648283840925804), [2](https://x.com/Eric_Naslund/status/2138659916579840225)).

*Bounty:* \$1,000 for a proof or disproof of (a).

### Conjecture 1.2: Erdős–Rado 3-sunflowers

The Erdős–Rado 3-sunflower constant equals $\sqrt{10}$; that is, $c_3 = \sup_n \Theta(K_n^{(3)}) = \sqrt{10}$ (equivalently, $M_3(r)^2 \le 10^r$ for every $r \ge 1$, since $c_3 \ge \sqrt{10}$ is known; [complete-hypergraph.md](problems/complete-hypergraph.md)).

*Bounty:* \$1,000 for a proof or disproof.

### Conjecture 1.3: Asymptotics of k-sunflowers

Let $\mathrm{SF}_k$ denote the $k$-sunflower capacity $k$-graph on $\lbrace 0, 1 \rbrace$, whose edge set is $\mathrm{Sym}(1, 0, \dots, 0)$ (the $k$-tuples of sum $1$). Then

$$\Theta(\mathrm{SF}_k) = 2 - \frac{1}{k} + o\left(\frac{1}{k}\right) \qquad \text{as } k \to \infty$$

([k-sunflowers.md](problems/k-sunflowers.md)).

### Conjecture 1.4: Sunflowers vs. capflower

We have the strict separation $\Theta(\mathrm{SF_3}) < \Theta(CF)$ ([3-sunflowers.md](problems/3-sunflowers.md), [capflower.md](problems/capflower.md)). Note that $\Theta(\mathrm{SF_3}) \le \Theta(CF)$ is straightforward since $CF$ contains $\mathrm{SF_3}$.

## 2. Arithmetic Progressions

Let $\Theta(P_{p,k})= \lim_{n \to \infty} r_k(\mathbb F_p^n)^{1/n}.$

### Conjecture 2.1: 4-term arithmetic progressions implies an exponential bound

For $\Theta(P_{p,4}) = \lim_{n \to \infty} r_4(\mathbb F_p^n)^{1/n}$, we have an exponential upper bound, that is we have

$$
\Theta(P_{p,4}) < p
$$

for every prime $p \ge 5$ ([f5.md](problems/4-term-aps/f5.md), [f7.md](problems/4-term-aps/f7.md)).

### Conjecture 2.2: 3-AP torus vs. large-p limit

The limit over primes $p \to \infty$ exists and equals the 3-AP torus lifting capacity $c_{\mathbb{T}}$:

$$
\lim_{p \to \infty} \frac{\Theta(P_{p,3})}{p} = c_{\mathbb{T}}
$$

([torus-and-large-p.md](problems/3-term-aps/torus-and-large-p.md), [notes/torus-capacity.md](notes/torus-capacity.md)).

### Conjecture 2.3: Sharp Behrend constant for 3-APs

The torus capacity $c_{\mathbb{T}}$ determines the exact sharp Behrend constant for 3-AP-free subsets of $\mathbb{Z}/N\mathbb{Z}$ (equivalently $\lbrace 1, \dots, N \rbrace$):

$$
r_3(\mathbb{Z}/N\mathbb{Z}) = N\exp\Bigl(-\bigl(2\sqrt{2\ln(1/c_{\mathbb{T}})} + o(1)\bigr)\sqrt{\ln N}\Bigr).
$$

### Conjecture 2.4: Non-tightness of slice-rank bounds for 3-APs

The Ellenberg–Gijswijt bound is not tight for any odd prime $p$, nor in the large-$`p`$ limit. 

That is, 

$$
\Theta(P_{p,3}) < p J_p
$$

for every odd prime $p \ge 3$ and 

$$
\limsup_{p \to \infty} \Theta(P_{p,3})/p < J_\infty = 0.841434\dots.
$$

([torus-and-large-p.md](problems/3-term-aps/torus-and-large-p.md)).

### Conjecture 2.5: Seva Lev binary-difference 3-APs

$\Theta(L_3) < 3$, where $L_3$ is the ordered capacity 3-graph on $\mathbb F_3$ with the three edges $\lbrace (0, 1, 2), (1, 2, 0), (2, 0, 1) \rbrace$ (forbidding $x, x + d, x + 2d$ with $d \in \lbrace 0, 1 \rbrace^n \setminus \lbrace 0 \rbrace$, a boundary case where slice rank gives only the trivial bound $3$; [seva-lev-f3.md](problems/3-term-aps/seva-lev-f3.md)).

### Conjecture 2.6: Monotonicity in odd primes

The quantity

$$\frac{\Theta(P_{p,3})}{p}$$

is a decreasing function of $p$, for odd primes $p$.

## 3. Corners

### Conjecture 3.1: Fixed-p corners

$\Theta(\mathrm{Corners_p}) < p^2$ for every fixed prime $p$—in particular for $p = 2$ and $p = 3$ ([f2.md](problems/corners/f2.md), [f3.md](problems/corners/f3.md), [general primes](problems/corners/torus-and-large-p.md)).

### Conjecture 3.2: Torus corners capacity and large-p limit

The corners torus capacity satisfies $c_{\mathbb T,\angle} = \sqrt{3}/2$, and the large-$`p`$ limit of the finite-field capacities exists and equals it:

$$
\lim_{p \to \infty} \frac{\Theta(\mathrm{Corners_p})}{p^2} = c_{\mathbb T,\angle} = \frac{\sqrt{3}}{2}
$$

Here $c_{\mathbb T,\angle}$ requires [lifting complete corners](problems/corners/torus-and-large-p.md#problem). The [note](notes/corners-torus-and-large-p.pdf) proves $c_{\mathbb T,\angle}^{\mathrm{sum}}=\sqrt{3}/2$ for lifting sums and gives the [known inequalities](problems/corners/torus-and-large-p.md#current-bounds).

### Conjecture 3.3: Sharp Behrend constant for corners

The corners torus capacity $c_{\mathbb T,\angle}$ determines the exact sharp Behrend-type constant for corner-free subsets of $(\mathbb{Z}/N\mathbb{Z})^2$:

$$
r_{\angle}(\mathbb{Z}/N\mathbb{Z}) = N^2\exp\Bigl(-\bigl(2\sqrt{2\ln(1/c_{\mathbb T,\angle})} + o(1)\bigr)\sqrt{\ln N}\Bigr).
$$

The [lower bound](problems/corners/torus-and-large-p.md#connections-and-transfers) follows from Proposition 12 of the [note](notes/corners-torus-and-large-p.pdf).

## 4. Open Questions

Questions where we do not yet conjecture the answer.

### Question 4.1: Admissible sets

Is $\Theta(A_2) = 2$? ([admissible.md](problems/admissible.md); currently $1.929389 < \Theta(A_2) \le 2$, while $\Theta(A_k) = 2$ for all $k \ge 3$.)

### Question 4.2: Supermultiplicativity of capsets and sunflowers

Is $\Theta(C_3 \boxtimes \mathrm{SF_3}) > \Theta(C_3)\thinspace\Theta(\mathrm{SF_3})$? ([capsets.md](problems/capsets.md), [3-sunflowers.md](problems/3-sunflowers.md).)

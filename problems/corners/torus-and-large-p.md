# Corners on the Torus and for Large $p$

[All problems](../../CONTENTS.md) · [Lean statements](../../formalizations/corners-torus-and-large-p/Challenge.lean) · [Proof guide](../../formalizations/corners-torus-and-large-p/README.md) · [Note](../../notes/corners-torus-and-large-p.pdf) · [Open problems](../../OPEN_PROBLEMS.md)

## Problem

For an abelian group $G$, a **corner** in $G \times G$ is a triple $(x, y), (x + h, y), (x, y + h)$ with $h \ne 0$. For a prime $p$, let $r(p, n) = r_\angle(\mathbb F_p^n)$ be the maximum size of a corner-free subset of $\mathbb F_p^n \times \mathbb F_p^n$. Viewing corners as an **ordered capacity 3-graph** on $\mathbb F_p \times \mathbb F_p$ (with edges $((x, y), (x + h, y), (x, y + h))$ for $h \ne 0$), its [Shannon capacity](../../formalizations/corners-torus-and-large-p/Challenge.lean#L41-L42) is

$$
\Theta_\angle(p) = \Theta(\mathrm{Corners_p}) = \lim_{n \to \infty} r(p, n)^{1/n} = \sup_{n \ge 1} r(p, n)^{1/n},
\qquad R(p) = \frac{\Theta_\angle(p)}{p^2}.
$$

We study $R(p)$ as $p \to \infty$ through primes (dimension limit first).

**Torus constant.** On $\mathbb T = \mathbb R/\mathbb Z$ with Haar probability $\mu$, write $\lbrace t \rbrace \in [0, 1)^d$ for the coordinatewise representative of $t \in \mathbb T^d$. The **corners torus constant** is $c_{\mathbb T,\angle} = \sup_{d, q, S} \mu(S)^{1/d}$ over positive integers $d, q$ and measurable $S \subseteq \mathbb T^d \times \mathbb T^d$ such that whenever $(x, y), (x + h, y), (x, y + h) \in S$,

$$
\lbrace q(x + h) \rbrace - \lbrace qx \rbrace = \lbrace q(y + h) \rbrace - \lbrace qy \rbrace \qquad \text{in } \mathbb R^d.
$$

(Denoted $c_{\mathbb T,\angle}^{\mathrm{lift}}$ in the [note](../../notes/corners-torus-and-large-p.pdf); [allowing arbitrary bounded measurable lifts](../../formalizations/corners-torus-and-large-p/Challenge.lean#L223) gives the same rate.) Requiring the stronger **sum-lifting** condition $a(x) + b(y) = c(x + y)$ on $S$ for bounded measurable lifts $a, b, c$ of $t \mapsto qt$ defines $c_{\mathbb T,\angle}^{\mathrm{sum}} \le c_{\mathbb T,\angle}$.

## Current bounds

Put $\beta = \sqrt{3}/2 = 0.8660254\ldots$. The torus constants and normalized prime capacities satisfy

$$
\beta = c_{\mathbb T,\angle}^{\mathrm{sum}} \le c_{\mathbb T,\angle} \le \liminf_{p \to \infty} R(p) \le \limsup_{p \to \infty} R(p) \le 1.
$$

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Exact (lifting sums) | $c_{\mathbb T,\angle}^{\mathrm{sum}} = \sqrt{3}/2$ | Lean 4 | [`Corners.sum_lifting`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L148) (this work) |
| Lower (lifting corners) | $c_{\mathbb T,\angle} \ge \sqrt{3}/2$ | Lean 4 | [`Corners.comparison`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L137) (this work) |
| Lower (every prime $p$) | $\Theta_\angle(p) > (\sqrt{3}/2)p^2$ | Lean 4 | [`Corners.strict_gain`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L287) (this work) |
| Lower (every prime $p$) | $\Theta_\angle(p) \ge (\sqrt{3}/2)p^2$ | Literature (Lean 4) | Strijker (2026), [`finite-corners-diamond`](https://github.com/dhrstrijker/finite-corners-diamond) |
| Upper (exponential base) | $\Theta_\angle(p) \le p^2$ | Trivial ambient bound | [`Corners.theta_le`](../../formalizations/corners-torus-and-large-p/Corners/Growth.lean#L150) |
| Upper (density) | $r(p, n) \le p^{2n} e^{-c(n \log p)^{1/600}}$ | Literature | Jaber–Liu–Lovett–Ostuni–Sawhney (2025), [Theorem 1.1](https://arxiv.org/pdf/2504.07006#page=3) |

For every $\varepsilon > 0$ and all sufficiently large primes, [`Corners.large_prime_gain`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L289) gives the quantitative gain

$$
R(p) \ge \frac{\sqrt{3}}{2} + \left(\frac{6\sqrt{3}}{6^{1/4}} - \varepsilon\right) \frac{e^{-\pi\sqrt{3/2}\thinspace p}}{\sqrt{p}}.
$$

### How the bounds are proved

For **lifting sums**, Riesz rearrangement bounds $\mu(S)$ by the probability that two independent uniform points in a Euclidean unit ball have their sum in the ball, while [fundamental domains of random lattices](../../formalizations/corners-torus-and-large-p/Challenge.lean#L151) match the same rate $\beta = \sqrt{3}/2$ even with $q = 1$ and $a = b = c$ (in [dimension one](../../formalizations/corners-torus-and-large-p/Challenge.lean#L229), both problems have maximum $3/4$).

For the **strict prime gain** $R(p) > \beta$, encoding points as $(x, y, -x - y)$ shows that for odd $p$, a residue on one coordinate predicts the parity of the integer lift on another. Writing $f_v(t) = (2\pi v)^{-1/2} e^{-t^2/(2v)}$ for the centred Gaussian density of variance $v > 0$, [`Corners.odd_gain`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L284) gives $\ln(R(p)/\beta) \ge 4e^{-3\pi^2 v} \int_{p/2}^p f_v(t)\thinspace dt > 0$ and yields the asymptotic gain above. For $p = 2$, a 6-by-5 [finite table](../../formalizations/corners-torus-and-large-p/Corners/Binary/Table.lean) proves $\Theta_\angle(2) > 3.465 > 2\sqrt{3}$ ([`Corners.binary_gain`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L288)).

### Connections and transfers

- **Torus to finite fields:** A corner-lifting set $S$ with dilation $q$ and $p \nmid q$ gives $r(p, kd) \ge p^{2kd}\mu(S)^k / (1 + kdp^2)$ ([`Corners.transfer`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L134)), yielding $R(p) \ge \mu(S)^{1/d}$ for all $p \nmid q$. In the [reverse limit order](../../formalizations/corners-torus-and-large-p/Challenge.lean#L139), $r(p, n)^{1/n}/p^2 \to 0$ as $p \to \infty$ for every fixed $n \ge 1$.
- **Finite groups, integer grids, and communication:** Every $d$-generated finite abelian group $G$ ($d \ge 2$) satisfies $r_\angle(G) \gg |G|^2 \beta^d \sqrt{d}/(d + |G|^{2/d})$ ([`Corners.finite_group`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L236)). On $[N]^2$ and $(\mathbb Z/N\mathbb Z)^2$, this gives $\gg N^2 (\log_2 N)^{1/4} 2^{-2\sqrt{\log_2(4/3)\log_2 N}}$ ([`Corners.behrend`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L243)), a 3-player NOF `Exactly-N` protocol ([`Corners.communication`](../../formalizations/corners-torus-and-large-p/Challenge.lean#L246)), and any larger $c_{\mathbb T,\angle}$ would [improve the exponent](../../formalizations/corners-torus-and-large-p/Challenge.lean#L249).
- **Small primes & 3-AP counterpart:** Dedicated constructions give $\Theta_\angle(2) > 3.53915$ ([f2.md](f2.md)) and $\Theta_\angle(3) > 7.7945850428046$ ([f3.md](f3.md)); see [3-APs on the torus](../3-term-aps/torus-and-large-p.md) and for large $p$ for the one-dimensional 3-AP torus capacity $c_{\mathbb T}$.
- **Open problems:** Fixed-prime exponential upper bounds ([Conjecture 3.1](../../OPEN_PROBLEMS.md#conjecture-31-fixed-p-corners)), whether $\lim_{p \to \infty} R(p) = c_{\mathbb T,\angle} = \sqrt{3}/2$ ([Conjecture 3.2](../../OPEN_PROBLEMS.md#conjecture-32-torus-corners-capacity-and-large-p-limit)), and the sharp Behrend exponent ([Conjecture 3.3](../../OPEN_PROBLEMS.md#conjecture-33-sharp-behrend-constant-for-corners)).

## History

### Lower bounds
- **Elementary baselines:** Restricting $x - y$ to a 3-AP-free set in $\mathbb F_p^n$ gives $\Theta_\angle(p) \ge p\thinspace\Theta(P_{p,3}) \ge p(p + 1)/2$ for odd $p$ (so $R(p) \ge 1/2$), while lifting sums via the centred interval $[-1/2, 1/2)$ gives $R(p) \ge 3/4$.
- **Linial–Shraibman (2021), Green (2021), Hunter (2022):** Linial and Shraibman improved the Behrend grid exponent; Green obtained the exponent constant $2\sqrt{2\log_2(4/3)}$; Hunter gave a torus proof retaining $(\log_2 N)^{1/4}$ (matching the $3/4$ interval rate).
- **Christandl–Fawzi–Ta–Zuiddam (2022), Alman–Błasiok (2023):** Combinatorial degenerations and communication protocols gave $\Theta_\angle(p) \ge p^{3/2}$ and $\Theta_\angle(p) \ge p^{5/3}$.
- **Independent work (2026):** We obtained the grid exponent $2\sqrt{\log_2(4/3)}$ and $\liminf_{p \to \infty} R(p) \ge \beta = \sqrt{3}/2$ independently of [Dylan Strijker](https://github.com/dhrstrijker/corners-diamond). Strijker's [finite-group paper](https://github.com/dhrstrijker/finite-corners-diamond) gives $R(p) \ge \beta$ for every prime; our note adopts his observation of retaining points isolated in their lattice cosets.
- **This repository (2026–2027, Lean 4):** The [note](../../notes/corners-torus-and-large-p.pdf) retains the $(\log_2 N)^{1/4}$ factor at the improved grid exponent and proves $R(p) > \beta$ for every prime $p$ (with $\Theta_\angle(2) > 3.465$, answering [Strijker's binary question](https://github.com/dhrstrijker/finite-corners-diamond/blob/e8be3a935a5e402b79e8f91dbe0b87df85e87ef2/paper/main.tex#L362-L364)), formalized end-to-end in [formalizations/corners-torus-and-large-p/](../../formalizations/corners-torus-and-large-p/).

### Upper bounds
- **Ajtai–Szemerédi (1974), Shkredov (2006):** Proved $r_\angle([N]^2) = o(N^2)$ and quantitative $(\log\log N)^{-c}$ savings.
- **Jaber–Liu–Lovett–Ostuni–Sawhney (2025):** Proved quasipolynomial density bounds in every finite abelian group (no exponential saving below $p^{2n}$ at fixed $p$).
- **Lifting sums (2026):** Strijker identified the Euclidean-ball ceiling for the sum condition; the [note](../../notes/corners-torus-and-large-p.pdf) proves $c_{\mathbb T,\angle}^{\mathrm{sum}} = \sqrt{3}/2$ across three distinct lifts and arbitrary dilations, leaving the full corners torus constant $c_{\mathbb T,\angle}$ open.

## References

- M. Ajtai and E. Szemerédi, *Sets of lattice points that form no squares*, Studia Sci. Math. Hungar. 9 (1974), 9–11.
- I. D. Shkredov, *On a generalization of Szemerédi's theorem*, Proc. London Math. Soc. 93 (2006), 723–760 ([arXiv:math/0503639](https://arxiv.org/abs/math/0503639)).
- N. Linial and A. Shraibman, *Larger corner-free sets from better NOF Exactly-$`N`$ protocols* (2021), [arXiv:2102.00421](https://arxiv.org/abs/2102.00421).
- B. Green, *Lower bounds for corner-free sets* (2021), [arXiv:2102.11702](https://arxiv.org/abs/2102.11702).
- M. Christandl, O. Fawzi, H. Ta, and J. Zuiddam, *Larger corner-free sets from combinatorial degenerations*, ITCS 2022 ([arXiv:2111.08262](https://arxiv.org/abs/2111.08262)).
- Z. Hunter, *Corner-free sets via the torus* (2022), [arXiv:2209.10012](https://arxiv.org/abs/2209.10012).
- J. Alman and J. Błasiok, *Matrix multiplication and number on the forehead communication* (2023), [arXiv:2302.11476](https://arxiv.org/abs/2302.11476).
- M. Jaber, Y. P. Liu, S. Lovett, A. Ostuni, and M. Sawhney, *Quasipolynomial bounds for the corners theorem* (2025), [arXiv:2504.07006](https://arxiv.org/abs/2504.07006).
- D. Strijker, [*A √2 improvement in the lower bound for corner-free sets in [N]²*](https://github.com/dhrstrijker/corners-diamond/blob/main/paper/main.tex) and [*Corner-free sets in finite abelian groups beyond FunSearch*](https://github.com/dhrstrijker/finite-corners-diamond/blob/main/paper/main.tex) (2026).
- E. Naslund, [*Larger corner-free sets from random lattices*](../../notes/corners-torus-and-large-p.pdf) ([LaTeX](../../notes/corners-torus-and-large-p.tex) · [Lean 4](../../formalizations/corners-torus-and-large-p/)).

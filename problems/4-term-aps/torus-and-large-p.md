# 4-Term Arithmetic Progressions on the Torus and for Large $p$ ($\mathbb{T}^d$, $P_{p,4}$)

[All problems](../../CONTENTS.md) · [Open problems](../../OPEN_PROBLEMS.md)

## Problem

For a prime $p \ge 5$, let $P_{p,4}$ be the **role-ordered 4-ary relation**
$$P_{p,4} = \{(a, a + d, a + 2d, a + 3d) : a, d \in \mathbb{F}_p\}$$
on $\mathbb{F}_p$, and write $r_4(\mathbb{F}_p^n)$ for the maximum size of a subset of $\mathbb{F}_p^n$ with no nonconstant 4-term arithmetic progression. By Cartesian products and Fekete's lemma, $\Theta(P_{p,4}) = \lim_{n \to \infty} r_4(\mathbb{F}_p^n)^{1/n} = \sup_{n \ge 1} r_4(\mathbb{F}_p^n)^{1/n}$ exists.

The central asymptotic quantities are the normalized large-$p$ growth rate
$$\liminf_{p \to \infty} \frac{\Theta(P_{p,4})}{p} \qquad \Bigl(\text{and } \limsup_{p \to \infty} \frac{\Theta(P_{p,4})}{p}\Bigr)$$
and the companion 4-AP torus capacity $c_{\mathbb{T},4}$, defined via measurable sets $E \subseteq \mathbb{T}^d$ admitting continuous potential-gap witnesses $DF(X_0, X_1, X_2, X_3) = F(X_0) + F(X_3) - F(X_1) - F(X_2) \ge \gamma \|Lh\|_2^2$ (or equivalently via generic integer rotations $\theta \in \mathbb{T}^n$ forcing $\|h\theta\|_\infty < \delta$ on every 4-AP step $h$).

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower (all primes $p \ge 5$) | $\Theta(P_{p,4}) > 0.584400\,p$ | Pending migration | Inherited from 3-APs ($\Theta(P_{p,4}) \ge \Theta(P_{p,3})$; see [3-term-aps/torus-and-large-p.md](../3-term-aps/torus-and-large-p.md)) |
| Lower (torus $\mathbb{T}^d$) | $c_{\mathbb{T},4} \ge 0.583100$ | Pending migration | Inherited from 3-APs ($c_{\mathbb{T},4} \ge c_{\mathbb{T}}$); standalone 4-AP $L = 2$ reducible torus witness reaches `0.567241` (`2027-01-01-4ap-torus`) |
| Lower (selected primes $7 \le p \le 83$) | $\sqrt{26}$ ($p = 7$), $\sqrt{52}$ ($p = 11$), `> 11.4695` ($p = 19$), … | Pending migration | 4-AP potential-gap supports and signed recursions beating $0.584400\,p$ through $p = 83$ (`2027-01-01-4ap-torus`, migration pending) |
| Lower (all primes $p \ge 5$) | $\Theta(P_{p,4}) \ge 0.580517\,p$ | Literature (Lean 4) | Inherited from Donahue (Dec 2026), [`SignedTowerBehrend`](https://github.com/0thernes/erdos142-signed-tower-behrend-25053376/releases/tag/v1.0.0) |
| Upper (exponential base) | $\Theta(P_{p,4}) \le p$ | Trivial ambient bound | No exponential saving $\Theta(P_{p,4}) < p$ is known for any prime $p \ge 5$ |
| Upper (density) | $O_p(p^n / n^c)$ in $\mathbb{F}_p^n$; $O(N / (\log N)^c)$ in $[N]$ | Literature | Green–Tao (2012 Ia; 2017 III) |

### How the bounds are proved

Every 3-AP-free set is trivially 4-AP-free, so the uniform odd-modulus 3-AP lower bound $\Theta(P_{p,3}) > 0.584400\,p$ and the 3-AP torus lifting rate $c_{\mathbb{T}} \ge 0.583100$ immediately give $\Theta(P_{p,4}) > 0.584400\,p$ for every prime $p \ge 5$ and $c_{\mathbb{T},4} \ge 0.583100$.

For 4-AP-specific constructions (`2027-01-01-4ap-torus`, migration pending), a finite support $S \subseteq \mathbb{F}_p^d$ equipped with a potential $f$ whose 4-AP gap $Df(x, y, z, w) = f(x) + f(w) - f(y) - f(z)$ is strictly positive on every nonconstant progression yields $\Theta(P_{p,4}) \ge |S|^{1/d}$ by equal-count slicing. Integer-certified 2D supports give $\sqrt{26} \approx 5.09902$ ($0.7284\,p$) at $p = 7$, $\sqrt{52} \approx 7.21110$ ($0.6556\,p$) at $p = 11$, $\sqrt{68} \approx 8.24621$ ($0.6343\,p$) at $p = 13$, and $\sqrt{105} \approx 10.24695$ ($0.6028\,p$) at $p = 17$; finite signed recursions built on the parity potential $f(r) = r^2 + 2p\,\mathbf{1}_{r\text{ odd}}$ beat $0.584400\,p$ through $p = 83$ (e.g. `> 11.46954` at $p = 19$ and `> 18.40625` at $p = 31$). On the torus, any compact witness satisfying $DF \ge \gamma\|Lh\|_2^2$ transfers to $\Theta(P_{p,4}) \ge p\mu(E)^{1/d}$ for all $p \nmid L$, to $c_{\mathbb{T},4} \ge \mu(E)^{1/d}$, and to 4-AP-free subsets of $\mathbb{Z}/N\mathbb{Z}$ of density $\gg (\log N)^{1/4}\,2^{-2\sqrt{2\log_2(1/r)\log_2 N}}$ for every $r < \mu(E)^{1/d}$ (while a naive condition forbidding two-torsion steps without dilation hits a sharp $1/2$ barrier).

On the upper side, slice-rank methods have not yielded an exponential saving for 4-APs in $\mathbb{F}_p^n$; the best upper bounds rely on the $U^3$-norm inverse theorem (Green–Tao, 2012 Ia for $\mathbb{F}_p^n$; Green–Tao, 2017 III for integers).

### Connections and transfers

- **Smallest prime $p = 5$:** See [4-term APs in $\mathbb{F}_5^n$](f5.md), where the 6D Führer–Taranchuk norm graph and translated-block label recycling reach `> 3.823779` ($\approx 0.7648 \times 5$).
- **3-term AP comparison:** Compare with [3-term APs on the torus and for large $p$](../3-term-aps/torus-and-large-p.md), where Ellenberg–Gijswijt proves $\limsup_{p \to \infty} \Theta(P_{p,3})/p \le J_\infty \approx 0.841434$.
- **Open problem:** Conjecture 2.4 in [OPEN_PROBLEMS.md](../../OPEN_PROBLEMS.md) asks whether $\Theta(P_{p,4}) < p$ for every prime $p \ge 5$ (and it remains open whether $c_{\mathbb{T},4} > c_{\mathbb{T}}$ or $\liminf_{p \to \infty} \Theta(P_{p,4})/p$ can be pushed strictly past the 3-AP constant).

## History

### Lower bounds
- **Rankin (1961):** Generalized Behrend's (1946) spherical construction to $k$-APs in $\{1, \dots, N\}$, preserving the $\exp(-c\sqrt{\log N})$ density scale for $k = 4$ (later refined by Elkin, Green–Wolf, and O'Bryant).
- **Lin–Wolf (2010) & Führer–Taranchuk (2024):** Algebraic polynomial constructions over $\mathbb{F}_q^n$ reached $q^{5n/6}$ for 3-line-evasive (hence 4-AP-free) sets (`arXiv:2403.18611`), which is strong for small $q$ (especially $q = 5$) but sublinear in $p$ as $p \to \infty$.
- **Elsholtz–Klahn–Lipnik (2023):** Explicit digit-set constructions for $k$-AP-free sets in $\mathbb{Z}_m^n$ (`arXiv:2211.02588`), achieving base $(p + 3)/2$ for $k = 4$ and $p \equiv 3 \pmod 4$ (ratio $\to 1/2$ as $p \to \infty$) alongside improved small-prime tables.
- **3-AP torus-tower inheritance (2024–2026):** Uniform 3-AP constructions automatically yield 4-AP lower bounds: Elsholtz–Proske–Sauermann (2024, $\sqrt{7/24}\,p \approx 0.54006\,p$), Elsholtz–Roth (Nov 2026, $0.554993\,p$), Donahue (Dec 2026, Lean 4 $0.580517\,p$), and this project's `> 0.584400 p` (torus `≥ 0.583100`).
- **This project (Jan 2027):** Dedicated 4-AP potential-gap supports ($p = 7, 11, 13, 17$) and finite signed recursions beat $0.584400\,p$ on primes up to $p = 83$, alongside an $L = 2$ two-type reducible torus witness at `0.567241` (`2027-01-01-4ap-torus`; migration to this repository pending).

### Upper bounds
- **Szemerédi (1975):** Proved $r_4(N) = o(N)$ and $r_4(\mathbb{F}_p^n) = o_p(p^n)$.
- **Gowers (1998):** Introduced higher-order uniformity norms ($U^3$) to prove $r_4(N) = O(N / (\log\log N)^c)$.
- **Green–Tao (2009; revised 2012 Ia & 2017 III):** Proved $r_4(\mathbb{F}_p^n) = O_p(p^n / n^{2^{-22}})$ (`arXiv:1205.1330`) and the polylogarithmic integer bound $r_4(N) = O(N / (\log N)^c)$ (`arXiv:1705.01703`; cf. Leng–Sah–Sawhney, 2024, `arXiv:2402.17995` for $k \ge 5$).

## References

- R. A. Rankin, *Sets of integers containing not more than a given number of terms in arithmetical progression*, Proc. Roy. Soc. Edinburgh Sect. A 65 (1961), 332–344.
- E. Szemerédi, *On sets of integers containing no $k$ elements in arithmetic progression*, Acta Arith. 27 (1975), 199–245.
- W. T. Gowers, *A new proof of Szemerédi's theorem for arithmetic progressions of length four*, Geom. Funct. Anal. 8 (1998), 529–551.
- B. Green and T. Tao, *New bounds for Szemerédi's theorem, I: Progressions of length 4 in finite field geometries*, Proc. Lond. Math. Soc. 98 (2009), 365–392.
- B. Green and T. Tao, *New bounds for Szemerédi's theorem, Ia: Progressions of length 4 in finite field geometries revisited* (2012), [arXiv:1205.1330](https://arxiv.org/abs/1205.1330).
- B. Green and T. Tao, *New bounds for Szemerédi's theorem, III: A polylogarithmic bound for $r_4(N)$*, Mathematika 63 (2017), 944–1040 ([arXiv:1705.01703](https://arxiv.org/abs/1705.01703)).
- Y. Lin and J. Wolf, *Subsets of $\mathbb{F}_q^n$ containing no $k$-term progressions*, European J. Combin. 31 (2010), 1398–1403.
- C. Elsholtz, B. Klahn, and G. F. Lipnik, *Large Subsets of $\mathbb{Z}_m^n$ without Arithmetic Progressions*, Des. Codes Cryptogr. 91 (2023), 3829–3854 ([arXiv:2211.02588](https://arxiv.org/abs/2211.02588)).
- J. Leng, A. Sah, and M. Sawhney, *Improved Bounds for Szemerédi's Theorem* (2024), [arXiv:2402.17995](https://arxiv.org/abs/2402.17995).
- J. Führer and V. Taranchuk, *Large line-free sets and their applications*, Combinatorica 46 (2026), Paper No. 35 ([arXiv:2403.18611](https://arxiv.org/abs/2403.18611)).
- C. Elsholtz, L. Proske, and L. Sauermann, *New lower bounds for three-term progression free sets in $\mathbb{F}_p^n$* (2024), [arXiv:2401.12802](https://arxiv.org/abs/2401.12802).
- C. Elsholtz and A. Roth, *A tower of reducible sets and new lower bounds for three-term progression-free sets in $\mathbb{F}_p^n$ and in the integers* (Nov 2026), [arXiv:2611.40206](https://arxiv.org/abs/2611.40206).
- A. S. Donahue, *SignedTowerBehrend* (Dec 2026), [Lean 4 release v1.0.0](https://github.com/0thernes/erdos142-signed-tower-behrend-25053376/releases/tag/v1.0.0).

# 3-Term Arithmetic Progressions on the Torus and for Large $p$ ($\mathbb{T}^d$, $P_m$)

[All problems](../../CONTENTS.md) · [Open problems](../../OPEN_PROBLEMS.md) · [Tracker](https://teorth.github.io/optimizationproblems/constants/4c.html)

## Problem

For an odd integer $m \ge 3$ (in particular an odd prime $p$), let $P_m$ be the **role-ordered** ternary relation $x + z = 2y$ on $\mathbb{Z}/m\mathbb{Z}$ with fixed midpoint slot $y$. Write $\Theta(P_m) = \lim_{n \to \infty} r_3((\mathbb{Z}/m\mathbb{Z})^n)^{1/n}$.

The central asymptotic quantity is the normalized exponential growth rate as $p \to \infty$:
$$
c_{\mathrm{AP}} = \liminf_{p \to \infty} \frac{\Theta(P_p)}{p} \qquad \Bigl(\text{and } \limsup_{p \to \infty} \frac{\Theta(P_p)}{p}\Bigr).
$$

The [torus capacity note](../../notes/torus-capacity.md) defines $c_{\mathbb T}$ by requiring that one dilation lift every progression in a torus set to a real progression. It shows that the integer definition gives the same constant and proves $c_{\mathbb T}\le c_{\mathrm{AP}}$ and $C_{4c}^{\mathrm{old}}\le\sqrt{8\log_2(1/c_{\mathbb T})}$ for the original Behrend constant.

## Current bounds

| Direction | Bound | Evidence | Source |
|---|---:|---|---|
| Lower (all odd $m \ge 3$) | $\Theta(P_m) > 0.584400\,m$ | Pending migration | Exact integer certificate (nested quotient recursions; migration pending) |
| Lower (torus $\mathbb{T}^d$) | $c_{\mathbb{T}} \ge 0.583100$ | Pending migration | Exact integer C++ verifier (two-preimage torus pairs + plane tests; migration pending) |
| Lower (all odd $m \ge 3$) | $\Theta(P_m) \ge 0.580517\,m$ | Literature (Lean 4) | Donahue (Dec 2026), [`SignedTowerBehrend`](https://github.com/0thernes/erdos142-signed-tower-behrend-25053376/releases/tag/v1.0.0) |
| Upper ($p \to \infty$) | $\limsup_{p \to \infty} \Theta(P_p)/p \le 0.841434373$ ($J_\infty$) | Literature | Ellenberg–Gijswijt (2017); Blasiak et al. (2017) |

Here $J_\infty = \inf_{x > 0} \frac{1 - e^{-x}}{x e^{-x/3}} \approx 0.8414343723\ldots$.

### How the bounds are proved

The uniform lower bound $\Theta(P_m) > 0.584400\,m$ for every odd $m \ge 3$ (which immediately yields $\liminf_{p \to \infty} \Theta(P_p)/p \ge 0.584400$) is proved by nested quotient recursions with overlapping midpoint blocks and reserve coordinates on odd cyclic groups, verified by an exact integer certificate (to be migrated into this repository when ready).

For the upper bound, the Ellenberg–Gijswijt polynomial / slice-rank bound gives $r_3(\mathbb F_p^n) \le (J_p p)^n$ for every odd prime $p$, and Blasiak et al. (2017) evaluated the limit $\lim_{p \to \infty} J_p = J_\infty \approx 0.84143437\ldots$.

### Connections and transfers

- **Reducible sets on the torus.** A 3-AP-free measurable subset of $\mathbb{T}^d$ has measure zero. A related extremal problem concerns *reducible* sets $E$, where every nonempty finite subset contains a point that is not the midpoint of two distinct others. [Elsholtz–Roth, Remark 7.4 and Proposition 7.5](https://arxiv.org/pdf/2611.40206#page=26) give the finite cyclic comparison
  $$
  \sup_{d,\; E \subseteq \mathbb{T}^d \text{ reducible}} \mu(E)^{1/d} \;\le\; \liminf_{p \to \infty} \frac{\Theta(P_p)}{p} \;\le\; J_\infty \approx 0.841434\ldots
  $$
  On the torus itself, constructions in this project reach $c_{\mathbb{T}} \ge 0.583100$ (migration pending), improving on Gu's $0.580518$ row-state sets and Donahue's $0.58064$ folded-seam construction.
- **Individual small moduli:** $m = 3$ ([capsets.md](../capsets.md)), $m = 4$ ([z4.md](z4.md)), $m = 5$ ([f5.md](f5.md)), $m = 7$ ([f7.md](f7.md)), and $p = 11$ ([f11.md](f11.md)).
- **Corners counterpart:** See [corners on the torus](../corners/torus-and-large-p.md) and for large $p$ for the two-dimensional corners torus capacity $c_{\mathbb T,\angle}$.
- **Open questions:** Whether the torus lifting capacity $c_{\mathbb{T}}$ equals $\lim_{p \to \infty} \Theta(P_{p,3})/p$ ([Conjecture 2.2](../../OPEN_PROBLEMS.md#conjecture-22-3-ap-torus-vs-large-p-limit)), whether it gives the sharp Behrend constant ([Conjecture 2.3](../../OPEN_PROBLEMS.md#conjecture-23-sharp-behrend-constant-for-3-aps)), and whether $\limsup_{p \to \infty} \Theta(P_{p,3})/p < J_\infty$ ([Conjecture 2.4](../../OPEN_PROBLEMS.md#conjecture-24-non-tightness-of-slice-rank-bounds-for-3-aps)).

## History

### Lower bounds
- **Salem–Spencer (1942) & Behrend (1946):** Restricting coordinates to $\{0, 1, \dots, (p - 1)/2\}$ avoids wrap-around modulo $p$ and gives $r_3(\mathbb F_p^n) \ge ((p + 1)/2)^{n - o(n)}$, establishing the $c = 1/2$ barrier for over 80 years (sharpest $o(n)$ factor by Elsholtz–Pach, 2020).
- **Elsholtz–Proske–Sauermann (2024):** First breakthrough past $c = 1/2$: introduced non-midpoint reducibility lifting and a reducible subset of $[0, 1)^2$ of area $7/24$, proving $\Theta(P_m) \ge \sqrt{7/24}\,m \approx 0.540062\,m$ for all $m \ge 2$ (and with Zach Hunter gave the first quasipolynomial improvement to Behrend's 1946 bound in $\{1, \dots, N\}$).
- **Elsholtz–Roth (Nov 2026):** Constructed an inductive tower of reducible sets in tori $[0, 1)^d$ of arbitrary dimension, lifting the uniform constant to $c = 0.554993$ for all $m \ge 2$ and proving the slice-rank ceiling $\mu(E)^{1/d} \le J_\infty$ on reducible torus sets.
- **AI-assisted & Lean 4 torus / Behrend wave (Nov–Dec 2026; full leaderboard at [`teorth/optimizationproblems` Entry 4c](https://teorth.github.io/optimizationproblems/constants/4c.html)):**
  - *Improved 2D blocks & apex-notched towers (Nov 27 – Dec 15):* Lean 4 improvements on 2D blocks (`555tery`, `73/250`, `PALOMAR-2026-12-13-000020`; Van Horn) and apex-notched Elsholtz–Roth towers (LaVerdi, Kawane, Bendkule, Çıracıoğlu at rate `538150/960000 ≈ 0.56057`, Lean 4 + GPT-6.3 Astra/Claude).
  - *Row-state $h$-memory & folded-seam torus constructions (Dec 14–31):* Alex Gu introduced explicit row-state $h$-memory torus sets $K_d(x, t, \sigma, h) \subset \mathbb{T}^d$ jumping to $c \approx 0.580518$ ($C \le 2.5053338$). Signed second-order memory refinements (Kawane, Donahue, Tiruviluamala, Wright, Lewis) included Donahue's end-to-end Mathlib Lean 4 formalizations (`SignedTowerBehrend` giving odd-modulus $(0.580517\,m)^n$ and `RowMemoryBehrend` at $C \le 2.505332611$), followed by Donahue's Dec 31 folded-seam construction at exact rational rate `3629/6250 = 0.58064` ($C \le 2.5049$).
- **This project (Dec 2026):** Directed midpoint lifts (`> 0.581283 m`) and nested quotient recursions with overlapping midpoint blocks pushed the uniform odd-modulus bound to **$\Theta(P_m) > 0.584400\,m$** for all odd $m \ge 3$ and $c_{\mathbb{T}} \ge 0.583100$ on the torus (migration to this repository pending).

### Upper bounds
- **Brown–Buhler (1982) / Frankl–Graham–Rödl (1987) / Meshulam (1995):** Qualitative density theorems and Fourier-analytic $O(p^n / n)$ bounds.
- **Ellenberg–Gijswijt (2017) & Blasiak et al. (2017):** Extending Croot–Lev–Pach (2017), proved $r_3(\mathbb F_p^n) \le (J_p p)^n$ with $\lim_{p \to \infty} J_p = J_\infty \approx 0.84143437\ldots$ (finite-$n$ $\sqrt{n}$ saving by Jiang, 2021).

## References

- R. Salem and D. C. Spencer, *On sets of integers which contain no three terms in arithmetical progression*, Proc. Nat. Acad. Sci. U.S.A. 28 (1942), 561–563.
- F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*, Proc. Nat. Acad. Sci. U.S.A. 32 (1946), 331–332.
- R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*, J. Combin. Theory Ser. A 71 (1995), 168–172.
- E. Croot, V. F. Lev, and P. P. Pach, *Progression-free sets in $\mathbb{Z}_4^n$ are exponentially small*, Ann. of Math. 185 (2017), 331–337 ([arXiv:1605.01506](https://arxiv.org/abs/1605.01506)).
- J. S. Ellenberg and D. Gijswijt, *On large subsets of $\mathbb F_q^n$ with no three-term arithmetic progression*, Ann. of Math. 185 (2017), 339–343 ([arXiv:1605.09223](https://arxiv.org/abs/1605.09223)).
- J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin, and C. Umans, *On cap sets and the group-theoretic approach to matrix multiplication*, Discrete Anal. (2017), Paper No. 3 ([arXiv:1605.06702](https://arxiv.org/abs/1605.06702)).
- C. Elsholtz and P. P. Pach, *Caps and progression-free sets in $\mathbb{Z}_m^n$*, Des. Codes Cryptogr. 88 (2020), 2133–2170 ([arXiv:1903.08266](https://arxiv.org/abs/1903.08266)).
- Z. Jiang, *Improved explicit upper bounds for the Cap Set Problem* (2021), [arXiv:2103.06481](https://arxiv.org/abs/2103.06481).
- C. Elsholtz, L. Proske, and L. Sauermann, *New lower bounds for three-term progression free sets in $\mathbb F_p^n$* (2024), [arXiv:2401.12802](https://arxiv.org/abs/2401.12802).
- C. Elsholtz, Z. Hunter, L. Proske, and L. Sauermann, *Improving Behrend's construction: sets without arithmetic progressions in integers and over finite fields* (2024), [arXiv:2406.12290](https://arxiv.org/abs/2406.12290).
- C. Elsholtz and A. Roth, *A tower of reducible sets and new lower bounds for three-term progression-free sets in $\mathbb F_p^n$ and in the integers* (Nov 2026), [arXiv:2611.40206](https://arxiv.org/abs/2611.40206).
- Selected Dec 2026 Zenodo / Palomar / Lean 4 milestones: 555tery ([PALOMAR-2026-12-13-000020](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000020&version=1)), R. R. Kawane ([10.5281/zenodo.25133048](https://doi.org/10.5281/zenodo.25133048), [10.5281/zenodo.25235911](https://doi.org/10.5281/zenodo.25235911)), F. E. Çıracıoğlu ([10.5281/zenodo.25229180](https://doi.org/10.5281/zenodo.25229180)), A. Gu ([row-state $h$-memory construction](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/313f0c257094b1c48ebd01b0a9d8598ae73de5a9/behrend-constant)), and A. S. Donahue ([10.5281/zenodo.25266985](https://doi.org/10.5281/zenodo.25266985), [SignedTowerBehrend Lean 4](https://github.com/0thernes/erdos142-signed-tower-behrend-25053376/releases/tag/v1.0.0), and [folded-seam release](https://github.com/0thernes/erdos142-folded-seam-25049/releases/tag/v1.0.1)).
- Community AI-assisted & Lean 4 tracker: [`teorth/optimizationproblems` Entry 4c](https://teorth.github.io/optimizationproblems/constants/4c.html).

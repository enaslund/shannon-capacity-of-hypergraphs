# Torus capacity for three-term arithmetic progressions

**Definition.** Let $c_{\mathbb T}$ be the supremum of $\mu(S)^{1/d}$
over positive integers $d,q$ and measurable sets $S\subseteq\mathbb T^d$
such that for every $x,y,z\in S$,

$$
x+z=2y \text{ in }\mathbb T^d
\quad\Longrightarrow\quad
\lbrace qx\rbrace+\lbrace qz\rbrace=2\lbrace qy\rbrace
\text{ in }\mathbb R^d.
$$

Here $\mathbb T=\mathbb R/\mathbb Z$, $\mu$ is Haar probability measure,
and $\lbrace x\rbrace\in[0,1)^d$ is the coordinatewise representative.

## Why it matters

The constant measures how far we can push Behrend's construction on
the torus.

Write $r_3(X)$ for the largest size of a subset of $X$ containing no
nonconstant three-term progression, and $r_3(N)$ for
$r_3(\lbrace1,\ldots,N\rbrace)$. For every $\varepsilon>0$,

$$
r_3(N)\gg_\varepsilon N\thinspace 2^{-\left(\sqrt{8\log_2(1/c_{\mathbb T})}
+\varepsilon\right)\sqrt{\log_2 N}}.
$$

In other words,

$$
\limsup_{N\to\infty}
\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}
\le \sqrt{8\log_2(1/c_{\mathbb T})}.
$$

The interval $[0,1/2)$ with $q=1$ recovers Behrend's coefficient
$2\sqrt2$. Any set with $a=\mu(S)^{1/d}>1/2$ improves it. The
[conjecture for problem 4c](https://github.com/teorth/optimizationproblems/issues/1732)
is that the integer ratio converges to the upper bound above.

Furthermore, as $p$ runs through the odd primes,

$$
c_{\mathbb T}\le\liminf_{p\to\infty}\lim_{n\to\infty}
\frac{r_3(\mathbb F_p^n)^{1/n}}{p}
\le J_\infty=0.8414343723\ldots,
$$

where $J_\infty$ is the limiting constant computed by
[Blasiak, Church, Cohn, Grochow, Naslund, Sawin and Umans, (4.11)](https://arxiv.org/pdf/1605.06702#page=20).
[Conjecture 2.2](../OPEN_PROBLEMS.md#conjecture-22-3-ap-torus-vs-large-p-limit) asserts that the outer
limit over primes exists and equals $c_{\mathbb T}$.

To beat $1/2$ we need even $q$. If $2x=2y$ in $S$, the triple $(x,y,x)$
forces $qx=qy$. For odd $q$ this gives $x=y$, so $S$ meets each
$2^d$-point fibre of doubling at most once and $\mu(S)\le2^{-d}$.

## Proof of the bounds

Put $n=kd$ and $H(y)=\lVert\lbrace qy\rbrace\rVert_2^2\in[0,n)$.
For $y-h,y,y+h\in S^k$, the lifting condition gives

$$
H(y-h)+H(y+h)-2H(y)
=2\lVert\lbrace q(y+h)\rbrace-\lbrace qy\rbrace\rVert_2^2
\ge 2\lVert qh\rVert_\infty^2,
$$

where $\lVert\cdot\rVert_\infty$ is the maximum circle distance to zero.
For $\eta>0$, partition $[0,n)$ into $\lceil n/\eta^2\rceil$ half-open intervals of
length at most $\eta^2$. Take the interval $I$ for which the layer
$P=\lbrace y\in S^k:H(y)\in I\rbrace$ has largest measure. On this
layer the left side is strictly less than $2\eta^2$, so

$$
\mu(P)\ge\frac{a^n}{1+n/\eta^2},
\qquad y-h,y,y+h\in P\ \Longrightarrow\ \lVert qh\rVert_\infty<\eta.
$$

**Finite fields.** Fix an odd prime $p\nmid q$ and take $\eta=1/p$.
Every nonzero step $h$ on the grid $(\tfrac1p\mathbb Z/\mathbb Z)^n$
has $\lVert qh\rVert_\infty\ge1/p$. Thus
$\lbrace u\in\mathbb F_p^n:b+u/p\in P\rbrace$ is progression-free.
Averaging over $b$ gives

$$
r_3(\mathbb F_p^n)\ge p^n\mu(P)\ge\frac{(pa)^n}{1+np^2}.
$$

Take $n$-th roots and let $k\to\infty$ at fixed $p$. This gives
$a\le\Theta(P_p)/p$, where $\Theta(P_p)=\lim_n r_3(\mathbb F_p^n)^{1/n}$
exists by supermultiplicativity. Only finitely many primes divide $q$,
so take the prime liminf and then the supremum over $S,d,q$.
[Ellenberg–Gijswijt](https://arxiv.org/pdf/1605.09223#page=2) and
[Blasiak et al., (4.11)](https://arxiv.org/pdf/1605.06702#page=20)
give the upper bound $J_\infty=\inf_{s>0} e^{s/3}(1-e^{-s})/s$.

**Integers.** Take $\eta=N^{-1/n}/4$. For uniform $\alpha\in\mathbb T^n$,
the probability that $\lVert qr\alpha\rVert_\infty<\eta$ for some
$1\le r\le N$ is at most $N(2\eta)^n=2^{-n}$. Choose $\alpha$ avoiding
these events. The integers $1\le j\le N$ with $b+j\alpha\in P$ are
progression-free, so averaging over $b$ gives

$$
r_3(N)\ge \frac{Na^n}{1+16nN^{2/n}}.
$$

For $0<a<1$, choose $n$ to be the multiple of $d$ nearest to
$\sqrt{2\log_2 N/\log_2(1/a)}$. This balances the losses
$n\log_2(1/a)$ and $2\log_2 N/n$. Let $N\to\infty$ and then
$a\to c_{\mathbb T}$.

## An equivalent integer definition

The same $c_{\mathbb T}$ is the largest $\lambda\in[0,1]$ such that
for every $0<\delta<\lambda$ and all sufficiently large $n$, there are
$A\subseteq\mathbb Z$ of density at least $(\lambda-\delta)^n$ and
$\theta\in\mathbb T^n$ with dense multiples such that

$$
j-r,j,j+r\in A\quad\Longrightarrow\quad
\lVert r\theta\rVert_\infty<\delta.
$$

Density means $\lim_{M\to\infty}|A\cap[-M,M]|/(2M+1)$.

**From the torus to the integers.** Choose $S,d,q$ with
$a>c_{\mathbb T}-\delta$. For $n=kd+s$, $0\le s<d$, apply the layer
argument with $\eta=\delta$ to
$S^k\times\lbrace t\in\mathbb T:\lbrace qt\rbrace<1/2\rbrace^s$.
The extra coordinates satisfy the lifting condition since their real
midpoint defects are integers in $(-1,1)$. Choose $\alpha$ with dense
multiples. By the ergodic theorem, for almost every $b$ the set
$A=\lbrace j\in\mathbb Z:b+j\alpha\in P\rbrace$ has density

$$
\mu(P)\ge\frac{a^{kd}2^{-s}}{1+n/\delta^2}.
$$

Take $\theta=q\alpha$, which also has dense multiples. A step $r$ in
$A$ gives a step $r\alpha$ in $P$, so $\lVert r\theta\rVert_\infty<\delta$.
The $n$-th root of the density bound tends to $a$.

**From the integers to the torus.** We show that a single example
$A,\theta$ of density $\beta$ with $\delta<1/2$ gives
$c_{\mathbb T}\ge(1-\delta)\beta^{1/n}$.

Let $T$ be the shift times rotation by $\theta$ on
$\lbrace0,1\rbrace^{\mathbb Z}\times\mathbb T^n$. Average the orbit of
$(1_A,0)$ over $[-M,M]$ and take an ergodic component $\nu$ of a weak
limit with $\nu(E)\ge\beta$, where $E$ is the event that the zeroth
symbol is one. This is possible since $E$ is clopen. If
$\lVert r\theta\rVert_\infty\ge\delta$, the clopen triple event
$E\cap T^{-r}E\cap T^{-2r}E$ misses the orbit and hence its closure.

Write the Kronecker factor as rotation by $g$ on a compact abelian group
$G$ with Haar probability $m$. The torus coordinate characters are eigenfunctions,
so they give a continuous homomorphism $\pi:G\to\mathbb T^n$ with
$\pi(g)=\theta$, onto by density. Put $F=\mathbb E_\nu(1_E\mid G)$ and

$$
C(h)=\int_G F(x)F(x+h)F(x+2h)\thinspace dm(x).
$$

For $w(t)=\max(0,\lVert t\rVert_\infty-\delta)$ we have

$$
0=\lim_{N\to\infty}\frac1N\sum_{r=1}^N
w(r\theta)\nu(E\cap T^{-r}E\cap T^{-2r}E)
=\int_G w(\pi h)C(h)\thinspace dm(h).
$$

For the second equality, approximate $w$ uniformly by character sums.
Write $\chi(r\theta)=\overline{\chi(t)}\chi(t+r\theta)$ in the torus
coordinate $t$. Absorb these factors at times $0,r$, apply
[Bergelson–Host–Kra, Theorem 4.4](https://sites.math.northwestern.edu/~kra/papers/synd.pdf#page=22)
with $k=2$ to replace the indicators by $F$, and use equidistribution
of $rg$. Translation continuity in $L^1$ makes $C$ continuous, so
$C(h)>0$ implies $\lVert\pi h\rVert_\infty\le\delta$ for every $h$.

Let $D=\lbrace F>0\rbrace$, of measure at least $\beta$. For a small
neighborhood $W$ of zero defined by finitely many characters, set

$$
V=\lbrace x:m((x+W)\cap D)>\tfrac23m(W)\rbrace.
$$

Such neighborhoods form a basis at zero. By translation continuity,
the local averages converge to $1_D$ in $L^1$, so we can ensure
$m(V)\ge\beta-\varepsilon$. If $x,x+h,x+2h\in V$, the union bound gives
a positive measure of shifts in $W$ putting all three points in $D$.
Hence $C(h)>0$.

The characters defining $W$ and $\pi$ give a quotient $G\to H$ onto a
closed subgroup of a finite-dimensional torus. Both $V$ and $\pi$
descend to $V'$ and $\pi'$ since $W$ is invariant under the kernel. Progressions in
$V'$ lift by lifting the start and step. The identity component
$H^0\simeq\mathbb T^\ell$ still maps onto $\mathbb T^n$ since $H/H^0$
is finite. Clearing denominators of a rational right inverse of its
integer matrix gives $L:\mathbb T^n\to H^0$ with $\pi'L=qI_n$ for
some positive integer $q$.

Since multiplication by $q$ preserves Haar measure, averaging over
$b\in H$ gives a set

$$
S=\lbrace t:b+Lt\in V',\ \lbrace qt\rbrace\in(0,1-\delta)^n\rbrace,
\qquad \mu(S)\ge(\beta-\varepsilon)(1-\delta)^n.
$$

Each step $h$ in $S$ gives a step $Lh$ in $V'$, so
$\lVert qh\rVert_\infty=\lVert\pi'(Lh)\rVert_\infty\le\delta$.
In each coordinate both successive differences after lifting are
congruent to the same $v\in[-\delta,\delta]$ and have magnitude less
than $1-\delta$. Thus both equal $v$. This proves the lifting condition.
Let $\varepsilon\downarrow0$ to get $c_{\mathbb T}\ge(1-\delta)\beta^{1/n}$.
For admissible $\lambda$ this gives $c_{\mathbb T}\ge(1-\delta)(\lambda-\delta)$.
Let $\delta\downarrow0$.

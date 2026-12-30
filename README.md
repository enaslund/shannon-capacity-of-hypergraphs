# Shannon capacity of hypergraphs

For the **capset hypergraph** $C_3$ and the **Erdős–Szemerédi sunflower hypergraph** $S_2$, we prove

$$
\Theta(C_3) > 2.24539135
\qquad\text{and}\qquad
\Theta(S_2) > 1.58627520998283678947690703086481.
$$

For **every sufficiently large** $n$, both statements hold.

- There is a **capset** in $\mathbb{F}_3^n$ with more than $(2.24539135)^n$ points.
  It contains no three-term arithmetic progression $x, x+d, x+2d$ with $d \ne 0$.
- There is a **sunflower-free family** of more than $(1.58627520998283678947690703086481)^n$ subsets of $\{1,\ldots,n\}$.
  No three distinct members $A,B,C$ satisfy $A\cap B = A\cap C = B\cap C$.

## Admissible sets

Independent sets in powers of $A_2$ are the admissible sets used in
[Edel’s extended product construction](https://arxiv.org/pdf/2209.10045#page=2).
They play a role in the recursion for sunflower-free sets and capsets. Let $A_n$
denote the generalization to $n$ nonzero symbols. We prove

$$
\Theta(A_2)>1.929389206059749833994664655182
\qquad\text{and}\qquad
\Theta(A_n)=2 \quad\text{for every }n\ge 3.
$$

## Why the bounds hold for every sufficiently large dimension

Write $\alpha_m(H)$ for the largest independent set size in the $m$-th
power of $H$. The Shannon capacity is
$\Theta(H)=\sup_{m\ge 1}\alpha_m(H)^{1/m}$.

A code is an independent set of words. A strict bound $\Theta(H)>b$
gives a code of some length $k$ with
$M>b^k$ words. Write $n=qk+s$ with $0\le s<k$. Concatenating $q$ copies
of the code and appending $s$ fixed coordinates gives $M^q$ words of
length $n$. Since $M^{q/n}$ tends to $M^{1/k}>b$, the resulting code
has more than $b^n$ words for every sufficiently large $n$.

## Quotient recursion

In this repository we prove new lower bounds for various capacity problems using a new recursive approach that I call *quotient recursion* that can actually solve Hypergraph capacity problems.

Quotient recursion groups words into blocks and records which triples of
blocks can contain a forbidden configuration. We can then use a construction
for one hypergraph inside a construction for another. For example, our
[seven-coordinate construction](formalizations/2026-12-28-capset-sunflower-bound/Shannon/LowerBounds.lean#L68-L87)
turns **any** lower bound $3/2 \le r \le \Theta(S_2)$ into a capset bound

$$
\Theta(C_3)^7 \ge 192r - 32 + \frac{6}{r-1}.
$$

Taking $r=3/2$ gives $\Theta(C_3)^7 \ge 268$. The stronger decimal bound
above uses further inequalities and the numerical certificates.

## Lean formalization

The [capset and sunflower bounds](formalizations/2026-12-30-capset-sunflower-bound/Solution.lean) and the [other three theorems](formalizations/2026-12-28-capset-sunflower-bound/Solution.lean) are proved in Lean 4.
The Lean kernel checks the numerical certificates for
[capsets](formalizations/2026-12-30-capset-sunflower-bound/Shannon/AxialCertificate.lean),
[sunflowers](formalizations/2026-12-30-capset-sunflower-bound/Shannon/SunCertificate.lean) and
[admissible sets with two nonzero symbols](formalizations/2026-12-28-capset-sunflower-bound/Shannon/AdmCertificate.lean).
The three decimal bounds are exact rationals in Lean.

The [new proof guide](formalizations/2026-12-30-capset-sunflower-bound/README.md) and the [earlier guide](formalizations/2026-12-28-capset-sunflower-bound/README.md) explain
the definitions, the five kernel-checked theorems, and how to reproduce
the numerical calculations. All Lean sources and certificate data are included.

[Eric Naslund](https://github.com/enaslund) · [Lean proofs and certificates](formalizations/2026-12-30-capset-sunflower-bound/) · [Apache-2.0](LICENSE)

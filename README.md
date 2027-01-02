# Shannon capacity of hypergraphs

[All problems & bounds](CONTENTS.md) · [Open problems](OPEN_PROBLEMS.md) · [Notes](notes/) · [History](HISTORY.md)

In this repository, we study upper and lower bounds for a large number of Shannon capacity problems for hypergraphs, see the CONTENTS.md above. In particular, for the **capset hypergraph** $C_3$ and the **Erdős–Szemerédi 3-sunflower hypergraph** $\mathrm{SF_3}$, we prove

$$
\Theta(C_3) > 2.24540232
\qquad\text{and}\qquad
\Theta(\mathrm{SF_3}) > 1.58629136
$$

For **every sufficiently large** $n$, both statements hold.

- There is a **capset** in $\mathbb F_3^n$ with more than $(2.24540232)^n$ points.
  It contains no three-term arithmetic progression $x, x+d, x+2d$ with $d \ne 0$.
- There is a **sunflower-free family** of more than $(1.58629136)^n$ subsets of $\lbrace 1,\ldots,n \rbrace$.
  No three distinct members $A,B,C$ satisfy $A\cap B = A\cap C = B\cap C$.

## Quotient recursion

In this repository almost all of the new lower bounds for capacity problems are proven using a new recursive approach that I call *quotient recursion* that can actually solve Hypergraph capacity problems.

Quotient recursion groups words into blocks and records which triples of
blocks can contain a forbidden configuration. We can then use a construction
for one hypergraph inside a construction for another. For example, our
[seven-coordinate construction](formalizations/2026-12-28-capset-sunflower-bound/Shannon/LowerBounds.lean#L68-L87)
turns **any** lower bound $3/2 \le r \le \Theta(\mathrm{SF_3})$ into a capset bound

$$
\Theta(C_3)^7 \ge 192r - 32 + \frac{6}{r-1}.
$$

Taking $r=3/2$ gives $\Theta(C_3)^7 \ge 268$. The stronger decimal bound
above uses further inequalities and the numerical certificates.

## Lean formalization

All of the bounds proven in this repository are formalized in Lean in [formalizations](formalizations/).

The [capset and sunflower bounds](formalizations/capset-sunflower/Solution.lean) and the [other three theorems](formalizations/2026-12-28-capset-sunflower-bound/Solution.lean) are proved in Lean 4.
The Lean kernel checks the numerical certificates for
[capsets](formalizations/capset-sunflower/Shannon/AxialCertificate.lean),
[sunflowers](formalizations/capset-sunflower/Shannon/SunCertificate.lean) and
[admissible sets with two nonzero symbols](formalizations/2026-12-28-capset-sunflower-bound/Shannon/AdmCertificate.lean).
The three decimal bounds are exact rationals in Lean.

The [new proof guide](formalizations/capset-sunflower/README.md) and the [earlier guide](formalizations/2026-12-28-capset-sunflower-bound/README.md) explain
the definitions, the five kernel-checked theorems, and how to reproduce
the numerical calculations. All Lean sources and certificate data are included.

[Eric Naslund](https://github.com/enaslund) · [Lean proofs and certificates](formalizations/capset-sunflower/) · [Apache-2.0](LICENSE)

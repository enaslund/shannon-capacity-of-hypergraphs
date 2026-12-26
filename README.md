# Shannon capacity of hypergraphs

[Eric Naslund](https://github.com/enaslund) · [Lean proofs and certificates](formalizations/2026-12-26-capset-sunflower-bound/) · [Apache-2.0](LICENSE)

In this repository we prove new lower bounds for various capacity problems using a new recursive approach that I call *quotient recursion* that can actually solve Hypergraph capacity problems.

## Results

The Shannon capacity $\Theta(H)$ measures how fast the largest independent
set grows in powers of $H$. If $\alpha_m(H)$ is the largest size in the
$m$-th power, then

$$
\Theta(H) = \sup_{m \ge 1} \alpha_m(H)^{1/m}.
$$

| Hypergraph | Capacity | Lean proof |
|---|---|---|
| Capset hypergraph $C_3$ | $\Theta(C_3) > 2.242213659$ | [Capsets](formalizations/2026-12-26-capset-sunflower-bound/Records.lean#L38-L39) |
| Erdős–Szemerédi sunflower hypergraph $S_2$ | $\Theta(S_2) > 1.583327478$ | [Sunflowers](formalizations/2026-12-26-capset-sunflower-bound/Records.lean#L29-L30) |
| Edel’s admissible sets $A_2$ | $\Theta(A_2) > 1.920892213$ | [Two nonzero symbols](formalizations/2026-12-26-capset-sunflower-bound/Records.lean#L35-L36) |
| Generalized admissible hypergraphs $A_n$ | $\Theta(A_n) = 2$ for every $n \ge 3$ | [Exact capacity](formalizations/2026-12-26-capset-sunflower-bound/Shannon/Admissible.lean#L386) |

All four results are formalized in Lean 4. The three decimal bounds are
rounded down here. Their proofs use the supplied numerical certificates
and Lean’s compiled evaluator (`native_decide`). The equality for $n \ge 3$
is checked by the Lean kernel alone.

## How the problems are connected

A capset is a subset of $\mathbb{F}_3^m$ with no three distinct points
summing to zero. A sunflower consists of three distinct sets whose pairwise
intersections are all equal. Independent sets in powers of $A_2$
are precisely the admissible sets used to combine smaller capsets in [Edel’s extended product construction](https://arxiv.org/pdf/2209.10045#page=2).

Quotient recursion groups words into blocks and records which triples of
blocks can contain a forbidden configuration. We can then use a construction
for one hypergraph inside a construction for another. For example, our
[seven-coordinate construction](formalizations/2026-12-26-capset-sunflower-bound/Shannon/LowerBounds.lean#L68-L87)
turns **any** lower bound $3/2 \le r \le \Theta(S_2)$ into a capset bound

$$
\Theta(C_3)^7 \ge 192r - 32 + \frac{6}{r-1}.
$$

Taking $r=3/2$ gives $\Theta(C_3)^7 \ge 268$. The stronger decimal bound
above uses further inequalities and the numerical certificates.

## Formalization

The [proof guide](formalizations/2026-12-26-capset-sunflower-bound/README.md) explains
the definitions, the five kernel-checked theorems, and how to reproduce
the numerical calculations. All Lean sources and certificate data are included.

# Shannon capacity of hypergraphs

[All problems & bounds](CONTENTS.md) · [Open problems](OPEN_PROBLEMS.md) · [Notes](notes/) · [History](HISTORY.md)

How many points of $\mathbb F_3^n$ can we choose without taking a whole
affine line? We prove in Lean that **every sufficiently large** $n$
admits such a set, called a *capset*, of size greater than $2.24540232^n$.

We also prove that there are sunflower-free families of more than
$1.58629136^n$ subsets of an $n$-element set
for every sufficiently large $n$. In terms of Shannon capacity, the
two bounds are

$$
\Theta(C_3)>2.24540232
\qquad\text{and}\qquad
\Theta(S_2)>1.58629136.
$$

[Statements](formalizations/capset-sunflower/Challenge.lean) ·
[Proofs](formalizations/capset-sunflower/Solution.lean) ·
[Proof guide and verification](formalizations/capset-sunflower/README.md)

## From words to sets

A ternary relation $H$ specifies which triples of letters are *weak*.
In a code, three words that form a weak triple at every coordinate
must all be equal. The test allows repetitions.

* For $C_3$, a triple in $\mathbb F_3$ is weak if $x+y+z=0$, or
  equivalently $x+z=2y$. Thus a code is a capset.
* For $S_2$, the words are indicator vectors of sets. A triple is weak
  if the number of ones is zero, one or three. Across all coordinates
  this says $A\cap B=A\cap C=B\cap C$. Testing distinct sets excludes
  sunflowers. Testing $(A,A,B)$ also excludes $A\subsetneq B$. One
  layer of any sunflower-free family contains at least a $1/(n+1)$
  fraction of its members and has no containments.

Write $\alpha_n(H)$ for the largest code size in length $n$. Then
$\Theta(H)=\sup_{n\ge1}\alpha_n(H)^{1/n}$. If $1\le b<\Theta(H)$, some
length $m$ admits $M>b^m$ words. Write $n=qm+s$ with $0\le s<m$.
[Concatenating](formalizations/capset-sunflower/Shannon/CodeGrowth.lean)
$q$ copies and padding the last $s$ coordinates gives $M^q$ words.
The ratio $M^q/b^n=(M/b^m)^q/b^s$ eventually exceeds one.

## Quotient recursion

Group words into blocks. Record which triples of blocks can contain
a weak triple, then use a construction on the block labels together
with constructions inside the blocks. For instance, a
[seven-coordinate construction](formalizations/2026-12-28-capset-sunflower-bound/Shannon/LowerBounds.lean#L68-L87)
turns any $3/2\le r\le\Theta(S_2)$ into the bound

$$
\Theta(C_3)^7\ge192r-32+\frac{6}{r-1}.
$$

At $r=3/2$ this gives $\Theta(C_3)^7\ge268$. The stronger decimal bounds
combine many such inequalities. Lean checks both the constructions
and the arithmetic. All decimal bounds denote exact rationals.

## Admissible sets

Independent sets in powers of $A_2$ are the admissible sets used in
[Edel’s extended product construction](https://arxiv.org/pdf/2209.10045#page=2).
Both arguments use them. For the generalization $A_k$ with $k$ nonzero
symbols, the [earlier formalization](formalizations/2026-12-28-capset-sunflower-bound/README.md)
proves

$$
\Theta(A_2)>1.929389206059749833994664655182
\qquad\text{and}\qquad
\Theta(A_k)=2 \quad\text{for every } k\ge3.
$$

[Eric Naslund](https://github.com/enaslund) · [Apache-2.0](LICENSE)

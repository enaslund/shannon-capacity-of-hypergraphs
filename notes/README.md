# Notes

Short, self-contained mathematical notes and proofs (Markdown, LaTeX, or PDF) supporting the problems catalogued in [`problems/`](../problems/)—such as equivalences between definitions, transfer arguments, and upper bounds that are too detailed for a problem overview page or not yet formalized in Lean 4 under [`formalizations/`](../formalizations/).

- [Torus capacity for three-term arithmetic progressions](torus-capacity.md)
  ([Lean proof](../formalizations/torus-capacity-note/README.md))
  proves the equivalence of the lifting and integer definitions, compares
  the torus constant with finite-field capacities, and derives the
  corresponding Behrend bound.
- [Larger corner-free sets from random lattices](corners-torus-and-large-p.pdf)
  ([LaTeX](corners-torus-and-large-p.tex) · [Lean proof](../formalizations/corners-torus-and-large-p/README.md) · [Problem](../problems/corners/torus-and-large-p.md))
  determines the rate for lifting sums, compares the rate for lifting
  corners with finite-field capacities, and proves
  $\Theta_\angle(p)>(\sqrt{3}/2)p^2$ for every prime $p$.

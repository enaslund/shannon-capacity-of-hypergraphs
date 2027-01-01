# Torus capacity for three-term arithmetic progressions

This project proves the results of the [note](../../notes/torus-capacity.md).
The [statement](TorusNote/Statement.lean) imports only Mathlib. It starts
with the lifting condition, defines the torus supremum and the integer
predicate, and collects the claims in `TorusNote.Results`.
The [proof](TorusNote.lean) is `TorusNote.main_results`.

In particular, the set of admissible integer rates has a **greatest**
element, and that element is the supremum of the torus rates. The
formalization uses symmetric natural density and the maximum of the
circle distances. It allows repetitions in every progression test.

| Result | Where to read the proof |
| --- | --- |
| The half-open interval gives $2\sqrt2$, and an improvement requires even $q$ | [Examples](TorusNote/Examples.lean) and [Layer](TorusNote/Layer.lean) |
| The energy identity, layer measure, and padding | [Layer](TorusNote/Layer.lean) and [Examples](TorusNote/Examples.lean) |
| The finite-field bound and existence of the inner limit | [Finite](TorusNote/Finite.lean) |
| The prime liminf lies between $c_{\mathbb T}$ and $J_\infty$ | [Finite](TorusNote/Finite.lean) and [the root module](TorusNote.lean) |
| $0.8414343723<J_\infty<0.8414343724$ | [Constant](TorusNote/Constant.lean) |
| The finite integer bound, the limsup and the bound for every $\varepsilon>0$ | [Integer](TorusNote/Integer.lean) and [Asymptotic](TorusNote/Asymptotic.lean) |
| The integer maximum and the bound from a single example | [Equivalence](TorusNote/Equivalence.lean) |

The two conjectures in the note remain open. Neither is a hypothesis.
[The companion project](../torus-and-large-p-3ap/) supplies the common
torus definitions, tensor products, slicing, finite-code growth,
slice-rank estimates, and the integer optimization. The proof identifies
the code sizes with Mathlib's `addRothNumber` on the full finite grid.
For integers, `rothNumberNat N` uses the translate $\lbrace 0,\ldots,N-1\rbrace$.

## The two transfers

[Rotation](TorusNote/Rotation.lean) samples both the origin and direction.
For distinct $j,k$ the map $(b,\alpha)\mapsto(b+j\alpha,b+k\alpha)$
is a surjective homomorphism, so the two samples are independent.
The strong law for pairwise independent variables gives the exact density.
Applying it on a countable basis also gives dense multiples.

The converse uses finite Fourier analysis in place of the note's ergodic
argument. [Transfer](TorusNote/Transfer.lean) proves that for any
$r,\eta>0$ a single integer example of density $\beta$ gives a measurable
set of measure at least $\beta-\eta$ whose steps satisfy
$\lVert qh\rVert_\infty<\delta+6r$.

1. [Cyclic](TorusNote/Cyclic.lean) embeds $[-i,i]$ in an odd cyclic group
   of order greater than $4i$. Every progression on the embedded set
   lifts back to the integers. Rounding the rotation to the grid costs
   less than $r$ at every point of the window.
2. [Removal](TorusNote/Removal.lean) proves the key finite approximation
   statement. After an arbitrarily small loss, any triple that nearly
   forms a progression in finitely many character coordinates yields
   a genuine progression nearby in the designated coordinates.
   A [mean-square argument](TorusNote/Regular.lean) supplies two
   approximations at different accuracies. The coarse approximation
   selects the points to [retain](TorusNote/Deletion.lean). The fine
   approximation controls [local counts](TorusNote/Local.lean) using
   [Fourier inversion and Parseval](TorusNote/Fourier.lean).
3. [Section](TorusNote/Section.lean) extends the coordinate functionals
   on the generic rotation into the rationals and clears finitely many
   denominators. This gives a torus homomorphism acting by $q$ on the
   designated coordinates. [Kronecker](TorusNote/Kronecker.lean) puts
   its image in the closure of the limiting rotation.
4. [Average](TorusNote/Average.lean) averages integer translates in
   $[-i-R,i+R]$, where $R$ is fixed before $i$ tends to infinity.
   The same translate works for all three points of the
   [pullback](TorusNote/Pullback.lean). [Trim](TorusNote/Trim.lean)
   cuts each coordinate to width $1-\delta-6r$. Sending both errors
   to zero gives $c_{\mathbb T}\ge(1-\delta)\beta^{1/n}$.

## Verification

Keep the two project directories side by side under `formalizations/`.
Run these commands in `formalizations/torus-capacity-note/` with Lean
managed by elan. The toolchain and Mathlib revision are pinned.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker TorusNote
```

[Audit.lean](Audit.lean) checks the main theorem and the supporting
declarations against the allowed axioms `propext`, `Classical.choice`,
and `Quot.sound`. The last command replays the project's declarations
through Lean's kernel.

To recheck the main theorem and its dependencies in an empty kernel
environment, export the proof after the build. The export is large, so
keep it in the ignored build directory.

```sh
lake env leanexport TorusNote -- TorusNote.main_results > .lake/build/torus.export
lake env leanchecker --from-export .lake/build/torus.export
```

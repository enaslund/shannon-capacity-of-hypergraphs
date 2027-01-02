# Seva Lev’s problem over the field of order three

Write $r(n)$ for the largest size of a subset of $\mathbb F_3^n$ containing
no triple $x,x+d,x+2d$ with $d\in\lbrace 0,1\rbrace^n\setminus\lbrace 0\rbrace$. Let $M(n)$ be
the ordinary capset maximum. We use $L=\Theta(L_3)$ and $C=\Theta(C_3)$.

[Challenge.lean](SevaLev/Challenge.lean) gives the statements over Mathlib.
[Solution.lean](SevaLev/Solution.lean) proves them in `Shannon`, with
local definitions in `Shannon.Lev`. Every decimal denotes an exact rational.

| Capset input | Proved lower bound | Theorem |
| --- | --- | --- |
| $M(6)\ge112$, proved here | $L>2.58729124$ | `seva_lev_unconditional` |
| $C\ge2.24540232$ | $L>2.60900157$ | `seva_lev_design_short` |
| $C\ge2.2454031561$ | $L>2.60900193$ | `seva_lev_design_decimal` |

The last two rows have explicit hypotheses. The same ten triples used
in the sunflower construction give the [112-point cap](SevaLev/Hill.lean).

Mathlib is the sole direct dependency. In a separate project with
`seva-lev-f3` and `capset-sunflower` available, the capset capacities
are definitionally equal. The second row then applies directly to the
existing Lean proof.

```lean
import SevaLev.Solution
import Shannon.AxialCertificate

example : 2.60900157 < Shannon.Lev.capacity Shannon.Lev.L3 :=
  Shannon.seva_lev_design_short Shannon.Axial.record.le
```

## Transfers

The [block](SevaLev/Block.lean) and [finite proofs](SevaLev/Finite.lean)
give, for every $n\ge0$,

$$
r(8n)\ge189^n M(2n)M(n),\qquad r(2n)\ge3^n M(n).
$$

Thus $L^8\ge189C^3$ and $L^2\ge3C$. The theorem `seva_lev_blocks`
also constructs a set of the stated size for any two input caps.
The ordered relation keeps the three roles fixed across coordinates.
`isCode_iff_levFree` identifies its codes with injectively indexed
progression-free sets. `seva_lev_growth` proves $r(n)^{1/n}\to L$.

Let $S(z)$ be the weighted capacity of the binary relation excluding
exactly two ones, with letter weights $1,z$. For $z>0$,
`seva_lev_sunflower` proves

$$
L\ge\min\left\lbrace
  \big(27 C^3(1+6S(z))\big)^{1/8},
  \big(9 C^2(1+2S(z)/z)\big)^{1/6}
\right\rbrace.
$$

[Weighted rates](SevaLev/Weighted.lean) allow a constant factor independent
of the length. [Substitution](SevaLev/Substitution.lean) groups coordinates
by their outer letter and chooses an inner code on each group.
[The residual argument](SevaLev/Residual.lean) reuses one binary alphabet
through arbitrarily many blocks. Slicing by its word leaves a fixed
factor that disappears after taking roots. [Transfer.lean](SevaLev/Transfer.lean)
applies this argument to the two parts of the block.

[The design proof](SevaLev/Design.lean) uses a [bitset test](SevaLev/Masks.lean)
on 187 distinct masks. It exchanges positions 5 and 6 so the six split
positions are consecutive. Each split doubled letter gives two choices.
The resulting 998 words and the ten-mask substitution yield

$$
S(z)^{18}\ge786z^{14}+212z^{12},\qquad
S(z)^6\ge S(10z^3).
$$

[Bounds.lean](SevaLev/Bounds.lean) composes three substitutions with
the design. `seva_lev_design_transfer` gives the resulting test for
any capset lower bound using just rational operations.
`large_seva_lev_free` and `large_seva_lev_free_of_cap` give the set-size
consequences in every sufficiently large dimension.

## Verification

Run these commands in this directory with the pinned Lean toolchain.

```sh
export LEAN_NUM_THREADS=2
lake build
lake comparator
```

The optional `lake comparator --paranoid` checks the solution with all
bundled kernels. To run just the two external checkers below alongside
Lean’s kernel with two workers each, use a temporary configuration.

```sh
python3 - <<'PY'
import json, pathlib, subprocess
cfg = json.loads(pathlib.Path("comparator.json").read_text())
prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
cfg["external_kernels"] = {
    name: [f"{prefix}/bin/{name}", "--verified", "--jobs=2"]
    for name in ("con-ron", "con-leche")
}
pathlib.Path(".lake/two-workers.json").write_text(json.dumps(cfg))
PY
lake comparator --config .lake/two-workers.json
```

A local run with Lean 4.35.0-rc3 exported 74.2 MiB for the challenge
and 86.3 MiB for the solution. The two-worker results below measure
each bundled checker separately on the solution export.

| Checker | Time | Peak RSS |
| --- | ---: | ---: |
| `con-ron` | 24.0 s | 461 MiB |
| `con-leche` | 19.0 s | 275 MiB |

The only placeholders are in the challenge. The solution uses
`propext`, `Classical.choice`, and `Quot.sound`. The supplied masks and
every numerical inequality are checked in Lean. [Codes.lean](SevaLev/Codes.lean)
and the mask test adapt elementary proofs from this repository’s
[capset-sunflower development](https://github.com/enaslund/shannon-capacity-of-hypergraphs/tree/b49ebbf0762b6f4d1c155df7e8f2922316e4bc62/formalizations/capset-sunflower).
[The submission metadata](formalization.yaml) identifies the sources and
maps the statements to the Lean theorems.

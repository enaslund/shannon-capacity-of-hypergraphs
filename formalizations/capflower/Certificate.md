# Checking the lower bound by hand

This is a guide to the [48 inequalities](Capflower/Certificate.lean).
To check the numerical part, run `python3 check_certificate.py` from this
directory with Python 3.9 or later. The [script](check_certificate.py)
reads the two tables in the Lean source and uses only the Python standard
library. It calculates the tangent inequality below with exact fractions.
Lean checks the proofs of the inequalities and verifies the final
contradiction independently.

Fix one valuation $V$ attaining $C=\Theta(CF)$. Denote its weighted
values on $S_2$, $C_3$ and $A_2$ by $S$, $K$ and $A$. The argument uses
$g=K(1,1,1)\ge\Theta(C_3)$ and the right derivative
$\lambda=\inf_{t>0}(S(t,1)-1)/t$.

The [cube](Capflower/Cube.lean) gives $S(2C,g)\le C^3$. Suppose
$dC\le1$ with $d=(2866+1/g)/4613$. Dividing by $C^3$ and using
monotonicity gives $S(2d^2,gd^3)\le1$. This is where the proposed
rational function enters. We will rule out the last inequality.

## Supporting lines

For each frequency $p$ in the [binary list](Capflower/Parameters.lean),
choose $x_p,y_p>0$ with $S(x_p,y_p)=1$. Choose the point maximizing
$x^p y^{1-p}$ in the unit ball. The derivative toward any other point
in the ball is nonpositive. The same argument on $K(a,a,b)$ gives
$a_q,b_q>0$ at each ternary frequency $q$, with $K(a_q,a_q,b_q)=1$.
Hence

$$
L_p(x,y)=p\thinspace x/x_p+(1-p)y/y_p\le S(x,y),
$$

$$
T_q(a,b)=(1-q)a/a_q+q\thinspace b/b_q\le K(a,a,b).
$$

Read the lists in [Parameters](Capflower/Parameters.lean) from index zero.
For brevity write $x_i,y_i,L_i$ for the coordinates and line at binary
frequency $p_i$, and $a_i,b_i,T_i$ for their ternary counterparts at
$q_i$. Each pair in the [certificate](Capflower/Certificate.lean) gives
a positive multiplier and a row. Here are six of the eight row types.

| Row | Expression bounded above by one |
|---|---|
| `.loY i` | $(1-p_i)/y_i$ |
| `.contact i j` | $L_j(x_i,y_i)$ |
| `.slope i` | $y_i+\lambda x_i$ |
| `.uniform j` | $T_j(1/g,1/g)$ |
| `.trit i j` | $T_j(a_i,b_i)$ |
| `.cube i` | $L_i(2d^2,gd^3)$ |

For example, `.loY` evaluates the binary line at $(0,1)$. The two
`.cube` rows use $p_{18}=0.452$ and $p_{19}=0.482$.
The remaining two types use products of normalized factors.

## Four ternary positions

Each `.quad` row uses four normalized ternary factors. Give letter
zero weight $b_i$ and each other letter weight $a_i$. Split the product
according to the sum $s$ of the four letters. A weak triple has three
section labels summing to zero.

In each section choose two sets from the following indices.

| Set | Indices |
|---|---|
| Doubled | 5, 7, 10, 15, 16, 20, 21, 23 |
| Singleton | 13, 17, 25, 14, 22, 26 |

Read $i=x+3y+9z$ in base three. Multiply $(x,y,z)$ componentwise by
$(1,1,-1)$, $(1,-1,1)$ or $(-1,1,-1)$ according as $s=0,1,2$.
Append the unique last letter giving sum $s$. [The finite checks](Capflower/Sections.lean)
show that both sets are independent and a mixed line uses two points
of the doubled set. Write $D_s,E_s$ for the sums of product weights.
The two nonzero sections have the same sums. Therefore

$$
K(B_1,B_1,B_0)\le 1,\qquad B_s=S(D_s,E_s).
$$

For [`.quad i j k l q s t`](Capflower/Products.lean), choose ternary
factors $i,j,k,l$ in this order. The row is
$T_t(L_s(D_1,E_1),L_q(D_0,E_0))\le 1$.

## The three parity inequalities

At a binary position use weights $(t,1)$ with $t=x_p/y_p$. At a
ternary position use $(t,t,1)$ with $t=a_q/b_q$ or $t=1$. The last
letter in each case means absent. Put $w=t$ or $2t$, respectively,
for the total weight of the present letters. The value of the full
product is the product $P$ of the factors $1/y_p$, $1/b_q$ or $g$.

Track lower bounds $O,E$ for the values of words with an odd or a
positive even number of present positions. At two positions start with
$O=w_1+w_2$ and $E=w_1w_2$. Adjoining a position gives the following
[lower bounds](Capflower/ParityRecord.lean).

| Class | Lower bound |
|---|---|
| Odd | $S(wE,O+w)$ |
| Positive even, binary | $S(wO,E)$ |
| Positive even, ternary | $K(tO,tO,E)$ |

For example, odd words that use the last position and at least one
earlier position come from the old even class. Their complement in the
odd class consists of the old odd words and words using just the new
position. A mixed reading must use the first group twice.

On three positions the even class can also start from
$K(w_1w_2,w_1w_3,w_2w_3)$. Average its first two arguments by symmetry
and convexity before using a ternary line. The [instructions](Capflower/ParityProgram.lean)
allow different orders for the odd and even estimates and verify that
they describe the same set of positions before using them together.

In a weak triple containing the empty word the other two supports
coincide. This gives the signed relation with the empty word at its
center. Averaging the arms and applying the signed endpoint estimate gives

$$
\frac{1/\lambda+O+E}{2}\le A(1,O,E)\le P.
$$

Divide by $P$ and replace the intermediate values by supporting lines.
This yields one inequality per `.parity` row.

### Reading the first two instructions

The first list of a parity row gives the positions in order. The
notation `.bit i` means $t=x_i/y_i$, `.trit i` means $t=a_i/b_i$, and
`.unit` means $t=1$ at a ternary position. The second list specifies
how to obtain the two estimates.

* `.pair i j` starts the estimates on positions $i,j$.
* `.step r i k s j l` computes the odd estimate by going back $r$
  records and adding position $i$ with line $k$. The even estimate
  uses $s,j,l$ in the same way. Zero refers to the latest record.
* `.triangle r i k u v w l` has the same odd estimate. For the even
  estimate it uses the triangle on $u,v,w$ and ternary line $T_l$,
  averaging the two products involving $u$.

The [binary line numbers](Capflower/Lines.lean) start with
$(x,y)\mapsto x$ and $(x,y)\mapsto y+\lambda x$, followed by
$L_0,L_1,\ldots$. The first parity row begins with
`.pair 2 6, .step 0 3 1 0 3 20`. Put $u=x_3/y_3$ and $v=x_8/y_8$.
Positions 2 and 3 both have weight $u$, and position 6 has weight $v$.
The first instruction gives $(O,E)=(u+v,uv)$. The second gives

$$
(O',E')=(O+u+\lambda uE,\ L_{18}(uO,E)).
$$

## Why rounding cannot decide the result

Each row has the form $F_j(z)\le1$ for a positive sum of monomials in
the contact coordinates, $g$ and $1/\lambda$. Write $u=\log z$.
The functions $\log F_j(\exp u)$ are convex. A tangent at any
reference point is a lower bound, even if the reference point is
infeasible. The [integer check](Capflower/Dual.lean) combines these
lower bounds using the multipliers in the certificate.

The list `reference` gives $z^{\ast}$ in billionths. Indices 3 and 5 are $g$
and $1/\lambda$. The four entries starting at $6+4i$ are $x_i,y_i,a_i,b_i$.
Ignore unused entries. For a direct rational check let $m_j$ be the
positive integer multiplier for row $j$ and compute

$$
B_0=\sum_j m_j(1-1/F_j(z^{\ast})),\qquad
h_i=\sum_j m_j\frac{z_i^{\ast}\thinspace\partial_i F_j(z^{\ast})}{F_j(z^{\ast})}.
$$

This works because $\log t\ge 1-1/t$ for $t>0$. All active coordinates
and their reference values lie between $0.01$ and $3$. For example,
the contact coordinates are at most one and satisfy $x_i\ge p_i$,
$y_i\ge 1-p_i$, $a_i\ge(1-q_i)/2$, $b_i\ge q_i$ by the axis tests.
Also $1\le 1/\lambda\le 2$. Thus $|u_i-u_i^{\ast}|<30$ is ample. The sums
give $B_0>5507.35$ and $\sum_i |h_i|<43.455$. Hence even the smallest
possible value of the combined lower bound is positive.

The script computes the partial derivatives along with each value.
For a product $uv$, for example, it adds $v$ times the derivative of $u$
to $u$ times the derivative of $v$. The initial derivative of $z_i$
with respect to $\log z_i$ is $z_i$. Truncating only the displayed
output to six places gives

$$
B_0=5507.352045\ldots,\quad
\sum_i |h_i|=43.454269\ldots,\quad
B_0-30\sum_i|h_i|=4203.723961\ldots.
$$

The shared [logarithm lemmas](https://github.com/enaslund/shannon-capacity-of-hypergraphs/blob/1e7bc01807d43ca7062c0b134398aefc1b3e1aaf/formalizations/2026-12-30-capset-sunflower-bound/Shannon/LogTangent.lean)
use integer arithmetic with explicit rounding bounds. In the resulting
inequality $B+\sum_i \tilde h_i(u_i-u_i^{\ast})\le0$, each displacement has absolute value
at most 30. The three parity programs have 89, 77 and 49 instructions.
In units of $10^{-20}$ the integer check gives

| Quantity | Integer |
|---|---|
| Positive contributions | $602988113900000000000000000000$ |
| Negative contributions in absolute value | $602987563164800734218670278124$ |
| Residual $\sum_i\lvert \tilde h_i\rvert$ | $4345426946763849952358$ |
| Margin $B-30\sum_i\lvert \tilde h_i\rvert$ | $420372390862865831151136$ |

To print the four integers in order after `lake build`, use the
following Lean snippet.

```lean
import Capflower.Certificate

open Shannon.Capflower Shannon.Tangent Shannon.Axial

#eval show Nat × Nat × Nat × Nat from
  let r := batch (Row.price reference) Certificate.rows
  let e := residue r.terms
  (r.credit, r.debit, e, r.credit - (r.debit + radius * e))
```

The margin is positive, contradicting $dC\le1$.
Thus $C>4613g/(2866g+1)$. The fraction increases with $g$,
so any positive lower bound for $\Theta(C_3)$ can replace $g$.

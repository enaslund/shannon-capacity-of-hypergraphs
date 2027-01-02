module

public import Shannon.AreaWeights

@[expose] public section

/-! # Integer evaluation of the lower quadrature formula -/

namespace Shannon.Table.Weights
variable (P Q : Weights)

def gain :=
  Nat.add (Nat.mul 6 (Nat.add (Nat.mul P.left Q.back) (Nat.mul P.right Q.front)))
    (Nat.mul (Nat.mul 3 (Nat.add P.left P.right)) Q.err)

def charge :=
  Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 6 P.err) (Nat.add Q.back Q.front))
    (Nat.mul P.left Q.right)) (Nat.mul P.left Q.left)) (Nat.mul P.right Q.right)

def price : Exact :=
  ⟨Nat.add (P.gain Q) (Q.gain P),Nat.add (Nat.add (P.charge Q) (Q.charge P))
    (Nat.mul (Nat.mul 6 P.err) Q.err),Nat.mul (Nat.mul 6 P.den) Q.den,
    Nat.mul_pos (Nat.mul_pos (by decide) P.pos) Q.pos⟩

variable {T U : Table} {k j : Exact} {x y a b : ℝ} {P Q}

lemma For.price (h : For T k P x y) (g : For U j Q a b) :
    (P.price Q).real = T.spline.inner U.spline x y a b k.real j.real := by
  rw [Exact.real,div_eq_iff (P.price Q).dne]
  simp only [Weights.price,gain,charge,Spline.inner,Spline.intercept,Spline.jump,
    Spline.avg_pair,Nat.mul_eq,Nat.add_eq]
  push_cast
  rw [h.l,h.r,h.e,h.b,h.f,g.l,g.r,g.e,g.b,g.f]
  ring

end Shannon.Table.Weights

namespace Shannon.Exact

/-- Store both terms of a difference using denominator N. -/
def down (x : Exact) (N : ℕ) (h : 0 < N := by decide) : Exact :=
  ⟨Nat.div (Nat.mul x.p N) x.d,Nat.add (Nat.div (Nat.mul x.n N) x.d) 1,N,h⟩

lemma down_le (x : Exact) (N : ℕ) (h : 0 < N) : (x.down N h).real ≤ x.real := by
  have a : (((x.p*N/x.d)*x.d:ℕ):ℝ) ≤ ↑(x.p*N:ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (x.p*N) x.d
  have b : (↑(x.n*N:ℕ):ℝ) < ↑((x.n*N/x.d+1)*x.d:ℕ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul x.pos).mp (Nat.lt_succ_self (x.n*N/x.d))
  rw [real,real,div_le_div_iff₀ (x.down N h).dpos x.dpos]
  change (↑(x.p*N/x.d:ℕ)-↑(x.n*N/x.d+1:ℕ))*(x.d:ℝ) ≤ ((x.p:ℝ)-x.n)*N
  push_cast at *
  linarith

/-- Round the input down on a grid with origin −1/2. -/
def grid (x : Exact) (N : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.sub (Nat.add (Nat.mul 2 x.p) x.d) (Nat.mul 2 x.n)) N) (Nat.mul 2 x.d)

lemma grid_le (x : Exact) (N : ℕ) (hn : 0 < N) (hx : -0.5 ≤ x.real) :
    Table.Sample.coord N (x.grid N) ≤ x.real := by
  have he : 2*x.n ≤ 2*x.p+x.d := by
    rw [real,le_div_iff₀ x.dpos] at hx
    exact_mod_cast (by linarith : 2*(x.n:ℝ) ≤ 2*x.p+x.d)
  have ha : ((↑(x.grid N*(2*x.d):ℕ)):ℝ) ≤ ↑((2*x.p+x.d-2*x.n)*N:ℕ) := by
    exact_mod_cast (Nat.div_mul_le_self ((2*x.p+x.d-2*x.n)*N) (2*x.d))
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  push_cast [Nat.cast_sub he] at ha
  rw [Table.Sample.coord,sub_le_iff_le_add,div_le_iff₀ hp,real]
  have hd := x.dpos
  field_simp
  linarith

end Shannon.Exact

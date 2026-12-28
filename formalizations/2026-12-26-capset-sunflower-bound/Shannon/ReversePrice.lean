module

public import Shannon.ReverseLedger

@[expose] public section

/-!
# Backwards propagation of integer weights

A price supplies a lower estimate for a logarithm relative to a
reference. Its operation on a ledger asks for estimates of its inputs,
at the multiplicities required for this use of its output.

Multiplication passes the multiplicity to both inputs. At a sum we
round the share of the smaller input down and give the remaining
multiplicity to the larger input. This costs at most two units in
the log inequality, independent of the number of input parameters.
-/

namespace Shannon.Reverse

open Tangent (scale)

structure Price where
  ref : ℕ
  send : ℕ → Ledger → Ledger

namespace Price

def fixed (a b : ℕ) : Price := ⟨scale*a/b,fun _ w => w⟩

def direct (r : ℕ → ℕ) (i : ℕ) : Price :=
  ⟨if i < 2^12 then r i else 0,fun n w => w.input i n false⟩

def inverse (r : ℕ → ℕ) (i : ℕ) : Price :=
  ⟨if i < 2^12 then scale*scale/r i else 0,fun n w => w.input i n true⟩

def mul (a b : Price) : Price :=
  ⟨a.ref*b.ref/scale,fun n w => a.send n (b.send n w)⟩

def splitCost (a b : Price) (n : ℕ) (w : Ledger) :=
  let i := n*a.ref/(a.ref+b.ref)
  let z := if i = 0 then w else a.send i w
  b.send (n-i) (z.adjust 0 2)

def add (a b : Price) : Price :=
  if a.ref = 0 ∨ b.ref = 0 then fixed 0 1 else
  ⟨a.ref + b.ref, if a.ref ≤ b.ref then splitCost a b else splitCost b a⟩

def pay (n : ℕ) (a : Price) (w : Ledger) :=
  if a.ref = 0 then w else (a.send n w).adjust n (n*scale/a.ref+1)

noncomputable def shift (p : Price) (v : ℝ) :=
  Real.log v - Real.log (p.ref / (scale:ℝ))

def Valid (x : ℕ → ℝ) (a : Price) (u : ℝ) : Prop :=
  0 < u ∧ (0 < a.ref → ∀ (n : ℕ) (w : Ledger),
    (a.send n w).value x ≤ w.value x + n * a.shift u)

lemma scale_pos : (0:ℝ) < scale := by norm_num [Tangent.scale]

variable {x : ℕ → ℝ} {a b : Price} {u v : ℝ}

lemma Valid.mono (ha : Valid x a u) (h : u ≤ v) : Valid x a v := by
  refine ⟨ha.1.trans_le h,fun h' n w => (ha.2 h' n w).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.log_le_log ha.1 h) le_rfl) (by positivity))

lemma floor_div (m n : ℕ) (hn : 0 < n) :
    (↑(m/n) : ℝ) ≤ m/(n:ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr (by
    exact_mod_cast Nat.div_mul_le_self m n)

lemma div_lt (m n : ℕ) (hn : 0 < n) :
    (m:ℝ)/n < (↑(m/n):ℝ)+1 := by
  apply (div_lt_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  have h : m < (m/n + 1)*n := by
    rw [add_mul,one_mul,mul_comm (m/n)]
    have e := Nat.mod_add_div m n
    have d := Nat.mod_lt m hn
    omega
  exact_mod_cast h

lemma valid_fixed (x : ℕ → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Valid x (fixed m n) ((m:ℝ)/n) := by
  have hs := scale_pos
  refine ⟨by positivity,fun hp k w => le_add_of_nonneg_right ?_⟩
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hs]
  refine (floor_div _ _ hn).trans_eq ?_
  rw [Nat.cast_mul]
  ring

lemma valid_direct {r : ℕ → ℕ} {i : ℕ} (hu : 0 < u)
    (he : x (2*i) = Real.log u - Real.log (r i / (scale:ℝ))) :
    Valid x (direct r i) u := by
  refine ⟨hu,?_⟩
  simp only [direct,shift]
  split
  next hi =>
    intro _ n w
    rw [Ledger.value_input _ _ hi,he]
    simp
  · simp

lemma valid_inverse {r : ℕ → ℕ} {i : ℕ} (hu : 0 < u) (hr : 0 < r i)
    (he : x (2*i) = Real.log u - Real.log (r i / (scale:ℝ))) :
    Valid x (inverse r i) u⁻¹ := by
  have hs := scale_pos
  refine ⟨inv_pos.mpr hu,?_⟩
  simp only [inverse,shift]
  by_cases hidx : i < 2^12
  case neg => rw [ite_eq_right hidx]; simp
  rw [ite_eq_left hidx]
  intro h n w
  rw [Ledger.value_input _ _ hidx,ite_eq_left rfl,he,Real.log_inv]
  have hl : (↑(scale*scale/r i) : ℝ)/scale ≤ (r i / (scale:ℝ))⁻¹ := by
    rw [div_le_iff₀ hs]
    refine (floor_div _ _ hr).trans_eq ?_
    rw [Nat.cast_mul,inv_div]
    ring
  have l := Real.log_le_log (by positivity) hl
  rw [Real.log_inv] at l
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [l]) (by positivity))

lemma Valid.mul (ha : Valid x a u) (hb : Valid x b v) : Valid x (mul a b) (u*v) := by
  have hs := scale_pos
  refine ⟨mul_pos ha.1 hb.1,?_⟩
  simp only [Price.mul,shift]
  intro hr n w
  have ha' : 0 < a.ref := Nat.pos_of_ne_zero (by intro h; simp [h] at hr)
  have hb' : 0 < b.ref := Nat.pos_of_ne_zero (by intro h; simp [h] at hr)
  have h : (↑(a.ref*b.ref/scale) : ℝ)/scale ≤ a.ref/(scale:ℝ)*(b.ref/(scale:ℝ)) := by
    refine (div_le_div_of_nonneg_right (floor_div _ _ (show 0 < scale by decide)) hs.le).trans_eq ?_
    rw [Nat.cast_mul]
    ring
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  rw [Real.log_mul ha.1.ne' hb.1.ne']
  have e := ha.2 ha' n (b.send n w)
  have f := hb.2 hb' n w
  unfold shift at e f
  linarith only [e,f,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

private lemma tangent {a t u : ℝ} (ha : 0 < a) (ht : 0 < t) (hu : 0 < u) :
    Real.log u - Real.log a ≤ Real.log t + u/a/t - 1 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < u/a/t)
  rw [Real.log_div (by positivity) ht.ne',Real.log_div hu.ne' ha.ne'] at h
  linarith only [h]

private lemma round_bound {A B u v i j : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hu : 0 < u) (hv : 0 < v) (hab : A ≤ B) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ha' : i ≤ (i+j)*A/(A+B)) (hb' : j ≤ (i+j)*B/(A+B)+1) :
    i*(Real.log u - Real.log A) + j*(Real.log v - Real.log B) - 2 ≤
      (i+j)*(Real.log (u+v) - Real.log (A+B)) := by
  let t := (u+v)/(A+B)
  have ht : 0 < t := by unfold t; positivity
  have e : (i+j)*A/(A+B)*(u/A/t) + (i+j)*B/(A+B)*(v/B/t) = i+j := by
    unfold t
    field_simp
  have q : v/B/t ≤ 2 := by
    unfold t
    field_simp
    nlinarith only [mul_nonneg hu.le hb.le,mul_le_mul_of_nonneg_right hab hv.le]
  rw [← Real.log_div (add_pos hu hv).ne' (add_pos ha hb).ne']
  change _ ≤ (i+j)*Real.log t
  linarith only [e,q,
    mul_le_mul_of_nonneg_left (tangent ha ht hu) hi,
    mul_le_mul_of_nonneg_left (tangent hb ht hv) hj,
    mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ u/A/t),
    mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ v/B/t)]

lemma Valid.splitCost (ha : Valid x a u) (hb : Valid x b v)
    (h : a.ref ≤ b.ref) (h₁ : 0 < a.ref) (h₂ : 0 < b.ref) (n : ℕ) (w : Ledger) :
    (splitCost a b n w).value x ≤ w.value x +
       n * (Real.log (u+v) - Real.log (((a.ref:ℝ)+b.ref)/scale)) := by
  have hs := scale_pos
  have hs' : 0 < a.ref+b.ref := by omega
  let i := n*a.ref/(a.ref+b.ref)
  let j := n-i
  have he : i ≤ n := by
    have hg := Nat.div_mul_le_self (n*a.ref) (a.ref+b.ref)
    exact le_of_mul_le_mul_right (hg.trans (Nat.mul_le_mul_left n (by omega))) hs'
  have hn : (n:ℝ) = (i:ℝ)+j := by exact_mod_cast (Nat.add_sub_of_le he).symm
  have hx : (n:ℝ) * (a.ref/scale : ℝ) / (a.ref/scale + b.ref/scale : ℝ)
      = (↑(n*a.ref):ℝ)/↑(a.ref+b.ref) := by
    rw [Nat.cast_mul,Nat.cast_add]
    field_simp
  have hf : (i:ℝ) ≤ ((i:ℝ)+j) * (a.ref/scale : ℝ) / (a.ref/scale + b.ref/scale : ℝ) := by
    rw [← hn,hx]
    exact floor_div _ _ hs'
  have hg : (j:ℝ) ≤ ((i:ℝ)+j) * (b.ref/scale : ℝ) / (a.ref/scale + b.ref/scale : ℝ)+1 := by
    have hg' : (n:ℝ) * (b.ref/scale : ℝ) / (a.ref/scale + b.ref/scale : ℝ)
        = (n:ℝ) - (↑(n*a.ref):ℝ)/↑(a.ref+b.ref) := by
      rw [← hx]
      field_simp
      ring
    rw [← hn,hg']
    have hv : (↑(n*a.ref):ℝ)/↑(a.ref+b.ref) < (i:ℝ)+1 := div_lt _ _ hs'
    linarith only [hn,hv]
  have hr := round_bound (by positivity) (by positivity) ha.1 hb.1
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hs.le)
    (by positivity) (by positivity) hf hg
  rw [← hn,← add_div] at hr
  let s := if i = 0 then w else a.send i w
  have ht : s.value x ≤ w.value x + i * a.shift u := by
    unfold s
    split
    next e => simp [e]
    · exact ha.2 h₁ i w
  have hm := hb.2 h₂ j (s.adjust 0 2)
  rw [Ledger.value_adjust] at hm
  unfold shift at hm ht
  change (b.send j (s.adjust 0 2)).value x ≤ _
  linarith only [ht,hm,hr]

lemma Valid.add (ha : Valid x a u) (hb : Valid x b v) :
    Valid x (Price.add a b) (u+v) := by
  refine ⟨add_pos ha.1 hb.1,?_⟩
  unfold Price.add
  split
  · simp [fixed]
  next h =>
    have h₁ : 0 < a.ref := by omega
    have h₂ : 0 < b.ref := by omega
    intro _ n w
    simp only [shift,Nat.cast_add]
    split
    next e => exact ha.splitCost hb e h₁ h₂ n w
    next e =>
      rw [add_comm u,add_comm (a.ref:ℝ)]
      exact hb.splitCost ha (le_of_not_ge e) h₂ h₁ n w

lemma Valid.pay (ha : Valid x a u) (hu : u ≤ 1) (n : ℕ) (w : Ledger) :
    (pay n a w).value x ≤ w.value x := by
  have hs := scale_pos
  unfold Price.pay
  split
  · exact le_rfl
  next h =>
    have he := Nat.pos_of_ne_zero h
    have hm := ha.2 he n w
    have hx : a.shift u ≤ (scale:ℝ)/a.ref - 1 := by
      have hg := Real.log_le_sub_one_of_pos (by positivity : 0 < (a.ref/(scale:ℝ))⁻¹)
      have ht := Real.log_nonpos ha.1.le hu
      rw [Real.log_inv,inv_div] at hg
      unfold shift
      linarith only [ht,hg]
    have hl := div_lt (n*scale) _ he
    rw [Nat.cast_mul,mul_div_assoc] at hl
    rw [Ledger.value_adjust,Nat.cast_add,Nat.cast_one]
    linarith only [hm,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n),hl]

end Price
end Shannon.Reverse

module

public import Z4ThreeTerm.Projections

/-!
# Rational lower bounds and the auxiliary codes

An integer price represents a rate with denominator `Q`. The Boolean
test `rich` compares the weighted sum with a tilted sum to guarantee
enough four-bit partners. The proof `payCost` applies `paySum`.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec
open Finset

/-! ## Exact integer arithmetic for the quotient inequality -/

/-- A common integer denominator, used for rounding all prices down. -/
def Q : ℕ := 10 ^ 44

def money : Kind → ℕ
  | .off => Q
  | .mix => 112 * Q
  | .four => 506710537066540215759337891010486487078998346
  | .six => 2210334931031686512547794802787098143058654935
  | .duo => 48855805073388503720529253543185999209397415528
  | .eight => 93 * Q

theorem qp : (0 : ℝ) < Q := by norm_num [Q]

noncomputable def coins : Prices where
  g := money .four / (Q : ℝ)
  h := money .six / (Q : ℝ)
  k := money .eight / (Q : ℝ)
  y := money .duo / (Q : ℝ)
  py := by norm_num [money, Q]
  sy := by norm_num [money, Q]
  pg := by norm_num [money, Q]
  ph := by norm_num [money, Q]
  pk := by norm_num [money, Q]
  sh := by norm_num [money, Q]
  sk := by norm_num [money, Q]

theorem coins_value (k : Kind) : coins.value k = (money k : ℝ) / Q := by
  cases k <;> norm_num [coins, Prices.value, money, Q]

def penalty : Kind → ℕ
  | .off | .mix => 80
  | .four => 64
  | .six | .eight => 100
  | .duo => 125

theorem penalty_value (k : Kind) : tilt k = (penalty k : ℝ) / 80 :=
  by cases k <;> norm_num [tilt, penalty]

structure Cost where
  item : Kind
  amount : ℕ

def Cost.price (c : Cost) := c.amount * money c.item
def Cost.debit (c : Cost) := c.price * penalty c.item

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total f n + f n

theorem sum_total (f : ℕ → ℕ) (r : ℕ) :
    ∑ i : Fin r, (f i.val : ℝ) = total f r := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, total, Nat.cast_add]

theorem sum_div {n : ℕ} (f : Fin n → ℝ) (d : ℝ) :
    (∑ i, f i) / d = ∑ i, f i / d := by simp only [div_eq_mul_inv, sum_mul]

def rich (l : ℕ → Cost) (r : ℕ) :=
  every (fun i => decide (0 < (l i).amount)) r &&
  decide (total (fun i => (l i).debit) r < total (fun i => (l i).price) r * 80)

theorem payCost {A : Board} {tag : ℕ → ℕ} {S u : ℝ} {r D : ℕ}
    (a : Aux coins) (ha : A.valid (0, 0)) (hr : 0 < r) (l : ℕ → Cost) (h : rich l r)
    (hs : 0 < S) (hd : 0 < (D : ℝ))
    (o : ∀ i < r, Offers A tag (l i).item i (S * (l i).amount / D))
    (hu : 1 ≤ u) (lt : u < S * total (fun i => (l i).price) r / (D * (Q : ℝ))) :
    Pays A u := by
  let k (i : Fin r) := (l i.val).item
  let v (i : Fin r) := S * (l i.val).amount / D
  have ht (i : Fin r) : v i * coins.value (k i) =
      S * ((l i.val).price : ℝ) / (D * (Q : ℝ)) := by
    simp only [k, v, coins_value, Cost.price, Nat.cast_mul]
    ring
  have hw (i : Fin r) : v i * coins.value (k i) * tilt (k i) =
      S * ((l i.val).debit : ℝ) / (D * (Q : ℝ)) / 80 := by
    rw [ht, penalty_value]
    simp only [k, Cost.debit, Nat.cast_mul]
    ring
  simp only [rich, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
  apply paySum coins a k v (tag := tag) ha hr _ (fun i => o _ i.isLt) hu
  · rw [sum_congr rfl (fun i _ => ht i), ← sum_div, ← mul_sum,
      sum_total (fun i => (l i).price)]
    exact lt
  · right
    rw [sum_congr rfl (fun i _ => hw i), ← sum_div, ← sum_div, ← mul_sum,
      sum_total (fun i => (l i).debit), sum_congr rfl (fun i _ => ht i),
      ← sum_div, ← mul_sum, sum_total (fun i => (l i).price), div_lt_iff₀ (by norm_num),
      div_mul_eq_mul_div, mul_assoc, div_lt_div_iff_of_pos_right (mul_pos hd qp)]
    apply (mul_lt_mul_iff_right₀ hs).mpr
    exact_mod_cast h.2
  · intro i
    exact div_pos (mul_pos hs (Nat.cast_pos.mpr (h.1 _ i.isLt))) hd

/-! ## Separation of recursive patterns -/

theorem good_symm (k : Kind) (a b : ℕ) : good k a b = good k b a :=
  by rw [good, good, Nat.xor_comm]

/-- Mark 0..15 means a fixed letter. Mark 16 + k copies input letter k. -/
structure Tome where
  width : ℕ
  count : ℕ
  sizes : ℕ
  plain : ℕ

namespace Tome

def someIndex (f : ℕ → Bool) (w : ℕ) := !(every (fun j => !f j) w)

theorem some_iff {f : ℕ → Bool} {w : ℕ} : someIndex f w ↔ ∃ j < w, f j := by
  constructor
  · intro h
    by_contra! nh
    have d : every (fun j => !f j) w := every_iff.mpr
      (fun j hj => by simp [nh j hj])
    simp [someIndex, d] at h
  · rintro ⟨j, hj, y⟩
    by_cases h : every (fun j => !f j) w
    · simpa [y] using every_iff.mp h j hj
    · simp [someIndex, show every (fun j => !f j) w = false from by simpa using h]

variable (C : Tome)

def holes (i : ℕ) := get 3 C.sizes i
def mark (i j : ℕ) := get 5 C.plain (C.width * i + j)
def symbol (i : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  if C.mark i j < 16 then C.mark i j else x (C.mark i j - 16)

def firm (i l j : ℕ) := (decide (C.mark i j < 16) && decide (C.mark l j < 16)) &&
  good .four (C.mark i j) (C.mark l j)

def apart (i l : ℕ) := someIndex (C.firm i l) C.width

def named (i k : ℕ) :=
  someIndex (fun j => decide (C.mark i j = 16 + k)) C.width

def inspect (i : ℕ) :=
  (every (C.apart i) i && decide (C.holes i < C.width)) &&
    every (C.named i) (C.holes i)

def Valid : Prop := segment C.inspect 0 C.count

variable {C}

theorem Valid.row (h : C.Valid) (i : Fin C.count) :
    ((∀ l < i.val, C.apart i l) ∧ C.holes i < C.width) ∧
    ∀ k < C.holes i, C.named i k := by
  simpa only [inspect, Bool.and_eq_true, decide_eq_true_eq, every_iff] using
    cover h _ i.isLt

theorem match_firm {i l : ℕ} {x y : ℕ → ℕ} (a : C.apart i l) :
    ∃ j < C.width, good .four (C.symbol i x j) (C.symbol l y j) := by
  obtain ⟨j, hj, h⟩ := some_iff.mp a
  simp only [firm, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨j, hj, by simpa [symbol, h.1.1, h.1.2] using h.2⟩

def makeTemplate (C : Tome) (h : C.Valid) (hw : 0 < C.width) : Template where
  w := C.width
  n := C.count
  pos := hw
  holes i := C.holes i
  smaller i := (h.row i).1.2
  write i := C.symbol i
  allowed i x hx j := by
    unfold symbol
    split
    · assumption
    · exact hx _
  apart i l x y ne := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · obtain ⟨j, hj, r⟩ := match_firm (x := y) (y := x) ((h.row l).1.1 _ lt)
      exact ⟨j, hj, by rwa [good_symm]⟩
    · exact match_firm ((h.row i).1.1 _ gt)
  same i x y k hk g := by
    obtain ⟨j, hj, r⟩ := some_iff.mp ((h.row i).2 _ hk)
    have e : C.mark i j = 16 + k := of_decide_eq_true r
    refine ⟨j, hj, ?_⟩
    simpa [symbol, e] using g

end Tome

/-! ## Certification of the auxiliary codes -/

namespace Tome

variable (C : Tome)

def charge (i : ℕ) :=
  money .four ^ C.holes i * Q ^ (C.width - C.holes i)

def richTest := 0 < C.width ∧
  money .four ^ C.width < total C.charge C.count

variable {C}
theorem valid_paid (h : C.Valid) (g : C.richTest) :
    coins.g ^ C.width < (C.makeTemplate h g.1).mass coins.g := by
  change ((money .four : ℝ) / Q) ^ C.width <
    ∑ i : Fin C.count, ((money .four : ℝ) / Q) ^ C.holes i
  have t (i : Fin C.count) :
      ((money .four : ℝ) / Q) ^ C.holes i =
        (C.charge i : ℝ) / (Q : ℝ) ^ C.width := by
    have le := (h.row i).1.2.le
    rw [div_pow, charge, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      div_eq_div_iff (pow_ne_zero _ qp.ne') (pow_ne_zero _ qp.ne'),
      mul_assoc, ← pow_add, Nat.sub_add_cancel le]
  rw [Finset.sum_congr rfl (fun i _ => t i), ← sum_div, sum_total C.charge,
    div_pow, div_lt_div_iff_of_pos_right (pow_pos qp _)]
  exact_mod_cast g.2

end Tome

structure Books where
  single : Tome
  six : ℕ
  eight : ℕ

namespace Books

def pair (C : Books) (i : ℕ) :=
  let z := get 12 C.six i
  (z >>> 8, z % 256)

def joint (C : Books) (i j : ℕ) :=
  good .four (C.pair i).1 (C.pair j).1 || good .six (C.pair i).2 (C.pair j).2

def pairTest (C : Books) (i : ℕ) :=
  (decide ((C.pair i).1 < Kind.four.count) &&
    decide ((C.pair i).2 < Kind.six.count)) && every (C.joint i) i

def large (C : Books) (i : ℕ) := get 8 C.eight i

def singleTest (C : Books) (i : ℕ) :=
  every (fun j => good .eight (C.large i) (C.large j)) i

def valid (C : Books) : Prop :=
  (C.single.Valid ∧ C.single.richTest) ∧
    segment C.pairTest 0 112 ∧ segment C.singleTest 0 93

variable {C : Books}

theorem valid.supply (h : C.valid) :
    ∃ n : ℕ, 0 < n ∧ ∃ Q : Raw .four n, coins.g ^ n ≤ (Fintype.card Q.Key : ℝ) := by
  exact Template.realize (C.single.makeTemplate h.1.1 h.1.2.1)
    coins.pg (Tome.valid_paid h.1.1 h.1.2)

theorem valid.pair (h : C.valid) (i : Fin 112) :
    ((C.pair i.val).1 < Kind.four.count ∧ (C.pair i.val).2 < Kind.six.count) ∧
      ∀ j < i.val, C.joint i.val j := by
  simpa only [pairTest, Bool.and_eq_true, decide_eq_true_eq, every_iff] using
    cover h.2.1 _ i.isLt

def aux (C : Books) (h : C.valid) : Aux coins where
  supply := h.supply
  paired i := C.pair i
  paired_ok i := (h.pair i).1
  paired_sep := by
    intro i j ne
    have hh : C.joint i j := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · have t := (h.pair j).2 _ lt
        unfold joint at *
        rwa [good_symm, good_symm _ (C.pair i).2]
      · exact (h.pair i).2 _ gt
    simpa only [joint, Bool.or_eq_true] using hh
  large i := C.large i
  large_ok _ := Nat.mod_lt _ (by decide : 0 < 2 ^ 8)
  large_sep := by
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [good_symm]
      exact every_iff.mp (cover h.2.2 _ j.isLt) _ lt
    · exact every_iff.mp (cover h.2.2 _ i.isLt) _ gt

end Books

end Z4ThreeTerm.Rec

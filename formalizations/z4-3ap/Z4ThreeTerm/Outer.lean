module

public import Z4ThreeTerm.Grids
import Z4ThreeTerm.Growth

/-!
# Simultaneous recursions for the full and restricted parity cubes

The restricted states share a common number of unrestricted coordinates.
`Outer.system` amplifies their lower bounds simultaneously. `Outer.finish`
then gives the claimed rate on the full cube, and `Pays.eventual` turns
this into ordinary sets in every sufficiently large dimension.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec
open Finset

/-! ## Checks on the outer parity classes -/

/-- The twelve-point core of the first parity class. -/
def core : List ℕ := [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 363, 470]

/-- Seven more points follow the core. The index of an absent element is
the length of the list, so the tag outside the nineteen-point set is 8. -/
def prefixTag (p : ℕ) :=
  if core.contains p then 0 else [255, 149, 346, 83, 78, 325, 45].idxOf p + 1

def parityBoard (b : ℕ) : Board :=
  ⟨b, fun p => if b = 9 then prefixTag p ≤ 7 else (Basis b).allow p⟩

theorem parity_zero (b : ℕ) : (parityBoard b).valid (0, 0) := by
  refine ⟨(basis_zero b).1, (basis_zero b).2.1, ?_⟩
  change if b = 9 then prefixTag 0 ≤ 7 else (Basis b).allow 0
  split
  · decide +kernel
  exact (basis_zero b).2.2

def excluded (b p : ℕ) :=
  if b = 9 then decide (7 < prefixTag p) else (p &&& (p - 1)) != 0

theorem included {b p : ℕ} (h : (parityBoard b).allow p) : excluded b p = false := by
  change if b = 9 then prefixTag p ≤ 7 else (Basis b).allow p at h
  unfold excluded
  split at h
  · rename_i e
    rw [ite_eq_left e]
    exact decide_eq_false (not_lt_of_ge h)
  rename_i e
  rw [ite_eq_right e]
  obtain ⟨j, _, rfl⟩ := h
  cases j with
  | zero => rfl
  | succ j =>
    simp [axis, Nat.and_two_pow_sub_one_eq_mod]

/-- One affine class. The inner block has b restricted bits and r free bits.
The parity map is `v ↦ p ⊕ Uv` and the high mask is `Uh ⊕ c ⊕ Ju`, where
u is an auxiliary digit of type `key`. When `space` is true, `C` generates
the possible shifts c. Otherwise `C` lists them explicitly. -/
structure Band where
  b : ℕ
  r : ℕ
  key : Kind
  p : ℕ
  U : List ℕ
  J : List ℕ
  space : Bool
  C : List ℕ

namespace Band

def len (L : Band) := if L.space then 2 ^ L.C.length else L.C.length
def choice (L : Band) (j : ℕ) := if L.space then linear L.C j else L.C[j]?.getD 0
def input (L : Band) := Grid (parityBoard L.b) (Cube L.r)
def dim (L : Band) := L.b + L.r
def parity (L : Band) (v : ℕ) := L.p ^^^ linear L.U v

def sym (L : Band) (x : Letter) (c u : ℕ) : Letter :=
  (L.parity x.1, linear L.U x.2 ^^^ (L.choice c ^^^ linear L.J u))

def bounds (d : ℕ) (L : Band) :=
  decide (L.r < d) && decide (L.p < 2 ^ d) &&
    L.U.all (fun a => decide (a < 2 ^ d)) && L.J.all (fun a => decide (a < 2 ^ d)) &&
    L.C.all (fun a => decide (a < 2 ^ d))

def labels (tag : ℕ → ℕ) (i : ℕ) (L : Band) :=
  uniqueBelow L.parity (2 ^ L.dim) 0 && every (fun v =>
    let t := tag (L.parity v)
    let m := v % 2 ^ L.b
    decide (i ≤ t) && (excluded L.b m || (t == i))) (2 ^ L.dim)

/-- Test all coset differences and all good digit differences. -/
def forward (tag : ℕ → ℕ) (i : ℕ) (L : Band) (a : ℕ) (same : Bool) :=
  every (fun u =>
    !(good L.key u 0 || (u == 0 && !same)) ||
    every (fun v => decide (i < tag (L.parity v ^^^ (a ^^^ linear L.J u)))) (2 ^ L.dim))
  L.key.count

def moves (tag : ℕ → ℕ) (i : ℕ) (L : Band) :=
  if L.space then
    every (fun j => forward tag i L (linear L.C j) (j == 0)) L.len
  else
    every (fun a => every (fun b => forward tag i L (L.choice a ^^^ L.choice b)
      (a == b)) L.len) L.len

def valid (d : ℕ) (tag : ℕ → ℕ) (i : ℕ) (L : Band) :=
  (bounds d L && labels tag i L) && moves tag i L

def Valid (d : ℕ) (tag : ℕ → ℕ) (i : ℕ) (L : Band) : Prop := valid d tag i L

variable {d i : ℕ} {tag : ℕ → ℕ} {L : Band} {x y z : Letter}
  {a b u v : ℕ}

theorem Valid.bounds_ok (h : Valid d tag i L) :
    L.r < d ∧ L.p < 2 ^ d ∧ (∀ a ∈ L.U, a < 2 ^ d) ∧
      (∀ a ∈ L.J, a < 2 ^ d) ∧ (∀ a ∈ L.C, a < 2 ^ d) := by
  have hb := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  simpa only [bounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] using hb

theorem Valid.label (h : Valid d tag i L) : labels tag i L :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem Valid.inside (h : Valid d tag i L) (hx : L.input.valid x)
    (ha : a < L.len) (u : ℕ) :
    (Cube d).valid (L.sym x a u) ∧ tag (L.sym x a u).1 = i := by
  obtain ⟨_, hp, hm, hj, hc⟩ := h.bounds_ok
  have hc' : L.choice a < 2 ^ d := by
    unfold choice
    split
    · exact linear_lt hc _
    · rename_i hs
      simp [len, hs] at ha
      rw [List.getElem?_eq_getElem ha]
      exact hc _ (List.getElem_mem _)
  refine ⟨⟨Nat.xor_lt_two_pow hp (linear_lt hm _), Nat.xor_lt_two_pow (linear_lt hm _)
    (Nat.xor_lt_two_pow hc' (linear_lt hj _)), trivial⟩, ?_⟩
  have he := every_iff.mp (Bool.and_eq_true_iff.mp h.label).2 x.1 hx.1
  have hz : excluded L.b (x.1 % 2 ^ L.b) = false := included hx.2.2.1
  simp only [Bool.and_eq_true, hz, Bool.false_or, beq_iff_eq] at he
  exact he.2

theorem Valid.inj (h : Valid d tag i L) (ha : a < 2 ^ L.dim) (hb : b < 2 ^ L.dim)
    (e : L.parity a = L.parity b) : a = b :=
  (uniqueBelow_ok (Bool.and_eq_true_iff.mp h.label).1).2 _ ha _ hb e

theorem Valid.forward_ok (h : Valid d tag i L) (ha : a < L.len) (hb : b < L.len) :
    forward tag i L (L.choice a ^^^ L.choice b) (a == b) := by
  have hm := (Bool.and_eq_true_iff.mp h).2
  unfold moves at hm
  split at hm
  · rename_i s
    have he : a ^^^ b < L.len := by
      simp only [len, s, ite_true] at *
      exact Nat.xor_lt_two_pow ha hb
    have eq : (a ^^^ b == 0) = (a == b) := by rw [Bool.eq_iff_iff]; simp [xor_cancel]
    have e := every_iff.mp hm _ he
    simp only [choice, s, ite_true]
    rwa [linear_xor, eq] at e
  · exact every_iff.mp (every_iff.mp hm _ ha) _ hb

theorem Valid.later (h : Valid d tag i L) (ha : a < L.len) (hb : b < L.len)
    (hu : u < L.key.count) (hv : v < L.key.count)
    (ne : good L.key u v ∨ (u = v ∧ a ≠ b)) (w : ℕ) (hw : w < 2 ^ L.dim) :
    i < tag (L.parity w ^^^ ((L.choice a ^^^ L.choice b) ^^^ linear L.J (u ^^^ v))) := by
  have lt : u ^^^ v < L.key.count := by
    cases H : L.key <;> rw [H] at hu hv
    · exact Nat.xor_lt_two_pow (n := 0) hu hv
    · exact Nat.xor_lt_two_pow (n := 4) hu hv
    · exact Nat.xor_lt_two_pow (n := 6) hu hv
    · exact Nat.xor_lt_two_pow (n := 8) hu hv
    · exact Nat.xor_lt_two_pow (n := 12) hu hv
    · exact Nat.xor_lt_two_pow (n := 10) hu hv
  have e := every_iff.mp (h.forward_ok ha hb) _ lt
  have eh : (good L.key (u ^^^ v) 0 || ((u ^^^ v == 0) && !(a == b))) = true := by
    simpa [good, xor_cancel] using ne
  simp only [eh, Bool.not_true, Bool.false_or] at e
  exact of_decide_eq_true (every_iff.mp e _ hw)

end Band

/-! ## Lifting inner families by affine maps -/

namespace Band

variable {d i : ℕ} {tag : ℕ → ℕ} {L : Band} {x y z : Letter}
  {a b u v : ℕ}

theorem combineHits (hit : Hits (L.sym x a u) y (L.sym z b v)) :
    y.1 = L.parity (x.1 ^^^ x.2 ^^^ z.2) ^^^
      ((L.choice a ^^^ L.choice b) ^^^ linear L.J (u ^^^ v)) := by
  rw [hit.2]
  simp only [sym, parity, linear_xor]
  rw [Nat.xor_assoc (L.p ^^^ linear L.U x.1),
    exchange (linear L.U x.2), exchange (L.choice a)]
  simp only [Nat.xor_assoc]

theorem Valid.step (h : Valid d tag i L)
    (hx : L.input.valid x) (hz : L.input.valid z)
    (ha : a < L.len) (hb : b < L.len) (hu : u < L.key.count) (hv : v < L.key.count)
    (hit : Hits (L.sym x a u) y (L.sym z b v)) :
    (u = v → i ≤ tag y.1) ∧ (good L.key u v → i < tag y.1) := by
  rw [combineHits hit]
  have he : x.1 ^^^ x.2 ^^^ z.2 < 2 ^ L.dim :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx.1 hx.2.1) hz.2.1
  constructor
  · rintro rfl
    by_cases e : a = b
    · subst b
      simp only [Nat.xor_self, linear_zero, Nat.xor_zero]
      have ht := every_iff.mp (Bool.and_eq_true_iff.mp h.label).2 _ he
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
    exact (h.later ha hb hu hv (.inr ⟨rfl, e⟩) _ he).le
  · exact fun e => h.later ha hb hu hv (.inl e) _ he

theorem Valid.clear (h : Valid d tag i L)
    (hx : L.input.valid x) (hy : L.input.valid y) (hz : L.input.valid z)
    (ha : a < L.len) (hb : b < L.len) (hu : u < L.key.count)
    (c : Fin L.len) (v : ℕ) (hit : Hits (L.sym x a u) (L.sym y c v) (L.sym z b u)) :
    a = b ∧ Hits x y z := by
  have e := combineHits hit
  have he : x.1 ^^^ x.2 ^^^ z.2 < 2 ^ L.dim :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx.1 hx.2.1) hz.2.1
  have eq : a = b := by
    by_contra ne
    have ht := h.later ha hb hu hu (.inr ⟨rfl, ne⟩) _ he
    rw [← e, (h.inside hy c.isLt v).2] at ht
    exact ht.false
  subst b
  simp only [Nat.xor_self, linear_zero, Nat.xor_zero] at e
  exact ⟨rfl, h.inj hx.1 hz.1 hit.1, h.inj hy.1 he e⟩

end Band

/-! ## Turning a recursive lower inequality into sets in every large dimension -/

section
open Filter

def bitAt (x : Letter) (j : ℕ) : Letter :=
  ((x.1.testBit j).toNat, (x.2.testBit j).toNat)

theorem one_bit (x : Letter) (j : ℕ) : (Cube 1).valid (bitAt x j) := by
  simp only [Board.valid, Cube, bitAt]
  cases x.1.testBit j <;> cases x.2.testBit j <;> decide

theorem bitHits {d : ℕ} {x y z : Letter} (hx : (Cube d).valid x)
    (hy : (Cube d).valid y) (hz : (Cube d).valid z)
    (h : ∀ j : Fin d, Hits (bitAt x j) (bitAt y j) (bitAt z j)) : Hits x y z := by
  constructor
  · apply small_eq hx.1 hz.1
    intro j
    have h1 := (h j).1
    simp only [bitAt] at h1
    exact (show ∀ a b : Bool, a.toNat = b.toNat → a = b by decide) _ _ h1
  · apply small_eq hy.1 (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx.1 hx.2.1) hz.2.1)
    intro j
    rw [Nat.testBit_xor, Nat.testBit_xor]
    have aux : ∀ a b c e : Bool, a.toNat = b.toNat ^^^ c.toNat ^^^ e.toNat →
        a = (b ^^ c ^^ e) := by decide
    exact aux _ _ _ _ (h j).2

theorem Pays.ungroup {d : ℕ} {u : ℝ} (hd : 0 < d) (hu : 1 ≤ u)
    (p : Pays (Cube d) (u ^ d)) : Pays (Cube 1) u := by
  obtain ⟨c, hc, P⟩ := p
  apply Pays.divide (d := d) (by simp [Board.valid, Cube]) hd hu hc
  intro m
  obtain ⟨B, hB⟩ := P m
  let C : Family (Cube 1) (Fin m × Fin d) :=
    { Key := B.Key
      word x j := bitAt (B.word x j.1) j.2
      inside x j := one_bit _ _
      sep x y z h := B.sep x y z fun j => bitHits
        (B.inside _ _) (B.inside _ _) (B.inside _ _) (fun i => h (j, i)) }
  exact ⟨C.perm finProdFinEquiv.symm, hB⟩

theorem boost {t u : ℝ} (ht : 1 ≤ t) (hu : t < u)
    (step : ∀ z : ℝ, 0 < z → z ≤ 1 → 1 ≤ z * t → Pays (Cube 1) (z * t) → Pays (Cube 1) (z * u)) :
    Pays (Cube 1) t := by
  have hp := zero_lt_one.trans_le ht
  let b := u / t
  have hb : 1 < b := (one_lt_div hp).mpr hu
  have pay (n : ℕ) : Pays (Cube 1) (min t (b ^ n)) := by
    induction n with
    | zero =>
      rw [pow_zero, min_eq_right ht]
      exact Pays.one (by simp [Board.valid, Cube])
    | succ n ih =>
      have h : 1 ≤ b ^ n := one_le_pow₀ hb.le
      rw [pow_succ]
      rcases le_total t (b ^ n) with le | le
      · rw [min_eq_left le] at ih
        rwa [min_eq_left (le.trans (le_mul_of_one_le_right (by positivity) hb.le))]
      · rw [min_eq_right le] at ih
        let z := b ^ n / t
        have hz : 0 < z := div_pos (zero_lt_one.trans_le h) hp
        have e : z * t = b ^ n := div_mul_cancel₀ _ hp.ne'
        have g := step z hz ((div_le_one hp).mpr le) (e.symm ▸ h) (e.symm ▸ ih)
        have ex : z * u = b ^ n * b := by unfold z; rw [div_mul_eq_mul_div, ← mul_div_assoc]
        rw [ex] at g
        exact g.mono (le_min hp.le (by positivity)) (min_le_right _ _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t hb
  simpa [min_eq_left hn.le] using pay n

def digitOne (x : Letter) : ZMod 4 := block (d := 1) x.1 x.2 0

theorem digitHits {x y z : Letter} (hx : (Cube 1).valid x)
    (hy : (Cube 1).valid y) (hz : (Cube 1).valid z)
    (e : digitOne x + digitOne z = digitOne y + digitOne y) : Hits x y z :=
  block_rule (d := 1) hx.1 hz.1 hy.1 hx.2.1 hz.2.1 (by
    funext i
    rw [Subsingleton.elim i 0]
    exact e)

theorem realize {n : ℕ} (B : Family (Cube 1) (Fin n)) :
    ∃ s : Finset (Fin n → ZMod 4), Free s ∧ s.card = B.size := by
  apply exists_free (fun x i => digitOne (B.word x i))
  intro x y z e
  exact B.sep x y z fun i =>
    digitHits (B.inside _ _) (B.inside _ _) (B.inside _ _) (congrFun e i)

theorem Pays.eventual {t u : ℝ} (p : Pays (Cube 1) t) (hu : 0 < u) (h : u < t) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → ZMod 4), Free s ∧ u ^ n < s.card := by
  obtain ⟨c, hc, hf⟩ := p
  have hp := zero_lt_one.trans_le hc
  filter_upwards [absorb hu h hp 0] with n hn
  obtain ⟨C, hC⟩ := hf n
  obtain ⟨s, hs, he⟩ := realize C
  refine ⟨s, hs, ?_⟩
  rw [he]
  rw [pow_zero, mul_one] at hn
  exact lt_of_mul_lt_mul_left (hn.trans_le hC) hp.le

end

/-! ## The outer recurrence and a strict numerical comparison -/

structure Outer where
  d : ℕ
  n : ℕ
  tag : ℕ → ℕ
  band : ℕ → Band
  W : ℕ → ℕ
  t : ℕ

namespace Outer

def cost (G : Outer) (i : ℕ) : Cost :=
  let a := G.band i
  ⟨a.key, G.W a.b * G.t ^ a.r * Q ^ (G.d - a.r) * a.len⟩

def test (G : Outer) (i : ℕ) := Band.valid G.d G.tag i (G.band i)
def enough (G : Outer) := rich G.cost G.n && decide (Q ≤ G.t) &&
  decide ((G.t + 1) ^ G.d * Q ^ 2 < total (fun i => (G.cost i).price) G.n)

noncomputable def goal (G : Outer) := (G.t : ℝ) / Q
noncomputable def advance (G : Outer) := ((G.t + 1 : ℕ) : ℝ) / Q

variable {G : Outer} {i : ℕ} {z : ℝ}

theorem item_rate (G : Outer) (z : ℝ) (h : (G.band i).r < G.d) :
    z ^ G.d * (G.cost i).amount / ((Q ^ (G.d + 1) : ℕ) : ℝ) =
    z ^ G.d * (G.W (G.band i).b / (Q : ℝ) * G.goal ^ (G.band i).r) * (G.band i).len := by
  have e : (Q : ℝ) ^ (G.d + 1) = (Q : ℝ) ^ (G.band i).r * Q ^ (G.d - (G.band i).r) * Q := by
    rw [← pow_add, Nat.add_sub_of_le h.le, pow_succ]
  simp only [cost, Nat.cast_mul, Nat.cast_pow, goal, div_pow, e]
  have hq := qp
  field_simp

end Outer

/-! ## Extending each parity class by unrestricted coordinates -/

theorem grid_add (A : Board) (k r : ℕ) :
    Grid (Grid A (Cube r)) (Cube k) = Grid A (Cube (r + k)) := by
  simp [Grid, Cube, Nat.add_assoc, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right _ _))]

theorem spread {A : Board} {c t : ℝ} {k : ℕ} (C : Pays (Grid A (Cube k)) c)
    (a : Pays (Cube 1) t) (hc : 0 ≤ c) (ht : 0 ≤ t) (r : ℕ) :
    Pays (Grid A (Cube (r + k))) (c * t ^ r) := by
  have p := C.grid (a.cube ht r) hc (by positivity)
  rwa [grid_add, Nat.add_comm k r] at p

namespace Band

variable {d i k : ℕ} {tag : ℕ → ℕ} {L : Band} {x y z : Letter} {A : Board}
  {a b u v : ℕ}

def liftTag (d : ℕ) (tag : ℕ → ℕ) (p : ℕ) := tag (p % 2 ^ d)
def padded (L : Band) (d : ℕ) (x : Letter) (a u : ℕ) :=
  combine d (L.sym (lo L.dim x) a u) (hi L.dim x)

theorem Valid.padded_inside (h : Valid d tag i L)
    (hd : A.dim = d) (subset : ∀ p < 2 ^ d, tag p = i → A.allow p)
    (hx : (Grid L.input (Cube k)).valid x) (ha : a < L.len) (u : ℕ) :
    (Grid A (Cube k)).valid (L.padded d x a u) ∧
    lo d (L.padded d x a u) = L.sym (lo L.dim x) a u ∧
    hi d (L.padded d x a u) = hi L.dim x := by
  obtain ⟨h1, h2⟩ := valid_split hx
  obtain ⟨h3, h4⟩ := h.inside h1 ha u
  have e : A.valid (L.sym (lo L.dim x) a u) := by
    rw [Board.valid, hd]
    exact ⟨h3.1, h3.2.1, subset _ h3.1 h4⟩
  have out := valid_combine e h2
  rw [hd] at out
  exact out

theorem Valid.padded_move (h : Valid d tag i L)
    (hx : (Grid L.input (Cube k)).valid x) (hz : (Grid L.input (Cube k)).valid z)
    (ha : a < L.len) (hb : b < L.len) (hu : u < L.key.count) (hv : v < L.key.count)
    (hit : Hits (L.padded d x a u) y (L.padded d z b v)) :
    (u = v → i ≤ liftTag d tag y.1) ∧ (good L.key u v → i < liftTag d tag y.1) := by
  have e := (hits_split d hit).1
  rw [(h.padded_inside (A := Cube d) rfl (by simp [Cube]) hx ha u).2.1,
    (h.padded_inside (A := Cube d) rfl (by simp [Cube]) hz hb v).2.1] at e
  exact h.step (valid_split hx).1 (valid_split hz).1 ha hb hu hv e

theorem Valid.padded_clear (h : Valid d tag i L)
    (hx : (Grid L.input (Cube k)).valid x) (hy : (Grid L.input (Cube k)).valid y)
    (hz : (Grid L.input (Cube k)).valid z) (ha : a < L.len) (hb : b < L.len)
    (hu : u < L.key.count) (c : Fin L.len) (v : ℕ)
    (hit : Hits (L.padded d x a u) (L.padded d y c v) (L.padded d z b u)) :
    a = b ∧ Hits x y z := by
  have fx := (h.padded_inside (A := Cube d) rfl (by simp [Cube]) hx ha u).2
  have fy := (h.padded_inside (A := Cube d) rfl (by simp [Cube]) hy c.isLt v).2
  have fz := (h.padded_inside (A := Cube d) rfl (by simp [Cube]) hz hb u).2
  have e := hits_split d hit
  rw [fx.1, fy.1, fz.1, fx.2, fy.2, fz.2] at e
  obtain ⟨eq, he⟩ := h.clear (valid_split hx).1 (valid_split hy).1 (valid_split hz).1
    ha hb hu c v e.1
  exact ⟨eq, hits_join L.dim he e.2⟩

def Valid.expand (h : Valid d tag i L) (hd : A.dim = d)
    (sub : ∀ p < 2 ^ d, tag p = i → A.allow p)
    {n : ℕ} (C : Family (Grid L.input (Cube k)) (Fin n)) :
    Tile (Grid A (Cube k)) (liftTag d tag) L.key i n where
  Key := C.Key × (Fin n → Fin L.len)
  sym x j u := L.padded d (C.word x.1 j) (x.2 j).val u
  inside x j u _ := by
    have e := h.padded_inside hd sub (C.inside x.1 j) (x.2 j).isLt u
    change _ ∧ tag (lo d (L.padded d (C.word x.1 j) (x.2 j).val u)).1 = i
    rw [e.2.1]
    exact ⟨e.1, (h.inside (valid_split (C.inside _ _)).1 (x.2 j).isLt u).2⟩
  move x z j u v _ hu hv _ e := h.padded_move (C.inside _ _) (C.inside _ _)
      (x.2 j).isLt (z.2 j).isLt hu hv e
  free := by
    intro x y z f g hf _ e
    have atJ (j : Fin n) := h.padded_clear (C.inside x.1 j) (C.inside y.1 j)
      (C.inside z.1 j) (x.2 j).isLt (z.2 j).isLt (hf j) (y.2 j) (g j) (e j)
    exact Prod.ext (C.sep _ _ _ fun j => (atJ j).2)
      (funext fun j => Fin.ext (atJ j).1)

theorem Valid.padded_offer (h : Valid d tag i L) (hd : A.dim = d)
    (sub : ∀ p < 2 ^ d, tag p = i → A.allow p) {t : ℝ}
    (g : Pays (Grid L.input (Cube k)) t) :
    Offers (Grid A (Cube k)) (liftTag d tag) L.key i (t * L.len) := by
  obtain ⟨c, hc, p⟩ := g
  refine ⟨c, hc, fun n => ?_⟩
  obtain ⟨C, hC⟩ := p n
  refine ⟨h.expand hd sub C, ?_⟩
  change _ ≤ _ * (Fintype.card (C.Key × (Fin n → Fin L.len)) : ℝ)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, ← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right hC (by positivity)

end Band

/-! ## The quotient inequality with extra coordinates -/

namespace Outer

variable {G : Outer} {A : Board} {k m i : ℕ} {z u t r : ℝ}

def Active (G : Outer) (k : ℕ) (t u : ℝ) : Prop :=
  ∀ b, Pays (Grid (parityBoard b) (Cube k)) (u * (G.W b / (Q : ℝ)) * t ^ k)

noncomputable def gain (G : Outer) :=
  (total (fun i => (G.cost i).price) G.n : ℝ) / (((Q ^ (G.d + 1) : ℕ) : ℝ) * Q)

theorem take (ha : A.dim = G.d) (sub : ∀ p < 2 ^ G.d, G.tag p < G.n → A.allow p)
    (hi : i < G.n) (h : Band.Valid G.d G.tag i (G.band i)) (hm : (G.band i).r ≤ m)
    (hz : 0 < z) (hz1 : z ≤ 1) (ht : 0 < z * G.goal) (hu : 0 < u)
    (seed : Pays (Cube 1) (z * G.goal)) (g : G.Active k (z * G.goal) u) :
    Offers (Grid A (Cube k)) (Band.liftTag G.d G.tag) (G.cost i).item i
      (u * (z * G.goal) ^ k * z ^ m * (G.cost i).amount / ((Q ^ (G.d + 1) : ℕ) : ℝ)) := by
  let a := G.band i
  have p := spread (g a.b) seed (by positivity) ht.le a.r
  rw [← grid_add] at p
  have H := h.padded_offer ha (fun x e f => sub x e (f.symm ▸ hi)) p
  have hG := pos_of_mul_pos_right ht hz.le
  have e := item_rate (i := i) G 1 h.bounds_ok.1
  rw [one_pow, one_mul, one_mul] at e
  apply H.mono (by positivity)
  rw [mul_div_assoc, e]
  dsimp only [a]
  rw [mul_pow z G.goal (G.band i).r]
  calc
    _ ≤ u * (z * G.goal) ^ k * z ^ (G.band i).r *
        (G.W (G.band i).b / (Q : ℝ) * G.goal ^ (G.band i).r * (G.band i).len) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one hz.le hz1 hm
    _ = _ := by ring

theorem earn (a : Aux coins) (ha : A.dim = G.d) (ha0 : A.valid (0, 0))
    (sub : ∀ p < 2 ^ G.d, G.tag p < G.n → A.allow p)
    (hn : 0 < G.n) (h : segment G.test 0 G.n)
    (hm : ∀ i < G.n, (G.band i).r ≤ m) (richness : rich G.cost G.n)
    (hz : 0 < z) (hz1 : z ≤ 1) (ht : 1 ≤ z * G.goal) (hu : 0 < u)
    (seed : Pays (Cube 1) (z * G.goal)) (g : G.Active k (z * G.goal) u)
    (hr : 0 ≤ r) (hlt : r * G.goal ^ m < G.gain) :
    Pays (Grid A (Cube k)) (u * r * (z * G.goal) ^ (m + k)) := by
  have hp := zero_lt_one.trans_le ht
  have h0 : (Grid A (Cube k)).valid (0, 0) := by
    have f := (valid_combine ha0 (by simp [Board.valid, Cube] :
      (Cube k).valid (0, 0))).1
    simpa only [combine, mul_zero, add_zero] using f
  rcases le_total 1 (u * r * (z * G.goal) ^ (m + k)) with ge | le
  · have hq := qp
    have hc : (0 : ℝ) < ((Q ^ (G.d + 1) : ℕ) : ℝ) := by rw [Nat.cast_pow]; positivity
    apply payCost (tag := Band.liftTag G.d G.tag) a h0 hn G.cost richness
      (S := u * (z * G.goal) ^ k * z ^ m) (by positivity) hc
      (fun j hj => take ha sub hj (cover h j hj) (hm j hj) hz hz1 hp hu seed g) ge
    rw [mul_div_assoc, show u * r * (z * G.goal) ^ (m + k) =
        u * (z * G.goal) ^ k * z ^ m * (r * G.goal ^ m) by rw [pow_add, mul_pow z G.goal m]; ring]
    exact mul_lt_mul_of_pos_left hlt (by positivity)
  · exact (Pays.one h0).mono (by positivity) le

theorem rate_num {v : ℕ} (hm : m ≤ G.d)
    (h : v * G.t ^ m * Q ^ (G.d - m + 1) < total (fun i => (G.cost i).price) G.n) :
    v / (Q : ℝ) * G.goal ^ m < G.gain := by
  have hq := qp
  unfold gain goal
  rw [Nat.cast_pow, lt_div_iff₀ (by positivity), div_pow,
    show (Q : ℝ) ^ (G.d + 1) = (Q : ℝ) ^ m * Q ^ (G.d - m + 1) from by
      rw [← pow_add, ← Nat.add_assoc, Nat.add_sub_of_le hm]]
  have e : v / (Q : ℝ) * ((G.t : ℝ) ^ m / Q ^ m) * (Q ^ m * Q ^ (G.d - m + 1) * Q) =
      v * (G.t : ℝ) ^ m * Q ^ (G.d - m + 1) := by field_simp
  rw [e]
  exact_mod_cast h

end Outer

/-! ## Amplification of simultaneous lower bounds -/

namespace Outer

/-- A common number of extra coordinates works for all input rates below the target. -/
def Ready (G : Outer) (u : ℝ) : Prop :=
  ∃ k, ∀ z : ℝ, 0 < z → z ≤ 1 → 1 ≤ z * G.goal →
    Pays (Cube 1) (z * G.goal) → G.Active k (z * G.goal) u

variable {G : Outer}

theorem complete {s c : ℝ} (hs : 0 < s) (hc : 1 < c)
    (seed : G.Ready (min 1 s))
    (step : ∀ u : ℝ, 0 < u → u ≤ 1 → G.Ready u → G.Ready (min 1 (u * c))) :
    G.Ready 1 := by
  have hp := zero_lt_one.trans hc
  have h (n : ℕ) : G.Ready (min 1 (s * c ^ n)) := by
    induction n with
    | zero => simpa using seed
    | succ n ih =>
      rcases le_total 1 (s * c ^ n) with le | le
      · rw [min_eq_left le] at ih
        rwa [pow_succ, ← mul_assoc, min_eq_left (one_le_mul_of_one_le_of_one_le le hc.le)]
      rw [min_eq_right le] at ih
      rw [pow_succ, ← mul_assoc]
      exact step _ (by positivity) le ih
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / s) hc
  have ge := (div_lt_iff₀' hs).mp hn
  simpa [min_eq_left ge.le] using h n

noncomputable def amount (G : Outer) (b : ℕ) := G.W b / (Q : ℝ)
noncomputable def nextAmount (G : Outer) (b : ℕ) := ((G.W b + 1 : ℕ) : ℝ) / Q

def extra (G : Outer) (b m : ℕ) : Bool :=
  rich G.cost G.n && every (fun i => decide ((G.band i).r ≤ m)) G.n &&
  decide (0 < G.W b) &&
  decide ((G.W b + 1) * G.t ^ m * Q ^ (G.d - m + 1) < total (fun i => (G.cost i).price) G.n)

end Outer

/-! ## Closing the full-cube recurrence -/

namespace Outer

open Filter Topology
variable {G : Outer}

/-- The full table gives a strict improvement at every scaled target.
Iterating removes the scale factor, so the single-coordinate cube attains
the target up to a fixed multiplicative loss. -/
theorem finish (G : Outer) (a : Aux coins)
    (g : G.Ready 1) (hd : 0 < G.d) (hn : 0 < G.n) (checks : segment G.test 0 G.n)
    (numerics : G.enough) : Pays (Cube 1) G.goal := by
  simp only [enough, Bool.and_eq_true, decide_eq_true_eq] at numerics
  have hq := qp
  have ht : 1 ≤ G.goal := (one_le_div qp).mpr (by exact_mod_cast numerics.1.2)
  have hp := zero_lt_one.trans_le ht
  have hA : G.goal ^ G.d < G.gain := by
    apply lt_trans (b := G.advance ^ G.d)
    · have hu : G.goal < G.advance :=
        (div_lt_div_iff_of_pos_right qp).mpr (by exact_mod_cast Nat.lt_succ_self G.t)
      exact pow_lt_pow_left₀ hu hp.le hd.ne'
    unfold advance gain
    rw [Nat.cast_pow, div_pow, lt_div_iff₀ (by positivity), pow_succ (Q : ℝ) G.d,
      mul_assoc ((Q : ℝ) ^ G.d), ← mul_assoc,
      div_mul_cancel₀ _ (by positivity : (Q : ℝ) ^ G.d ≠ 0), ← sq]
    exact_mod_cast numerics.2
  obtain ⟨k, work⟩ := g
  have hn' : G.goal ^ (G.d + k) < G.gain * G.goal ^ k := by
    rw [pow_add]
    exact mul_lt_mul_of_pos_right hA (by positivity)
  have e : ∀ᶠ x in 𝓝[>] G.goal, x ^ (G.d + k) < G.gain * G.goal ^ k :=
    ((continuousAt_id.pow (G.d + k)).continuousWithinAt).eventually (gt_mem_nhds hn')
  obtain ⟨v, hv, hv'⟩ := (e.and self_mem_nhdsWithin).exists
  have hv0 : G.goal < v := hv'
  have v0 := hp.trans hv0
  have num : v ^ (G.d + k) / G.goal ^ (G.d + k) * G.goal ^ G.d < G.gain := by
    rw [pow_add G.goal, div_mul_eq_div_div_swap, div_mul_cancel₀ _ (by positivity)]
    exact (div_lt_iff₀ (by positivity)).mpr hv
  apply boost ht hv0
  intro z hz hz1 h1 seed
  have h := earn (A := Cube G.d) a rfl (by simp [Board.valid, Cube]) (by simp [Cube]) hn
    checks (m := G.d) (fun j hj => (Band.Valid.bounds_ok (cover checks j hj)).1.le)
    numerics.1.1 hz hz1 h1 zero_lt_one seed (work z hz hz1 h1 seed) (by positivity) num
  rw [one_mul, mul_pow, mul_left_comm, div_mul_cancel₀ _ (by positivity), ← mul_pow,
    show Grid (Cube G.d) (Cube k) = Cube (G.d + k) by simp [Grid, Cube]] at h
  exact Pays.ungroup (by omega) (h1.trans (mul_le_mul_of_nonneg_left hv0.le hz.le)) h

end Outer

/-! ## The simultaneous system of quotient recursions -/

namespace Outer

/-- A second quotient, priced at the very same rates, supplies one of the
simplexes. At most D additional unrestricted coordinates will be needed. -/
def Source (G : Outer) (D b : ℕ) : Prop :=
  ∃ (S : Outer) (m : ℕ), m ≤ D ∧ b + m = S.d ∧
    G.t = S.t ∧ G.W = S.W ∧
    (∀ p < 2 ^ S.d, S.tag p < S.n → (Grid (parityBoard b) (Cube m)).allow p) ∧
    0 < S.n ∧ segment S.test 0 S.n ∧ S.extra b m

variable {G : Outer} {D b k : ℕ} {z u : ℝ}

theorem Source.supply (g : G.Source D b) (a : Aux coins)
    (hz : 0 < z) (hz1 : z ≤ 1) (ht : 1 ≤ z * G.goal)
    (seed : Pays (Cube 1) (z * G.goal))
    (hu : 0 < u) (paid : G.Active k (z * G.goal) u) :
    Pays (Grid (parityBoard b) (Cube (D + k))) (u * G.nextAmount b * (z * G.goal) ^ (D + k)) := by
  obtain ⟨S, m, hm, hd, et, ew, sub, hn, h, num⟩ := g
  have eg : G.goal = S.goal := by rw [goal, goal, et]
  have er : G.nextAmount b = S.nextAmount b := by rw [nextAmount, nextAmount, ew]
  rw [eg] at ht seed paid
  rw [er, eg]
  unfold Active at paid
  rw [ew] at paid
  simp only [extra, Bool.and_eq_true, decide_eq_true_eq, every_iff] at num
  have hq := qp
  have h0 : (Grid (parityBoard b) (Cube m)).valid (0, 0) := by
    simpa [combine] using (valid_combine (parity_zero b) (by simp [Board.valid, Cube] :
      (Cube m).valid (0, 0))).1
  have pos : 0 < S.nextAmount b := by unfold nextAmount; positivity
  have lt : S.nextAmount b * S.goal ^ m < S.gain := rate_num (by omega) num.2
  have R := earn a hd h0 sub hn h num.1.1.2 num.1.1.1 hz hz1 ht hu seed paid pos.le lt
  rw [grid_add] at R
  have hp := zero_lt_one.trans_le ht
  have e := spread R seed (by positivity) hp.le (D - m)
  rw [show D - m + (m + k) = D + k by omega, mul_assoc, mul_assoc, ← pow_add,
    show m + k + (D - m) = D + k by omega, ← mul_assoc] at e
  exact e

/-- Amplify all restricted rates simultaneously. At each step the direct
bounds and the recursive sources use the same D additional coordinates. -/
theorem system (G : Outer) (a : Aux coins) (D : ℕ)
    (bounds : ∀ b, G.W b ≤ Q ^ 2)
    (sources : ∀ b, Pays (parityBoard b) (G.amount b) ∨ G.Source D b) :
    G.Ready 1 := by
  have hq := qp
  let s := 1 / (Q : ℝ) ^ 2
  have hs : 0 < s := by unfold s; positivity
  have hp (b : ℕ) : s * G.W b ≤ 1 := by
    unfold s
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast bounds b
  have hc : 1 < 1 + s := lt_add_of_pos_right _ hs
  apply complete hs hc
  · refine ⟨0, fun z _ _ _ _ b => ?_⟩
    have h0 : (Grid (parityBoard b) (Cube 0)).valid (0, 0) := by
      simpa [combine] using (valid_combine (parity_zero b) (by simp [Board.valid, Cube] :
        (Cube 0).valid (0, 0))).1
    rw [pow_zero, mul_one, ← mul_div_assoc]
    apply (Pays.one h0).mono (by positivity)
    apply (div_le_one hq).mpr
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      ((hp b).trans (by norm_num [Q]))
  · rintro u hu _ ⟨k, h⟩
    refine ⟨D + k, fun z hz hz1 ht seed b => ?_⟩
    have h1 := zero_le_one.trans ht
    rcases sources b with p | p
    · apply (p.grid (seed.cube h1 (D + k)) (by unfold amount; positivity)
        (by positivity)).mono (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
        (min_le_left _ _)) (by positivity)
    have v := p.supply a hz hz1 ht seed hu (h z hz hz1 ht seed)
    apply v.mono (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hu.le
    rw [nextAmount, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, add_mul, one_mul]
    exact (div_le_div_iff_of_pos_right qp).mpr (add_le_add_right (hp b) _)

end Outer

end Z4ThreeTerm.Rec

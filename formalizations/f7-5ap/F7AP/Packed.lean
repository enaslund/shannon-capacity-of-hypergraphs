module

public import F7AP.Progressions

/-!
# A kernel check for scores on triples

Each step is checked at all 343 origins simultaneously. A natural
number stores one 28-bit field per point of a 14 × 14 × 14 box.
Tiling the data periodically lets us translate by a right shift.
The layout is checked explicitly, so no correctness assumption about
the packing code enters the proof.

In a sum of five entries, bits 0–2 catch carries, bits 3–20 give
131071 plus the cost, bits 21–23 count missing entries and bits 24–27
record one plus the integer fourth-difference expression for the flags.
If all entries are present, the flags pass and the cost is nonpositive,
the upper byte is 16 or 128. A bit test rules out both values.
-/

@[expose] public section
namespace Shannon.Five

namespace Packed

/-- A zero entry denotes absence. The flag is bit 1 and the two natural
scores occupy bits 2–15 and 16–30 of a 32-bit entry. -/
def read (b : ℕ) (p : T) :=
  (b >>> (32 * (p.1.val + 7 * p.2.1.val + 49 * p.2.2.val))) % 4294967296

def u (n : ℕ) := n / 4 % 16384
def v (n : ℕ) := n / 65536 % 32768
def flag (n : ℕ) := decide (n / 2 % 2 = 1)
def score (n : ℕ) : Score := (u n, v n)

def addr (a b c : ℕ) := 28 * (a + 14 * (b + 14 * c))
def off (p : T) := addr p.1.val p.2.1.val p.2.2.val

def fill (b : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range 343).map fun i =>
    f ((b >>> (32*i)) % 4294967296) <<< addr (i%7) (i/7%7) (i/49)).sum

def dup (a n : ℕ) := a + (a <<< n)
def tile (b : ℕ) (f : ℕ → ℕ) : ℕ :=
  dup (dup (dup (fill b f) (addr 7 0 0)) (addr 0 7 0)) (addr 0 0 7)

def miss (n : ℕ) := if n = 0 then 262144 else 0
def ends (n : ℕ) := 8 * (u n + miss n + 2097152 * (flag n).toNat)
def near (n : ℕ) := 8 * (v n + miss n + 2097152 * (3 * (flag n).toNat))
def mid (n : ℕ) :=
  8 * (131071 - 2 * (u n + v n) + miss n + 2097152 * (1 - (flag n).toNat))

def cell (z p : ℕ) := (z >>> p) % 2^28

def Layout (b : ℕ) (a d f : Fin 13) : Prop :=
  let i := addr a d f
  let n := read b (a.val, d.val, f.val)
  cell (tile b ends) i = ends n ∧ cell (tile b near) i = near n ∧ cell (tile b mid) i = mid n

instance (b : ℕ) (a d f : Fin 13) : Decidable (Layout b a d f) := by
  unfold Layout
  infer_instance

def mask := fill 0 (fun _ => 1048576)

def tally (b : ℕ) (d : T) :=
  tile b ends + (tile b ends >>> off ((4 : K) • d)) +
    (tile b near >>> off d) + (tile b near >>> off ((3 : K) • d)) +
    (tile b mid >>> off ((2 : K) • d))

def passes (z : ℕ) :=
  let t := z ||| (z >>> 1) ||| (z >>> 2) ||| (z >>> 3) ||| (z >>> 5) ||| (z >>> 6)
    ||| ((z >>> 4) ^^^ (z >>> 7) ^^^ mask)
  t &&& mask = mask

def Check (b : ℕ) (d : T) : Prop := d = 0 ∨ passes (tally b d)

instance (b : ℕ) (d : T) : Decidable (Check b d) := by
  unfold Check passes
  infer_instance

set_option maxRecDepth 4096 in
private theorem mask_ok : ∀ x : T, mask.testBit (20 + off x) := by decide +kernel

private theorem byte_ok {z : ℕ} (h : passes z) (x : T) :
    cell z (off x) / 2^20 ≠ 16 ∧ cell z (off x) / 2^20 ≠ 128 := by
  have bits (i : ℕ) (hi : i < 8) :
      z.testBit (i + (20 + off x)) = (cell z (off x) / 2^20).testBit i := by
    unfold cell
    rw [← Nat.testBit_add, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      decide_eq_true (show i + 20 < 28 by omega), Bool.true_and, show
        off x + (i+20) = i+(20+off x) by omega]
  have zero := bits 0 (by decide)
  rw [zero_add] at zero
  unfold passes at h
  have e := congrArg (fun n : ℕ => n.testBit (20 + off x)) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight,
    mask_ok, zero, bits 1 (by decide), bits 2 (by decide), bits 3 (by decide),
    bits 4 (by decide), bits 5 (by decide), bits 6 (by decide), bits 7 (by decide)] at e
  constructor <;> intro w <;> rw [w] at e <;> contradiction

/-- At most four units can enter the three guard bits from lower positions. -/
private theorem carries (a b c d e p : ℕ) :
    ∃ k < 8, cell (a+b+c+d+e) p =
      (cell a p + cell b p + cell c p + cell d p + cell e p + k) % 2^28 := by
  have step (x y : ℕ) :
      ∃ k ≤ 1, (x+y) / 2^p = x / 2^p + y / 2^p + k := by
    rw [Nat.add_div (by positivity)]
    exact ⟨_, by split <;> decide, rfl⟩
  obtain ⟨i, hi, ei⟩ := step a b
  obtain ⟨j, hj, ej⟩ := step (a+b) c
  obtain ⟨k, hk, ek⟩ := step (a+b+c) d
  obtain ⟨l, hl, el⟩ := step (a+b+c+d) e
  refine ⟨i+j+k+l, by omega, ?_⟩
  simp only [cell, Nat.shiftRight_eq_div_pow, el, ek, ej, ei]
  omega

private theorem flags {e : Row Bool} (h : delta e = 0) :
    let f := (e 0).toNat + (e 4).toNat + 3*(e 1).toNat + 3*(e 3).toNat + (1-(e 2).toNat)
    f = 1 ∨ f = 8 := by
  have lemma' : ∀ a b c d f : Bool, bit a + 3*bit b - bit c + 3*bit d + bit f = 0 →
      let s := a.toNat + f.toNat + 3*b.toNat + 3*d.toNat + (1-c.toNat)
      s = 1 ∨ s = 8 := by decide +kernel
  exact lemma' _ _ _ _ _ h

private theorem shift {b : ℕ} (layout : ∀ a d f, Layout b a d f) (x y : T) :
    cell (tile b ends >>> off y) (off x) = ends (read b (x+y)) ∧
    cell (tile b near >>> off y) (off x) = near (read b (x+y)) ∧
    cell (tile b mid >>> off y) (off x) = mid (read b (x+y)) := by
  let add (a b : K) : Fin 13 := ⟨a.val + b.val, by
    have := a.val_lt
    have := b.val_lt
    omega⟩
  have coe (a b : K) : ((add a b).val : K) = a + b := by
    simp [add, K]
  have idx : off y + off x =
      addr (add x.1 y.1) (add x.2.1 y.2.1) (add x.2.2 y.2.2) := by
    simp only [add, off, addr]
    ring
  have h := layout (add x.1 y.1) (add x.2.1 y.2.1) (add x.2.2 y.2.2)
  simp only [Layout, coe] at h
  simp only [cell, ← Nat.shiftRight_add, idx]
  exact h

private theorem strict {r : Row ℕ} (hs : ∀ i, r i ≠ 0)
    (hf : delta (fun i => flag (r i)) = 0) {k : ℕ} (hk : k < 8)
    (hz : let z := ((ends (r 0) + ends (r 4) + near (r 1) + near (r 3) + mid (r 2) + k)
        % 2^28) / 2^20
      z ≠ 16 ∧ z ≠ 128) :
    center (fun i => score (r i)) < outer (fun i => score (r i)) := by
  have h := flags hf
  simp only [ends, near, mid, miss, ite_eq_right (hs _), add_zero] at hz
  simp only [center, outer, score]
  have hu : u (r 2) < 16384 := Nat.mod_lt _ (by decide)
  have hv : v (r 2) < 32768 := Nat.mod_lt _ (by decide)
  omega

/-- Every compatible nonconstant reading in the support has positive cost. -/
theorem sound {b : ℕ} (layout : ∀ a d f, Layout b a d f) (check : ∀ d, Check b d)
    {t : Row T} (ha : AP t) (hs : ∀ i, read b (t i) ≠ 0)
    (hf : delta (fun i => flag (read b (t i))) = 0) :
    Scored (fun i => score (read b (t i))) (Same t) := by
  obtain ⟨d, hd⟩ := ha
  rcases check d with rfl | h
  · have ht : Same t := fun i => by simpa using hd i
    exact ht.scored (fun a => score (read b a)) ht
  have good := byte_ok h (t 0)
  have get (i : Fin 5) := shift layout (t 0) (slot i • d)
  have p₀ : cell (tile b ends) (off (t 0)) = ends (read b (t 0)) := by
    simpa [slot, off, addr, cell] using (get 0).1
  have p₄ := (get 4).1
  have p₁ := (get 1).2.1
  have p₃ := (get 3).2.1
  have p₂ := (get 2).2.2
  rw [← hd 4] at p₄
  rw [← hd 1, show slot 1 = 1 from rfl, one_smul] at p₁
  rw [← hd 3] at p₃
  rw [← hd 2] at p₂
  unfold tally at good
  obtain ⟨k, hk, s⟩ := carries (tile b ends) (tile b ends >>> off (slot 4 • d))
    (tile b near >>> off d) (tile b near >>> off (slot 3 • d)) (tile b mid >>> off (slot 2 • d))
    (off (t 0))
  rw [p₀, p₄, p₁, p₃, p₂] at s
  rw [show slot 4 = 4 from rfl, show slot 3 = 3 from rfl, show slot 2 = 2 from rfl] at s
  rw [s] at good
  have hlt := strict (r := fun i => read b (t i)) hs hf hk good
  exact ⟨hlt.le, fun eq => (hlt.ne eq).elim⟩

end Packed
end Shannon.Five

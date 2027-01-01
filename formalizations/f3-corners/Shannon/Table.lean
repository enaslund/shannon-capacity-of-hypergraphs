module

public import Shannon.Transfer

@[expose] public section

/-!
# Tables of integer labels

An entry stores nine labels, the three input words (as base-three
integers), and nine indices into an array of amplitudes. The entries
are sorted by their full transcripts.

A menu is selected by just the observer, its input and the earlier
labels. It specifies a consecutive interval of at most four indices
and a label for each of them. We check each entry against these
menus. The lookups can use any data structure, even one that sends
several observations to the same menu.
-/

namespace Shannon.TernaryCorner
open Finset

/-- An entry gives the packed column of each of the three observers. -/
abbrev Entry := ℕ → ℕ

structure Table where
  rows : ℕ
  entry : ℕ → Entry
  menu : ℕ → ℕ
  rangeOf : ℕ → ℕ

namespace Table

/-- A column stores a five-bit input, three four-bit labels biased
by seven and three twelve-bit indices for the choices. -/
def source (c : ℕ) := Nat.land c 31
def select (c t : ℕ) := Nat.land (Nat.shiftRight c (Nat.add 17 (Nat.mul 12 t))) 4095

def input (e : Entry) (j : ℕ) := source (e j)
def pick (e : Entry) (t j : ℕ) := select (e j) t
def label (e : Entry) (t j : ℕ) := Nat.land (Nat.shiftRight (e j) (5+4*t)) 15
def row (e : Entry) (t : ℕ) := label e t 0 + 16*(label e t 1 + 16*label e t 2)
def transcript (e : Entry) := row e 0 + 4096*(row e 1 + 4096*row e 2)
def before (e : Entry) (t : ℕ) :=
  if t = 0 then 0 else if t = 1 then row e 0 else row e 0 + 4096*row e 1
def key (e : Entry) (t j : ℕ) := input e j + 32*(j+3*(t+3*before e t))

/-- The low fourteen bits encode the interval. -/
def start (m : ℕ) := Nat.land m 4095
def count (m : ℕ) := Nat.land (Nat.shiftRight m 12) 3 + 1
def slot (m i : ℕ) := Nat.land (Nat.shiftRight m (14+4*i)) 15

def digit (r k : ℕ) := r / 3^k % 3
def trit (r k : ℕ) : Trit := (digit r k : Trit)

def fits (d : Table) (e : Entry) (t j : ℕ) : Prop :=
  let m := d.menu (key e t j)
  let u := pick e t j
  d.rangeOf u = Nat.land m 16383 ∧ start m ≤ u ∧ u < start m + count m ∧
    slot m (u-start m) = label e t j

def valid (d : Table) (b i : ℕ) : Prop :=
  let e := d.entry i
  (i = 0 ∨ transcript (d.entry (i-1)) < transcript e) ∧
  (∀ j : J, input e j.val < 3^b) ∧
  (∀ k : Fin b, (digit (input e 0) k.val + digit (input e 1) k.val +
    digit (input e 2) k.val) % 3 = 0) ∧
  (∀ t : J, label e t.val 0 + label e t.val 1 + label e t.val 2 = 21) ∧
  ∀ t j : J, d.fits e t.val j.val

instance (d : Table) (e : Entry) (t j : ℕ) : Decidable (d.fits e t j) := by unfold fits; infer_instance
instance (d : Table) (b i : ℕ) : Decidable (d.valid b i) := by unfold valid; infer_instance

def Valid (d : Table) (b : ℕ) := ∀ i : Fin d.rows, d.valid b i.val

variable {d : Table} {b : ℕ}

theorem Valid.unique (h : d.Valid b) :
    Function.Injective (fun i : Fin d.rows => transcript (d.entry i.val)) := by
  apply StrictMono.injective
  generalize hn : d.rows = n
  cases n with
  | zero => exact fun ⦃i _⦄ _ => Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (h ⟨i.val+1, hn.symm ▸ i.succ.isLt⟩).1.resolve_left (Nat.succ_ne_zero _)

theorem trit_inj {x y : ℕ} (hx : x < 3^b) (hy : y < 3^b)
    (e : ∀ k : Fin b, trit x k.val = trit y k.val) : x = y := by
  induction b generalizing x y with
  | zero => simp at hx hy; omega
  | succ b ih =>
    have t : x % 3 = y % 3 := by
      have v := congrArg ZMod.val (e 0)
      simpa [trit,digit,ZMod.val_natCast] using v
    rw [pow_succ] at hx hy
    have z : x / 3 = y / 3 := by
      apply ih ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
        ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy)
      intro i
      simpa [trit,digit,Nat.div_div_eq_div_mul,pow_succ'] using e i.succ
    omega

theorem Valid.trit_sum (h : d.Valid b) (i : Fin d.rows) (k : Fin b) :
    trit (input (d.entry i.val) 0) k.val + trit (input (d.entry i.val) 1) k.val +
      trit (input (d.entry i.val) 2) k.val = 0 := by
  rw [trit,trit,trit, ← Nat.cast_add, ← Nat.cast_add,ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero ((h i).2.2.1 k)

def signed (e : Entry) (t j : J) := (label e t.val j.val : ℤ) - 7

theorem Valid.zero (h : d.Valid b) (i : Fin d.rows) (t : J) :
    signed (d.entry i.val) t 0 + signed (d.entry i.val) t 1 + signed (d.entry i.val) t 2 = 0 := by
  have := (h i).2.2.2.1 t
  simp only [signed, show (0 : J).val = 0 from rfl,show (1 : J).val = 1 from rfl,
    show (2 : J).val = 2 from rfl]
  omega

private theorem row_eq {e f : Entry} (t : J) (h : signed e t = signed f t) :
    row e t.val = row f t.val := by
  have l (j : J) : label e t.val j.val = label f t.val j.val := by
    have := congrFun h j
    unfold signed at this
    omega
  exact congrArg₂ (· + ·) (l 0) (congrArg (16 * ·)
    (congrArg₂ (· + ·) (l 1) (congrArg (16 * ·) (l 2))))

theorem Valid.determine (h : d.Valid b) (i k : Fin d.rows)
    (e : ∀ t, signed (d.entry i.val) t = signed (d.entry k.val) t) : i = k := by
  apply h.unique
  unfold transcript
  have v := fun t => row_eq t (e t)
  simpa only [show (0 : J).val = 0 from rfl,show (1 : J).val = 1 from rfl,
    show (2 : J).val = 2 from rfl] using congrArg₂ (· + ·) (v 0) (congrArg (4096 * ·)
      (congrArg₂ (· + ·) (v 1) (congrArg (4096 * ·) (v 2))))

theorem key_eq {e f : Entry} (t j : J) (a : input e j.val = input f j.val)
    (h : ∀ k < t, signed e k = signed f k) : key e t.val j.val = key f t.val j.val := by
  have eq : before e t.val = before f t.val := by
    fin_cases t
    · rfl
    · exact row_eq 0 (h _ (by decide))
    · exact congrArg₂ (· + ·) (row_eq 0 (h _ (by decide)))
        (congrArg (4096 * ·) (row_eq 1 (h _ (by decide))))
  rw [key,key,a,eq]

theorem bounds (m : ℕ) :
    start (Nat.land m 16383) = start m ∧ count (Nat.land m 16383) = count m := by
  change (m &&& 16383) &&& 4095 = m &&& 4095 ∧
    ((m &&& 16383) >>> 12 &&& 3) + 1 = (m >>> 12 &&& 3) + 1
  rw [Nat.and_assoc, Nat.shiftRight_and_distrib, Nat.and_assoc]
  exact ⟨rfl,rfl⟩

end Table
end Shannon.TernaryCorner

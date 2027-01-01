module

public import Mathlib.Data.List.Range
public import Mathlib.Tactic.Ring

/-!
# Parallel comparison of ranks

A lane has 12 bits for a rank and a spare high bit. For ranks x,y
the high bit of 4096 + x - y tests y ≤ x, and decrementing the bias
tests y < x. No borrow or carry can cross a lane boundary. We can
thus check all the auxiliary triples at once with natural numbers.
-/

@[expose] public section
namespace Shannon.Seven.Lanes

variable {α : Type} {l : List α}

def pack (l : List α) (f : α → ℕ) : ℕ :=
  l.foldr (fun t a => f t + 8192 * a) 0

private lemma cons (a : α) (l : List α) (f : α → ℕ) :
    pack (a :: l) f = f a + 8192 * pack l f := rfl

private lemma add (l : List α) (f g : α → ℕ) :
    pack l (fun t => f t + g t) = pack l f + pack l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons, ih, cons, cons]; ring

private lemma mul (l : List α) (n : ℕ) (f : α → ℕ) :
    pack l (fun t => n * f t) = n * pack l f := by
  induction l with
  | nil => simp [pack]
  | cons a l ih => rw [cons, ih, cons]; ring

private lemma zero (l : List α) : pack l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [cons, ih]

/-- Deposit one value at all lanes with a given label. This form uses
only one multiplication per label when the same projections recur. -/
def scatter (l : List α) (p : α → ℕ) (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range m).foldr (fun i v => f i * pack l (fun t => if p t = i then 1 else 0) + v) 0

theorem scatter_eq (l : List α) (p : α → ℕ) (m : ℕ) (f : ℕ → ℕ) :
    scatter l p m f = pack l (fun t => if p t < m then f (p t) else 0) := by
  suffices ∀ s : List ℕ, s.Nodup →
      s.foldr (fun i v => f i * pack l (fun t => if p t = i then 1 else 0) + v) 0 =
      pack l (fun t => if p t ∈ s then f (p t) else 0) by
    simpa only [scatter, List.mem_range] using this (List.range m) List.nodup_range
  intro s hs
  induction s with
  | nil => simp [zero]
  | cons i s ih =>
    obtain ⟨h,hs⟩ := List.nodup_cons.mp hs
    rw [List.foldr_cons, ih hs, ← mul, ← add]
    congr 1
    funext t
    by_cases ht : p t = i <;> simp [ht, h]

def check (ones x y z mask : ℕ) : Bool :=
  let u := 4096 * ones + x - y
  let v := 4096 * ones + z - y
  (mask &&& u &&& v &&& ((u - ones) ||| (v - ones))) == 0

private lemma diff (l : List α) (x y : α → ℕ) (hy : ∀ t, y t < 4096)
    (n : ℕ) (hn : 4095 ≤ n) :
    n * pack l (fun _ => 1) + pack l x - pack l y =
      pack l (fun t => n + x t - y t) := by
  have h : pack l (fun t => n + x t - y t) + pack l y =
      n * pack l (fun _ => 1) + pack l x := by
    rw [← add, ← mul, ← add]
    congr 1
    funext t
    have := hy t
    omega
  omega

private lemma bit {t : α} (ht : t ∈ l) :
    ∃ i : ℕ, ∀ f : α → ℕ, (∀ u, f u < 8192) →
      ((pack l f).testBit i = true ↔ 4096 ≤ f t) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨12, fun f hf => ?_⟩
      rw [cons, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      have := hf t
      omega
    obtain ⟨i, hi⟩ := ih ht
    refine ⟨i+13, fun f hf => ?_⟩
    rw [cons, Nat.testBit_add, show 2^13 = 8192 by decide, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (hf a), Nat.zero_add]
    exact hi f hf

theorem sound {t : α} (ht : t ∈ l) (x y z : α → ℕ) (p : α → Bool)
    (hx : ∀ u, x u < 4096) (hy : ∀ u, y u < 4096) (hz : ∀ u, z u < 4096)
    (ok : check (pack l (fun _ => 1)) (pack l x) (pack l y) (pack l z)
        (pack l (fun u => if p u then 4096 else 0)))
    (hp : p t) (h₁ : y t ≤ x t) (h₂ : y t ≤ z t) :
    x t = y t ∧ y t = z t := by
  obtain ⟨i, hi⟩ := bit ht
  have cmp (v : α → ℕ) (hv : ∀ u, v u < 4096) (n : ℕ) (lo : 4095 ≤ n) (up : n ≤ 4096) :
      (n * pack l (fun _ => 1) + pack l v - pack l y).testBit i = true ↔
        4096 ≤ n + v t - y t := by
    rw [diff l v y hy n lo]
    exact hi _ fun u => by have := hv u; omega
  have sub (v : α → ℕ) :
      4096 * pack l (fun _ => 1) + pack l v - pack l y - pack l (fun _ => 1) =
      4095 * pack l (fun _ => 1) + pack l v - pack l y := by omega
  have m := (hi (fun u => if p u then 4096 else 0) (by intro u; split <;> decide)).mpr (by simp [hp])
  have hu := (cmp x hx 4096 (by decide) le_rfl).mpr (by omega)
  have hv := (cmp z hz 4096 (by decide) le_rfl).mpr (by omega)
  have e := congrArg (fun n : ℕ => n.testBit i) (eq_of_beq ok)
  simp only [sub, Nat.testBit_and, Nat.testBit_or, m, hu, hv,
    Bool.true_and, Nat.zero_testBit, Bool.or_eq_false_iff] at e
  have h₃ := (cmp x hx 4095 le_rfl (by decide)).not.mp (by simp [e.1])
  have h₄ := (cmp z hz 4095 le_rfl (by decide)).not.mp (by simp [e.2])
  omega

end Shannon.Seven.Lanes

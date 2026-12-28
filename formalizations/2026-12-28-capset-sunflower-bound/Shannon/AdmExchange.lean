module

public import Shannon.AdmVouchers

@[expose] public section

/-!
# Local registers and global addresses

The inputs of a program occupy consecutive registers. Conversely the
outputs occupy consecutive global addresses. The tests compare the type,
mask and all reference numerators of each exported estimate.
-/

namespace Shannon.Adm.Partition
open Tensor Reverse

namespace Voucher

def load (a : Store) (l : List Voucher) (i : ℕ) (t : Table) : Table :=
  match l with
  | [] => t
  | p::ps => load a ps (i+1) (t.set i ((a p.addr).fetch i))

def inspect (t : Table) (a : Store) (m : ℕ) : List Voucher → Bool
  | [] => true
  | p::ps => decide (p.addr < 2^10 ∧ (t.get p.addr).label = a m) && inspect t a (m+1) ps

variable {V : Global adm} {w : World} {a : Store} {t : Table} {l : List Voucher}
    {m i : ℕ} {x y : ℕ → ℝ}

lemma loaded (k : Known V w a m x) (h : Linked x y l i) (e : ∀ p ∈ l, p.addr < m)
    (hi : i+l.length ≤ 2^10) (ht : t.Stable V y w) (hf : t.Filled) :
    (load a l i t).Stable V y w ∧ (load a l i t).Filled := by
  induction l generalizing i t with
  | nil => exact ⟨ht,hf⟩
  | cons p l ih =>
    rw [List.length_cons] at hi
    have h₀ : i < 2^10 := by omega
    have c := h 0 p rfl
    have g : Linked x y l (i+1) := by
      intro j q hq
      rw [show i+1+j = i+(j+1) by omega]
      exact h (j+1) q hq
    rw [load]
    refine ih g (fun q hq => e q (List.mem_cons_of_mem _ hq)) (by omega)
      (ht.set h₀ (fun _ _ _ _ => rfl) ?_) (hf.set h₀ _)
    intro z hz
    have u : Copies x z p.addr i := ⟨c.source,c.dest,
      fun j hj => (hz j hj).trans (c.same j hj)⟩
    exact u.right (e := (a p.addr).read) (k p.addr (e p List.mem_cons_self))

lemma inspected (h : inspect t a m l = true) :
    ∀ i p, l[i]? = some p → p.addr < 2^10 ∧ (t.get p.addr).label = a (m+i) := by
  induction l generalizing m with
  | nil => simp
  | cons p l ih =>
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i q hq
    cases i with
    | zero =>
      obtain rfl : p = q := Option.some.inj hq
      exact h.1
    | succ i =>
      rw [show m+i.succ = m+1+i by omega]
      exact ih h.2 i q hq

lemma exported (k : Known V w a m x) (h : inspect t a m l = true)
    (hn : m+l.length ≤ 2^16) (ht : t.Safe V y w) (hf : t.Filled) :
    Known V w a (m+l.length) (redirect y x l m) ∧ Linked y (redirect y x l m) l m := by
  have e := inspected h
  have he : ∀ p ∈ l, p.addr < 2^16 := by
    intro p hp
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
    exact (e i p hi).1.trans (by decide)
  have g := linked_redirect y x he hn
  refine ⟨fun i hi => ?_,g⟩
  rcases lt_or_ge i m with h₁|h₁
  · exact k.transfer (by omega) (preserves y x l m) i h₁
  have h₂ : i-m < l.length := by omega
  let p := l[i-m]
  have hp : l[i-m]? = some p := List.getElem?_eq_getElem h₂
  have e₁ := e (i-m) p hp
  have g₁ := g (i-m) p hp
  rw [Nat.add_sub_of_le h₁] at e₁ g₁
  rw [←e₁.2]
  exact g₁.right (e := (t.get p.addr).label.read) (hf.fetch ht p.addr e₁.1)

end Voucher
end Shannon.Adm.Partition

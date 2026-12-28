module

public import Shannon.FlowerRoute

@[expose] public section

/-!
# Soundness of route instructions

An entry carries an actual price of a physical arm in the product,
on its recorded subset and with the recorded mark. This invariant is
preserved when the two inputs come from different position orders.
-/

noncomputable section
namespace Shannon.Flower.Wide.Route
open Tensor Target Schedule

variable {b : Book} {α : Type} (f : Route) (M : Panel b) (B : Base α)

def weight (i : ℕ) := (M.t (f.token i)).v

lemma positive (i : ℕ) : 0 < f.weight M i := (M.t _).vp
lemma paid (i : ℕ) : M.L (f.factor b i) (f.weight M i) := M.ratio _

def Gives (J : Finset ℕ) (m : Option ℕ) (i : Fin 3) (q : Quote) : Prop :=
  ∃ x, B.Arm (f.weight M) M.V J m i x ∧ M.L q x

def Valid (p : Entry) :=
  f.Gives M B (f.bits p.mask) p.mark (arm p.side) p.price

def Sound (a : Stack) :=
  (∀ p ∈ a.fresh, f.Valid M B p) ∧
  (∀ l ∈ a.blocks, ∀ p ∈ l, f.Valid M B p)

structure Basis (u : Seed) (i : α) : Prop where
  pos : ∀ k, 0 < B.w k
  label : B.role i = 0
  center : M.L u.center (B.w i)
  init : ∀ s, f.Valid M B (u.initial s)
  extra : ∀ e, u.extra = some e → ∀ j k,
    f.Gives M B {j} none 1
      (b.sun k (e+f.factor b j*u.second) (u.second+f.factor b j*u.center)) ∧
    f.Gives M B {j} (some j) 1 (b.sun k (e+f.factor b j*u.second) u.second)

variable {f M B} {u : Seed} {i : α} {a : Stack}

private lemma pick {l : List Entry} {z : Entry} (h : ∀ p ∈ l, f.Valid M B p)
    (hz : f.Valid M B z) (n : ℕ) :
    f.Valid M B (l[n]?.getD z) := by
  cases e : l[n]? with
  | none => exact hz
  | some p => exact h p (List.mem_of_getElem? e)

lemma Sound.read (h : f.Sound M B a) {z : Entry} (hz : f.Valid M B z) (n : ℕ) :
    f.Valid M B (a.read n z) := by
  unfold Stack.read
  split
  · exact pick h.1 hz _
  apply pick _ hz
  cases e : a.blocks[(n-a.n)/32]? with
  | none => simp
  | some l => exact h.2 l (List.mem_of_getElem? e)

lemma Sound.push (h : f.Sound M B a) {p : Entry} (hp : f.Valid M B p) :
    f.Sound M B (a.push p) := by
  have fresh : ∀ q ∈ p :: a.fresh, f.Valid M B q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hp
    · exact h.1 _ hq
  unfold Stack.push
  split
  · refine ⟨by simp,?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact fresh
    · exact h.2 _ hl
  · exact ⟨fresh,h.2⟩

private lemma advance (s : Bool) : Orders.advance (arm (!s)) = arm s := by
  cases s <;> rfl

private lemma positive_arm (s : Bool) : arm s ≠ 0 := by cases s <;> decide

namespace Basis

variable (h : f.Basis M B u i)
include h

lemma splitShell (j : ℕ) (m : Option ℕ) (k : ℕ) :
    f.Valid M B (f.splitShell b u j m k) := by
  unfold Route.splitShell
  split
  next h₀ =>
    cases e : u.extra with
    | none => exact h.init _
    | some v =>
      have ex := h.extra v e j k
      rcases h₀ with ⟨hj,rfl|rfl⟩
      · simpa only [Valid,bits_single _ hj,arm,↓reduceIte,Bool.false_eq_true] using ex.1
      · simpa only [Valid,bits_single _ hj,arm,↓reduceIte,Bool.false_eq_true,reduceCtorEq] using ex.2
  · exact h.init _

lemma extend {p q : Entry} (hp : f.Valid M B p) (hq : f.Valid M B q)
    (j : ℕ) (m : Option ℕ) (s : Bool) (k : ℕ) :
    f.Valid M B (f.extend b u p q j m s k) := by
  unfold Route.extend
  split
  next g =>
    obtain ⟨hj,ht,hm,hs,eq,hq',hs'⟩ := g
    have fresh : j ∉ f.bits p.mask := by simp [bits,ht]
    unfold Valid at hp hq
    rw [hm,hs] at hp
    rw [eq,hq',hs'] at hq
    obtain ⟨x,hx,vx⟩ := hp
    obtain ⟨y,hy,vy⟩ := hq
    have kept : B.Arm (f.weight M) M.V (f.bits p.mask) m (Orders.advance (arm (!s))) y := by
      rw [advance]
      split at hy
      next e => subst m; exact Base.unmarked fresh hy
      · exact hy
    have hv := f.positive M j
    have t := f.paid M j
    simp only [Valid,bits_insert _ hj,← advance s]
    by_cases e : (if m = some j then (2:Fin 3) else 1) = Orders.advance (arm (!s))
    · rw [ite_eq_left e]
      have cen := Base.center i (h.pos i) h.label (f.bits p.mask) none (v := f.weight M) (V := M.V)
      have z := M.sun k (t.mul vx) (M.plus vy (t.mul h.center))
      have py : 0 < y := Region.Has.pos hy
      rw [ordered_value _ _ _ (add_pos py (mul_pos hv (h.pos i))),add_comm y] at z
      exact ⟨_,Base.append_sum fresh hv (positive_arm _) e cen hx kept,z⟩
    · rw [ite_eq_right e]
      have z := M.sun k (t.mul vx) vy
      rw [ordered_value _ _ _ (Region.Has.pos hy)] at z
      exact ⟨_,Base.append fresh hv (positive_arm _) hx kept,z⟩
  · exact h.init _

lemma eval (ha : f.Sound M B a) (k : ℕ) : f.Valid M B (f.eval b u a k) := by
  unfold Route.eval
  dsimp only
  split
  · exact h.init _
  · exact h.init _
  · exact h.splitShell _ _ _
  · exact h.extend (ha.read (h.init _) _) (ha.read (h.init _) _) _ _ _ _

lemma replay : f.Sound M B (f.run b u) := by
  suffices ∀ (l : List ℕ) (a : Stack), f.Sound M B a →
      f.Sound M B (l.foldl (fun s k => s.push (f.eval b u s k)) a) from
    this f.tape empty (by simp [Sound,empty])
  intro l
  induction l with
  | nil => exact fun _ ha => ha
  | cons k l ih => exact fun _ ha => ih _ (ha.push (h.eval ha k))

end Basis
end Shannon.Flower.Wide.Route

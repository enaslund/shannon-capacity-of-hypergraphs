module

public import Shannon.FlowerArms

@[expose] public section

/-!
# Reading a completed route

The last position is a normalized binary contact. All earlier positions
carry ratios, so the price must be multiplied by the corresponding
reciprocals in order. In the paired case the two arms come from different
marked projections. A failed lookup returns only the zero estimate.
-/

namespace Shannon.Flower.Wide.Route
open Tensor Target Schedule

def Entry.Has (p : Entry) (mask : ℕ) (m : Option ℕ) (side : Bool) :=
  p.mask = mask ∧ p.mark = m ∧ p.side = side

instance (p k m s) : Decidable (Entry.Has p k m s) := by unfold Entry.Has; infer_instance

variable (f : Route) (b : Book) (u : Seed)

def low := 2^f.depth-1
def left := f.low ||| 2^f.depth
def right := f.low ||| 2^(f.depth+1)

def fetch (i : ℕ) := (f.run b u).read (word 14 f.output i) (u.initial false)

def refund (x : Quote) : ℕ → Quote
  | 0 => x
  | n+1 => refund x n * b.rebate (f.token n)

def finish (x y : Quote) (n : ℕ) :=
  let z : Offer := ⟨u.center,x,y,1⟩
  f.refund b (z.step b f.last (Wide.gates f.gates 3)).arm n

def price :=
  let p := f.fetch b u 0
  let q := f.fetch b u 1
  if p.Has f.left (some f.depth) false ∧ q.Has f.left (some f.depth) true then
    if f.paired then
      let r := f.fetch b u 2
      let s := f.fetch b u 3
      if r.Has f.right (some (f.depth+1)) false ∧ s.Has f.right none true then
        let e := f.factor b f.depth
        let w := f.factor b (f.depth+1)
        let l := b.sun (f.gate 1) (e*r.price) (e*u.center+s.price)
        let h := b.sun (f.gate 2) (w*q.price) (w*u.center+p.price)
        f.finish b u l h (f.depth+2)
      else .idle
    else f.finish b u p.price q.price (f.depth+1)
  else .idle

noncomputable section
variable {b} {α : Type} (M : Panel b)

def cost (n : ℕ) := ∏ j ∈ Finset.range n, Binary.s M.V (f.weight M j)

lemma cost_pos (n : ℕ) : 0 < f.cost M n := by
  apply Finset.prod_pos
  intro j _
  rw [weight,(M.t _).bill]
  exact one_div_pos.mpr (M.t _).yp

lemma refund_ok {q : Quote} {x : ℝ} (hq : M.L q x) (n : ℕ) :
    M.L (f.refund b q n) (x*(f.cost M n)⁻¹) := by
  induction n with
  | zero => simpa only [refund,cost,Finset.range_zero,Finset.prod_empty,inv_one,mul_one] using hq
  | succ n ih =>
    rw [cost,Finset.prod_range_succ,mul_inv,← mul_assoc,weight,Axial.Contact.bill,one_div,inv_inv]
    exact ih.mul (M.y _)

lemma finish_ok {x y : Quote} {a c d r : ℝ} (n : ℕ)
    (ha : M.L u.center a) (hc : M.L x c) (hd : M.L y d)
    (h : signedCost M.V a c d ≤ f.cost M n * r) :
    M.L (f.finish b u x y n) r := by
  have z : M.Covers ⟨u.center,x,y,1⟩ (signedCost M.V a c d) :=
    ⟨a,c,d,1,⟨ha,hc,hd,M.one⟩,(mul_one _).le⟩
  apply (f.refund_ok M (z.step f.last (Wide.gates f.gates 3)).arm n).mono
  rwa [mul_inv_le_iff₀ (f.cost_pos M n),mul_comm r]

variable {f M u} {B : Base α} {i : α} {m : Option ℕ} {s : Bool} {j : ℕ}

lemma Valid.left {p : Entry} (hp : f.Valid M B p) (key : p.Has f.left m s) :
    f.Gives M B (insert f.depth (Finset.range f.depth)) m (arm s) p.price := by
  unfold Valid at hp
  rwa [key.1,key.2.1,key.2.2,Route.left,bits_insert _ (by omega),low,bits_low] at hp

lemma Valid.right {p : Entry} (hp : f.Valid M B p) (key : p.Has f.right m s) :
    f.Gives M B (insert (f.depth+1) (Finset.range f.depth)) m (arm s) p.price := by
  unfold Valid at hp
  rwa [key.1,key.2.1,key.2.2,Route.right,bits_insert _ (by omega),low,bits_low] at hp

namespace Basis
variable (h : f.Basis M B u i)
include h

lemma fetch (k : ℕ) : f.Valid M B (f.fetch b u k) := h.replay.read (h.init _) _

variable [Fintype α] [Nonempty α]

lemma price : M.L (f.price b u) (B.M.price M.V B.w) := by
  have nonneg : M.L .idle (B.M.price M.V B.w) := B.M.nonneg M.V _
  unfold Route.price
  dsimp only
  split
  next keys =>
    obtain ⟨l,hl,ql⟩ := (h.fetch 0).left keys.1
    obtain ⟨r,hr,qr⟩ := (h.fetch 1).left keys.2
    split
    · split
      next keys' =>
        obtain ⟨c,hc,qc⟩ := (h.fetch 2).right keys'.1
        obtain ⟨d,hd,qd⟩ := (h.fetch 3).right keys'.2
        have a := f.paid M f.depth
        have z := f.paid M (f.depth+1)
        have x := M.sun (f.gate 1) (a.mul qc) (M.plus (a.mul h.center) qd)
        have y := M.sun (f.gate 2) (z.mul qr) (M.plus (z.mul h.center) ql)
        rw [ordered_value M.V _ _ (add_pos (mul_pos (f.positive M _) (h.pos i))
          (Region.Has.pos hd))] at x
        rw [ordered_value M.V _ _ (add_pos (mul_pos (f.positive M _) (h.pos i))
          (Region.Has.pos hl))] at y
        have t := Base.paired_price (f.positive M) h.pos i h.label
          (by omega : f.depth ≠ f.depth+1) (by simp) (by simp) hl hr hc hd
        apply f.finish_ok u M _ h.center x y
        rw [cost,Finset.range_add_one,Finset.range_add_one,Finset.insert_comm]
        exact t
      · exact nonneg
    · have t := Base.close_arm (f.positive M) h.pos
        (Base.center i (h.pos i) h.label _ _) hl hr
      apply f.finish_ok u M _ h.center ql qr
      rw [cost,Finset.range_add_one]
      exact t
  · exact nonneg

end Basis
end
end Shannon.Flower.Wide.Route

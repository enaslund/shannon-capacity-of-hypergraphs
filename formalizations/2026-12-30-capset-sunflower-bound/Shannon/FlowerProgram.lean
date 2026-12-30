module

public import Shannon.FlowerSpace
public import Shannon.History

@[expose] public section

/-!
# A common product layout

The low bit requests saving a price. The next four bits select the
operation. A coordinate takes a five-bit position and a two-bit
symbol. A product or a quotient takes up to four twelve-bit backward
references. Beyond bit 52, a quotient carries its exclusion proofs.
The same layout can be instantiated at many different contacts.
-/

namespace Shannon.Flower.Wide.Product
open Parity

structure Plan where
  size : ℕ
  tags : ℕ
  blocks : List Family
  program : List ℕ

def Plan.shape (p : Plan) : Shape := ⟨(Book.mk p.tags 0).kind,p.tags >>> 96⟩

def Plan.block (p : Plan) (i : ℕ) := p.blocks[i]?.getD .empty

def op (u : ℕ) := (u >>> 1)%16
def coordinate (u : ℕ) := (u >>> 5)%32
def symbol (u : ℕ) := Fin.ofNat 4 (u >>> 10)
def ref (u i : ℕ) := word 12 (u >>> 5) i
def proof (u : ℕ) := u >>> 53
def saved (u : ℕ) := u.testBit 0

def gate : ℕ → Gate
  | 0 => .sum
  | 1 => .form .bin
  | 2 => .form .tri
  | 3 => .form .corner
  | 4 => .form .shell
  | 5 => .form .line
  | _ => .form .trit

abbrev Families := History Family

def family (p : Plan) (h : Families) (u : ℕ) : ℕ → Family
  | 0 => .unit
  | 1 => .single (coordinate u) (symbol u)
  | 2 => p.block (coordinate u)
  | 3 => .cross (h.get (ref u 0)) (h.get (ref u 1))
  | j+4 => (gate j).join fun i => h.get (ref u i)

def legal (p : Plan) (h : Families) (u : ℕ) : ℕ → Bool
  | 0 | 2 => true
  | 1 => coordinate u < p.size
  | 3 => decide (free p.shape (h.get (ref u 0)) (h.get (ref u 1)))
  | j+4 => (gate j).accepts p.shape (fun i => h.get (ref u i)) (proof u)

def advance (p : Plan) (h : Families) (u : ℕ) := h.push (family p h u (op u))

def verify (p : Plan) (h : Families) : List ℕ → Bool
  | [] => (Family.info p.shape (h.get 0)).live < 2^p.size
  | u::l => legal p h u (op u) && verify p (advance p h u) l

def Plan.check (p : Plan) := verify p (History.nil .empty) p.program

/-- Values and refunds supplied at the leaves. -/
structure Prices where
  site : ℕ → Fin 4 → Quote
  block : ℕ → Quote
  refund : Quote

variable {p : Plan} {b : Book} {M : Panel b} {D : Space p.shape} {v : Prices}

structure Ready (M : Panel b) (D : Space p.shape) (v : Prices) (r : ℝ) : Prop where
  site : ∀ i < p.size, ∀ d, Pays M D (.single i d) (v.site i d)
  block : ∀ i, Pays M D (p.block i) (v.block i)
  refund : M.L v.refund r⁻¹
  pos : 0 < r
  upper : ∀ a : Family, (a.info p.shape).live < 2^p.size →
    ∀ x, Region.Can M.V D.host a.Has x → x ≤ r

variable {r : ℝ}

lemma Ready.extend (e : Ready M D v r) (u : ℝ) : Ready (M.extend u) D v r :=
  ⟨fun i hi d => (e.site i hi d).extend u,fun i => (e.block i).extend u,
    by rw [Panel.L,delta_extend]; exact e.refund.extend u,e.pos,e.upper⟩

lemma Ready.finish (e : Ready M D v r) {a : Family} {z : Quote}
    (h : Pays M D a z) (g : (a.info p.shape).live < 2^p.size) :
    M.L (z*v.refund) 1 := by
  obtain ⟨x,hx,k⟩ := h
  exact (k.mul e.refund).mono ((mul_inv_le_iff₀ e.pos).mpr (by
    rw [one_mul]; exact e.upper _ g _ hx))

def estimate (b : Book) (v : Prices) (t : History Quote) (u k : ℕ) : ℕ → Quote
  | 0 => 1
  | 1 => v.site (coordinate u) (symbol u)
  | 2 => v.block (coordinate u)
  | 3 => t.get (ref u 0) * t.get (ref u 1)
  | j+4 => (gate j).price b k fun i => t.get (ref u i)

theorem estimate_ok {h : Families} {t : History Quote} (e : Ready M D v r)
    (g : History.Paired (Pays M D) h t) (u k j : ℕ)
    (l : legal p h u j = true) :
    Pays M D (family p h u j) (estimate b v t u k j) := by
  match j with
  | 0 => exact Pays.unit
  | 1 => exact e.site _ (of_decide_eq_true l) _
  | 2 => exact e.block _
  | 3 => exact (g.get _).cross (g.get _) (of_decide_eq_true l)
  | j+4 => exact Pays.gate (gate j) _ _ k (fun i => g.get (ref u i)) l

end Shannon.Flower.Wide.Product

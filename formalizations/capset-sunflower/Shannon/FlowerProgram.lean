module

public import Shannon.FlowerSpace
public import Shannon.History
public import Shannon.FlowerLedger

@[expose] public section

/-!
# Checking and pricing a product layout

The low bit requests saving a price. The next four bits select the
operation. A coordinate takes a five-bit position and a two-bit
symbol. A product or a quotient takes up to four thirteen-bit backward
references. Beyond bit 56, a quotient carries its exclusion proofs.
The same layout can be instantiated at many different contacts.
-/

namespace Shannon.Flower.Wide.Product
open Parity

structure Plan where
  size : ℕ
  tags : ℕ
  blocks : List Family
  program : List ℕ

def Plan.shape (p : Plan) : Shape := ⟨(Book.mk p.tags 0 0).kind, p.tags >>> 96⟩

def Plan.block (p : Plan) (i : ℕ) := p.blocks[i]?.getD .empty

def op (u : ℕ) := (u >>> 1) % 16
def coordinate (u : ℕ) := (u >>> 5) % 32
def symbol (u : ℕ) := Fin.ofNat 4 (u >>> 10)
def ref (u i : ℕ) := word 13 (u >>> 5) i
def proof (u : ℕ) := u >>> 57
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
  | j + 4 => (gate j).join fun i => h.get (ref u i)

def legal (p : Plan) (h : Families) (u : ℕ) : ℕ → Bool
  | 0 | 2 => true
  | 1 => coordinate u < p.size
  | 3 => decide (free p.shape (h.get (ref u 0)) (h.get (ref u 1)))
  | j + 4 => (gate j).accepts p.shape (fun i => h.get (ref u i)) (proof u)

def advance (p : Plan) (h : Families) (u : ℕ) := h.push (family p h u (op u))

def verify (p : Plan) (h : Families) : List ℕ → Bool
  | [] => (Family.info p.shape (h.get 0)).live < 2 ^ p.size
  | u :: l => legal p h u (op u) && verify p (advance p h u) l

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
  upper : ∀ a : Family, (a.info p.shape).live < 2 ^ p.size →
    ∀ x, Region.Can M.V D.host a.Has x → x ≤ r

variable {r : ℝ}

lemma Ready.extend (e : Ready M D v r) (u : ℝ) : Ready (M.extend u) D v r :=
  ⟨fun i hi d => (e.site i hi d).extend u, fun i => (e.block i).extend u,
    by rw [Panel.L, delta_extend]; exact e.refund.extend u, e.pos, e.upper⟩

lemma Ready.finish (e : Ready M D v r) {a : Family} {z : Quote}
    (h : Pays M D a z) (g : (a.info p.shape).live < 2 ^ p.size) :
    M.L (z * v.refund) 1 := by
  obtain ⟨x, hx, k⟩ := h
  exact (k.mul e.refund).mono ((mul_inv_le_iff₀ e.pos).mpr (by
    rw [one_mul]; exact e.upper _ g _ hx))

def estimate (b : Book) (v : Prices) (t : History Quote) (u k : ℕ) : ℕ → Quote
  | 0 => 1
  | 1 => v.site (coordinate u) (symbol u)
  | 2 => v.block (coordinate u)
  | 3 => t.get (ref u 0) * t.get (ref u 1)
  | j + 4 => (gate j).price b k fun i => t.get (ref u i)

theorem estimate_ok {h : Families} {t : History Quote} (e : Ready M D v r)
    (g : History.Paired (Pays M D) h t) (u k j : ℕ)
    (l : legal p h u j = true) :
    Pays M D (family p h u j) (estimate b v t u k j) := by
  match j with
  | 0 => exact Pays.unit
  | 1 => exact e.site _ (of_decide_eq_true l) _
  | 2 => exact e.block _
  | 3 => exact (g.get _).cross (g.get _) (of_decide_eq_true l)
  | j + 4 => exact Pays.gate (gate j) _ _ k (fun i => g.get (ref u i)) l

end Shannon.Flower.Wide.Product

/-!
## Instantiating a layout at chosen prices

Each quotient reads a single contact index. A saved result may appear
many times in the calculation. The forward pass records its price.
The backward pass reads the total charge for all its uses, pays it once
and collects the charges on earlier results. At the end all local
columns must balance.
-/

namespace Shannon.Flower.Wide.Product
open Shannon.Flower.Stream

structure Stack where
  history : History Quote
  collect : Bill → Bill
  level : ℕ
  data : List ℕ

def start (data : List ℕ) : Stack := ⟨.nil .idle, fun _ => .zero, 0, data⟩

def step (b : Book) (v : Prices) (s : Stack) (u : ℕ) : Stack :=
  let next := if 5 ≤ op u then s.data.tail else s.data
  let y := estimate b v s.history u (s.data.headD 0) (op u)
  if saved u then
    let collect := fun t : Bill =>
      let n := (t.aux.credit >>> (s.level * width)) % radix
      let r := y.receipt s.level n
      (s.collect (t.add r)).add r
    ⟨s.history.push (y.save s.level), collect, s.level + 1, next⟩
  else ⟨s.history.push y, s.collect, s.level, next⟩

def settle (v : Prices) (n : ℕ) (s : Stack) :=
  let t := (s.history.get 0 * v.refund).pay n
  (t.add (s.collect t)).close

def evaluate (b : Book) (p : Plan) (v : Prices) (n : ℕ) (d : List ℕ) :=
  settle v n (p.program.foldl (step b v) (start d))

variable {b : Book} {p : Plan} {D : Space p.shape} {v : Prices} {r : ℝ}

structure Current (M : Panel b) (D : Space p.shape) (v : Prices) (r : ℝ)
    (h : Families) (s : Stack) : Prop where
  ready : Ready M D v r
  paired : History.Paired (Pays M D) h s.history
  account : ∀ t, (s.collect t).Sound M.delta 0
  level : M.level = s.level

variable {M : Panel b} {h : Families} {s : Stack}

lemma Current.step_ok (e : Current M D v r h s) {u : ℕ} (l : legal p h u (op u) = true) :
    ∃ N : Panel b, N.delta.price = M.delta.price ∧
      Current N D v r (advance p h u) (step b v s u) := by
  let t := s.data.headD 0
  have good := estimate_ok e.ready e.paired u t (op u) l
  unfold step
  dsimp only
  split
  · obtain ⟨w, hw, hb⟩ := good.save
    rw [e.level] at hw hb
    refine ⟨M.extend w, by rw [delta_extend]; rfl, e.ready.extend w,
      (e.paired.map fun _ _ z => z.extend w).push hw, ?_, congrArg Nat.succ e.level⟩
    intro t
    have f (d) : (s.collect d).Sound (M.extend w).delta 0 := by
      rw [delta_extend]
      exact (e.account d).extend w
    exact ((f _).add (hb _)).mono (add_zero _).le
  · exact ⟨M, rfl, e.ready, e.paired.push good, e.account, e.level⟩

lemma Current.run (e : Current M D v r h s) (l : List ℕ) (ok : verify p h l = true)
    (n : ℕ) : (settle v n (l.foldl (step b v) s)).Sound M.delta 0 := by
  have f (y : Wallet) (hy : y.price = M.delta.price) :
      (settle v n (l.foldl (step b v) s)).Sound y 0 := by
    induction l generalizing h s M with
    | nil =>
      have w := e.ready.finish (e.paired.get 0) (of_decide_eq_true ok)
      exact Bill.Sound.close (((w.pay n le_rfl).add (e.account _)).mono (add_zero _).le) _ hy
    | cons u l ih =>
      rw [verify, Bool.and_eq_true] at ok
      obtain ⟨N, hn, g⟩ := e.step_ok ok.1
      exact ih g ok.2 (hy.trans hn.symm)
  exact f _ rfl

theorem evaluate_ok (e : Ready M D v r) (h : M.level = 0) (c : p.check = true)
    (n : ℕ) (d : List ℕ) : (evaluate b p v n d).Sound M.delta 0 :=
  Current.run (s := start d) (h := History.nil .empty)
    ⟨e, History.Paired.nil Pays.empty, fun _ => Bill.sound_zero, h⟩ p.program c n

end Shannon.Flower.Wide.Product

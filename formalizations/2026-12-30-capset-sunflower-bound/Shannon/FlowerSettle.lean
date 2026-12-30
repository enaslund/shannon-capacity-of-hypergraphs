module

public import Shannon.FlowerProgram
public import Shannon.FlowerLedger

@[expose] public section

/-!
# Instantiating a layout at chosen prices

A form or a saved instruction consumes a price entry. It contains
the contact selector in twelve bits, a multiplicity in the next
sixty-four, then the proportions at sums. The amount paid by later
references to each saved result is checked when the row is closed.
-/

namespace Shannon.Flower.Wide.Product
open Shannon.Flower.Stream

structure Stack where
  history : History Quote
  bill : Bill
  level : ℕ
  data : List ℕ

def start (data : List ℕ) : Stack := ⟨.nil .idle,.zero,0,data⟩

def entry (u : ℕ) : Bool := saved u || 5 ≤ op u

def step (b : Book) (v : Prices) (s : Stack) (u : ℕ) : Stack :=
  let h := s.data.headD 0
  let next := if entry u then s.data.tail else s.data
  let y := estimate b v s.history u (h%4096) (op u)
  if saved u then
    let amount := (h >>> 12)%2^64
    let bill := s.bill.add (y.receipt s.level amount (h >>> 76))
    ⟨s.history.push (y.save s.level),bill,s.level+1,next⟩
  else ⟨s.history.push y,s.bill,s.level,next⟩

def settle (v : Prices) (n t : ℕ) (s : Stack) :=
  (s.bill.add ((s.history.get 0 * v.refund).pay n t)).close

def evaluate (b : Book) (p : Plan) (v : Prices) (n t : ℕ) (d : List ℕ) :=
  settle v n t (p.program.foldl (step b v) (start d))

variable {b : Book} {p : Plan} {D : Space p.shape} {v : Prices} {r : ℝ}

structure Current (M : Panel b) (D : Space p.shape) (v : Prices) (r : ℝ)
    (h : Families) (s : Stack) : Prop where
  ready : Ready M D v r
  paired : History.Paired (Pays M D) h s.history
  account : s.bill.Sound M.delta 0
  level : M.level = s.level

variable {M : Panel b} {h : Families} {s : Stack}

lemma Current.step_ok (e : Current M D v r h s) {u : ℕ} (l : legal p h u (op u) = true) :
    ∃ N : Panel b, N.delta.price = M.delta.price ∧
      Current N D v r (advance p h u) (step b v s u) := by
  let t := s.data.headD 0
  have good := estimate_ok e.ready e.paired u (t%4096) (op u) l
  unfold step
  dsimp only
  split
  · obtain ⟨w,hw,hb⟩ := good.save ((t >>> 12)%2^64) (t >>> 76)
    rw [e.level] at hw hb
    refine ⟨M.extend w,by rw [delta_extend]; rfl,e.ready.extend w,
      (e.paired.map fun _ _ z => z.extend w).push hw,?_,congrArg Nat.succ e.level⟩
    have f : s.bill.Sound (M.extend w).delta 0 := by
      rw [delta_extend]
      exact e.account.extend w
    exact (f.add hb).mono (add_zero _).le
  · exact ⟨M,rfl,e.ready,e.paired.push good,e.account,e.level⟩

lemma Current.run (e : Current M D v r h s) (l : List ℕ) (ok : verify p h l = true)
    (n t : ℕ) : (settle v n t (l.foldl (step b v) s)).Sound M.delta 0 := by
  have f (y : Wallet) (hy : y.price = M.delta.price) :
      (settle v n t (l.foldl (step b v) s)).Sound y 0 := by
    induction l generalizing h s M with
    | nil =>
      have w := e.ready.finish (e.paired.get 0) (of_decide_eq_true ok)
      exact Bill.Sound.close ((e.account.add (w.pay n t le_rfl)).mono (add_zero _).le) _ hy
    | cons u l ih =>
      rw [verify,Bool.and_eq_true] at ok
      obtain ⟨N,hn,g⟩ := e.step_ok ok.1
      exact ih g ok.2 (hy.trans hn.symm)
  exact f _ rfl

theorem evaluate_ok (e : Ready M D v r) (h : M.level = 0) (c : p.check = true)
    (n t : ℕ) (d : List ℕ) : (evaluate b p v n t d).Sound M.delta 0 :=
  Current.run (s := start d) (h := History.nil .empty)
    ⟨e,History.Paired.nil Pays.empty,Bill.sound_zero,h⟩ p.program c n t

end Shannon.Flower.Wide.Product

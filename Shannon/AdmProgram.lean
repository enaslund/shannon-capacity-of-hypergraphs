module

public import Shannon.AdmHosts

@[expose] public section

/-!
# Checking a sequence of signed cube substitutions

Every instruction yields a supported form. A reference to a missing
form defaults to the single-arm estimate. Input weights and orientation
are selected independently at each product. Numerical hints influence
the rounding but do not supply any mathematical hypotheses.

Rows 0 to 3 give the binary slope, single arm, endpoint and contact forms.
Rows 4 and 5 propagate through the two cubes, and row 6 uses the square.
A reference 2j uses form j and 2j+1 exchanges its arms. In a product row
the next fields select the free coordinate, the auxiliary and its
orientation, and a final arm swap. The remaining references follow the
internal node numbers of the chosen tree. For the square, the inner
signed node lists 21 before 12, opposite to the order in square_core.

For each block the first line gives the anchors on a 10^12 grid. The
second gives the number of instructions. The remaining lines after these
instructions give a form number, a test point, and its payment.
-/
namespace Shannon.Adm.Program
open Tensor AdmCircuit Shannon.Adm.Cube

abbrev Bank := Array (Tr Term)

def one := lit D
def zero := lit 0
def axis : Tr Term := ⟨zero,one,zero⟩
def basic (x : Hint) : Tr Term := ⟨one,atVar x 0,zero⟩

def choose (a : Tr Term) (i : ℕ) := if i%2 = 1 then a.swap else a
def fetch (b : Bank) (i : ℕ) := b[i]?.getD axis

def squareRow (p m s k : Tr Term) : Tr Term :=
  ⟨add (add (prod p.a k.a) (prod (prod p.b m.a) k.b)) (prod (prod p.c s.a) k.c),
   add (prod (prod p.b m.b) k.b) (prod (prod p.c s.a) k.a),
   add (prod p.b (add (prod m.a k.a) (prod m.c k.c))) (prod (prod p.c s.b) k.b)⟩

def action (x : Hint) (p q : ℕ) (b : Bank) : List ℕ → Tr Term
  | [0] => basic x
  | [1] => axis
  | [2] => onEnd x
  | [3] => onForm x p q
  | name::pos::flip::out::js =>
    let t := if name = 4 then nc else a83
    let k := if flip < 2 then onUnit x else onContact x
    let l := fun j : ℕ =>
      let u := js[j]?.getD 0
      choose (fetch b (u/2)) u
    choose (if name = 6 then squareRow (l 2) (l 0).swap (l 1) k else t.eval pos k l) (flip+out)
  | _ => axis

def bank (x : Hint) (p q : ℕ) (b : Bank) : List (List ℕ) → Bank
  | [] => b
  | r::rs => bank x p q (b.push (action x p q b r)) rs

def test (x : Hint) (b : Bank) : List ℕ → Vec
  | [i,j,w] =>
    let t := fetch b i
    bill (if j=1 then t.a else if j=2 then add t.b t.c else
      dot t (if j=0 then onUnit x else onContact x)) w
  | _ => []

def collect {α : Type} (f : α → Vec) : List α → Vec
  | [] => []
  | a::as => plus (f a) (collect f as)

def block (p q : ℕ) (z : List (List ℕ)) : Vec :=
  match z with
  | x::[m]::rest => collect (test x (bank x p q #[] (rest.take m))) (rest.drop m)
  | _ => []

def parseBlocks (s : String) :=
  (s.splitOn "\n\n").map fun b => (b.splitOn "\n").map fun r =>
    (r.splitOn " ").map fun k => k.toNat?.getD 0

variable {V : Global adm} {y : ℕ → ℝ} {p q : ℕ}

lemma one_ok : Valid (costs y) one 1 := by
  simpa [mass,one,div_self dr.ne'] using literal (x := costs y) D

lemma axis_ok : Supports V y axis :=
  ⟨⟨0,1,0⟩,⟨zero_valid,one_ok,zero_valid⟩,single⟩

lemma choose_ok {a : Tr Term} (ha : Supports V y a) (i : ℕ) :
    Supports V y (choose a i) := by
  unfold choose
  split
  · exact ha.swap
  · exact ha

def Good (V : Global adm) (y : ℕ → ℝ) (b : Bank) :=
  ∀ a ∈ b, Supports V y a

variable {b : Bank}

lemma fetch_ok (hb : Good V y b) (i : ℕ) : Supports V y (fetch b i) := by
  unfold fetch
  by_cases hi : i < b.size
  · rw [Array.getElem?_eq_getElem hi]
    exact hb _ (Array.getElem_mem _)
  · rw [Array.getElem?_eq_none (by omega)]
    exact axis_ok

lemma square_ok (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) {a b c d : Tr Term}
    (ha : Supports V y a) (hb : Supports V y b) (hc : Supports V y c) (hd : Input V y d) :
    Supports V y (squareRow a b c d) := by
  obtain ⟨r,⟨r₁,r₂,r₃⟩,hr⟩ := ha
  obtain ⟨s,⟨s₁,s₂,s₃⟩,hs⟩ := hb
  obtain ⟨m,⟨m₁,m₂,m₃⟩,hm⟩ := hc
  obtain ⟨t,⟨t₁,t₂,t₃⟩,ht⟩ := hd
  have hn := nn hy
  exact ⟨⟨_,_,_⟩,⟨((r₁.prod t₁).add hn ((r₂.prod s₁).prod t₂)).add hn ((r₃.prod m₁).prod t₃),
    ((r₂.prod s₂).prod t₂).add hn ((r₃.prod m₁).prod t₁),
    (r₂.prod ((s₁.prod t₁).add hn (s₃.prod t₃))).add hn ((r₃.prod m₂).prod t₂)⟩,
      square_core V (s := m) hr hs ht r₂.1 r₃.1 (hm.sun m₃.1)⟩

lemma action_ok (h : Data V y p q) (x : Hint) (hb : Good V y b) (r : List ℕ) :
    Supports V y (action x p q b r) := by
  unfold action
  split
  · exact ⟨⟨1,lam V,0⟩,⟨one_ok,h.lambda_ok x,zero_valid⟩,lower_unit V⟩
  · exact axis_ok
  · exact h.end_ok x
  · exact h.form_ok x
  · apply choose_ok
    split
    · apply square_ok h.box (choose_ok (fetch_ok hb _) _) (choose_ok (fetch_ok hb _) _).swap
        (choose_ok (fetch_ok hb _) _)
      split
      · exact h.unit_ok x
      · exact h.contact_ok x
    apply Cube.Tree.propagate
    · split
      · exact h.unit_ok x
      · exact h.contact_ok x
    · intro j
      exact choose_ok (fetch_ok hb _) _
    · exact h.box
    · split
      · exact nc_ok
      · exact a83_ok
  · exact axis_ok

lemma bank_ok (h : Data V y p q) (x : Hint) (hb : Good V y b) (rs : List (List ℕ)) :
    Good V y (bank x p q b rs) := by
  induction rs generalizing b with
  | nil => exact hb
  | cons r rs ih =>
    rw [bank]
    apply ih
    intro a ha
    rcases Array.mem_push.mp ha with ha|rfl
    · exact hb _ ha
    · exact action_ok h x hb r

lemma test_ok (h : Data V y p q) (x : Hint) (hb : Good V y b) (r : List ℕ) :
    0 ≤ cost (costs y) (test x b r) := by
  unfold test
  split
  next i j w =>
    have hi := fetch_ok hb i
    split
    · obtain ⟨t,⟨ha,hb,hc⟩,ht⟩ := hi
      exact payable ha (ht.axis hb.1 hc.1) w
    split
    · obtain ⟨t,⟨ha,hb,hc⟩,ht⟩ := hi
      exact payable (hb.add (nn h.box) hc) (ht.arms ha.1) w
    split
    · exact hi.dot (h.unit_ok x) h.box _
    · exact hi.dot (h.contact_ok x) h.box _
  · exact le_rfl

lemma collect_ok {α : Type} {f : α → Vec} (hf : ∀ a, 0 ≤ cost (costs y) (f a)) (l : List α) :
    0 ≤ cost (costs y) (collect f l) := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [collect,cost_plus]
    exact add_nonneg (hf a) ih

lemma all_ok (h : Data V y p q) (s : String) :
    0 ≤ cost (costs y) (collect (block p q) (parseBlocks s)) := by
  apply collect_ok
  intro z
  unfold block
  split
  · exact collect_ok (test_ok h _ (bank_ok h _ (by simp [Good]) _)) _
  · exact le_rfl

end Shannon.Adm.Program

module

public import Shannon.FlowerAdvance
public import Shannon.FlowerAttach
public import Shannon.FlowerFactors
public import Shannon.History

@[expose] public section

/-!
# Replay of interleaved products

The low four bits of an instruction select a row of `act`. The next
two bits give the moved convention and right-arm flag. Five bits
specify the inserted position. Three 11-bit fields are references
to earlier records, except that instructions 9–11 can use fields as
additional position numbers. In instruction 11 the right-arm bit
switches the root of the odd arm from a shell to a signed split.
From bit 44 upwards the 23-bit fields select supporting forms,
in order from inner to outer gate.

The input integer gives the 10-bit selectors of `FlowerFactors`, with positions
0 and 1 reserved for the distinguished binary tags. Each product
gives the two output references and a selector for its last gate.
The optional terminal gives a contact index for a final binary tag.
-/

namespace Shannon.Flower.Wide
namespace Parity
variable (b : Book) (q : Table)

def act (a : History Record) (f d : Bool) (i x y z : ℕ) (k : ℕ → ℕ) : ℕ → Record
  | 0 => advance b q i (k 0) f d (a.get x) (a.get y)
  | 1 => Rule.apply b q i (k 0) 0 (a.get x) (a.get y) (a.get z) (.signed f d)
  | 2 => Rule.apply b q i (k 0) 0 (a.get x) (a.get y) (a.get z) (.corner f d false)
  | 3 => Rule.apply b q i (k 0) 0 (a.get x) (a.get y) (a.get z) (.corner f d true)
  | 4 => Rule.apply b q i (k 0) (k 1) (a.get x) (a.get y) (a.get z) (.odd f)
  | 5 => Rule.apply b q i (k 0) (k 1) (a.get x) (a.get y) (a.get z) (.folded f d)
  | 6 => Rule.apply b q i (k 0) (k 1) (a.get x) (a.get y) empty (.plain d)
  | 7 => Rule.apply b q i (k 0) (k 1) (a.get x) (a.get y) empty (.special false)
  | 8 => Rule.apply b q i (k 0) (k 1) (a.get x) (a.get y) empty (.special true)
  | 9 => attach b q i x (k 0) (k 1) f d
  | 10 => attachTwo b q i x y (k 0) (k 1) (k 2) (k 3) f d
  | 11 => joint b q i z (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) f d (a.get x) (a.get y)
  | 12 => initial b q i (k 0) d
  | 13 => finishPair b q (k 0) d (a.get x) (a.get y)
  | _ => empty

def step (a : History Record) (u : ℕ) :=
  act b q a (u.testBit 4) (u.testBit 5) ((u >>> 6) % 32)
    ((u >>> 11) % 2048) ((u >>> 22) % 2048) ((u >>> 33) % 2048)
    (word 23 (u >>> 44)) (u%16)

variable {b q} {M : Panel b} {H : World M q} {a : History Record}

lemma act_ok (h : a.Safe (Valid H)) (f d : Bool) (i x y z : ℕ) (k : ℕ → ℕ) (op : ℕ) :
    Valid H (act b q a f d i x y z k op) := by
  unfold Parity.act
  split
  · exact (h.get _).advance (h.get _) _ _ _ _
  · exact (h.get _).apply_rule (h.get _) (h.get _) _ _ _ _
  · exact (h.get _).apply_rule (h.get _) (h.get _) _ _ _ _
  · exact (h.get _).apply_rule (h.get _) (h.get _) _ _ _ _
  · exact (h.get _).apply_rule (h.get _) (h.get _) _ _ _ _
  · exact (h.get _).apply_rule (h.get _) (h.get _) _ _ _ _
  · exact (h.get _).apply_rule (h.get _) Valid.empty _ _ _ _
  · exact (h.get _).apply_rule (h.get _) Valid.empty _ _ _ _
  · exact (h.get _).apply_rule (h.get _) Valid.empty _ _ _ _
  · exact Valid.attach ..
  · exact Valid.attachTwo ..
  · exact (h.get _).joint (h.get _) _ _ _ _ _ _ _ _ _ _
  · exact Valid.initial ..
  · exact (h.get _).finishPair (h.get _) _ _
  · exact Valid.empty

lemma step_ok (h : a.Safe (Valid H)) (u : ℕ) : Valid H (step b q a u) :=
  act_ok h _ _ _ _ _ _ _ _

end Parity

open Parity

structure Relay where
  inputs : ℕ
  terminal : Option ℕ
  left : ℕ
  right : ℕ
  gate : ℕ
  tape : List ℕ

def Relay.price (b : Book) (r : Relay) :=
  let q := table b r.inputs
  let a := r.tape.foldl (fun u c => u.push (step b q u c)) (History.nil empty)
  Record.settle b q r.gate r.terminal (a.get r.left) (a.get r.right)

theorem Panel.relay {b : Book} (M : Panel b) (r : Relay) : M.L (Relay.price b r) 1 := by
  obtain ⟨H⟩ := exists_world M r.inputs
  have h := (History.safe_nil (P := Valid H) Valid.empty).run (step b _) step_ok r.tape
  exact (h.get r.left).settle (h.get r.right) r.gate r.terminal

end Shannon.Flower.Wide

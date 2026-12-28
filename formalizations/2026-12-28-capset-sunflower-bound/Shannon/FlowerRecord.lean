module

public import Shannon.FlowerBinary
public import Shannon.FlowerShell
public import Shannon.FlowerTwice
public import Shannon.FlowerTagged
public import Shannon.FlowerEnding

@[expose] public section

/-!
# Records for the induction on products

One record pays for the center and one indicated arm on a subset
of positions. Incompatible references provide only the trivial lower
bound. The subset masks and arm labels are checked on every use.
-/

namespace Shannon.Flower.Wide.Parity

structure Record where
  mask : ℕ
  label : Mark
  right : Bool
  origin : Quote
  value : Quote

def empty : Record := ⟨0,0,false,.idle,.idle⟩

def Record.arm (r : Record) (m : ℕ) (t : Mark) (d : Bool) :=
  if r.mask = m ∧ r.label = t ∧ r.right = d then r.value else .idle

def unused (m i : ℕ) := m.testBit i = false
def clear (m : ℕ) := unused m 0 ∧ unused m 1

instance (m i) : Decidable (unused m i) := by unfold unused; infer_instance
instance (m) : Decidable (clear m) := by unfold clear; infer_instance

lemma quiet {m : ℕ} (h : clear m) : Quiet (bits m) := ⟨fresh h.1,fresh h.2⟩

def Record.settle (b : Book) (q : Table) (k : ℕ) (tail : Option ℕ) (r s : Record) :=
  close b k tail r.origin (r.arm r.mask r.label false) (s.arm r.mask r.label true) *
    refunds q r.mask.bitIndices

def Valid {b : Book} {M : Panel b} {q : Table} (H : World M q) (r : Record) :=
  H.Center (bits r.mask) r.origin ∧ H.Arm (bits r.mask) r.label r.right r.value

namespace Valid
variable {b : Book} {M : Panel b} {q : Table} {H : World M q} {r s : Record}

lemma empty : Valid H Parity.empty := ⟨Paid.empty,Paid.empty⟩

lemma arm (h : Valid H r) (m : ℕ) (t : Mark) (d : Bool) :
    H.Arm (bits m) t d (r.arm m t d) := by
  unfold Record.arm
  split
  next e =>
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact h.2
  · exact Paid.empty

lemma settle (h : Valid H r) (g : Valid H s) (k : ℕ) (tail : Option ℕ) :
    M.L (Record.settle b q k tail r s) 1 :=
  H.settlement r.mask k tail h.1 (h.arm _ _ false) (g.arm _ _ true)

end Valid
end Shannon.Flower.Wide.Parity

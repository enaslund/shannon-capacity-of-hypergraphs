module

public import Shannon.LogTangent

@[expose] public section

/-!
# Checking the arithmetic of a subtotal

The positive and negative coefficients use the same packed
representation before and after checking an individual batch.
-/

namespace Shannon.Tangent.Subtotal

/-- A format for literal witnesses of a subtotal. The explicit projections
allow the use of `eval%` to suggest a witness. The proof of `check` requires
independent kernel reduction of the comparison with this witness. -/
abbrev BillData := ℕ × ℕ × ℕ × ℕ × ℕ

def asData (u : Bill) : BillData :=
  (u.credit,u.debit,u.terms.pos,u.terms.neg,u.terms.top)

def asBill (p : BillData) : Bill :=
  let (a,b,c,d,e) := p
  ⟨a,b,c,d,e⟩

def agrees (a b : Bill) : Bool :=
  a.credit == b.credit && a.debit == b.debit && a.terms.top == b.terms.top &&
  a.terms.pos == b.terms.pos && a.terms.neg == b.terms.neg

lemma agrees_eq {a b : Bill} (h : agrees a b) : a = b := by
  rcases a with ⟨_,_,⟨_,_,_⟩⟩
  rcases b with ⟨_,_,⟨_,_,_⟩⟩
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

end Shannon.Tangent.Subtotal

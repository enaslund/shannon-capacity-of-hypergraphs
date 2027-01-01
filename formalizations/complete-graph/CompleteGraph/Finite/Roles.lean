module

public import CompleteGraph.Finite.Lists

@[expose] public section

/-!
# Assigning the short, short and long roles to arbitrary slots
-/

noncomputable section
namespace Shannon.Complete.FiniteColumns
open Trial ListPrice Real

variable {n : ℕ} {S : Type} (long : S → Bool)
  (x : Fin n) (u : Fin n → Row) {T : ℝ}

def order (j : ℕ) (l m r : Lane S) : Prop :=
  match j with
  | 0 => Trial.Valid long l m r
  | 1 => Trial.Valid long m l r
  | 2 => Trial.Valid long l r m
  | 3 => Trial.Valid long m r l
  | 4 => Trial.Valid long r l m
  | _ => Trial.Valid long r m l

instance (j : ℕ) (l m r : Lane S) : Decidable (order long j l m r) := by
  unfold order
  split <;> infer_instance

abbrev view (p : Price) (l : Lane S) := lists p (long l.shape) (l.colors x u)

variable {l m r : Lane S} {a b c : ℝ} {p q s : Price}

def assemble (ha : -T ≤ a*log p.val) (hb : -T ≤ b*log q.val)
    (hc : -T ≤ c*log s.val) (h : Trial.Valid long l m r) :
    Fit (view long x u p l).list (view long x u q m).list (view long x u s r).list x a b c T where
  l := l.left long x u (view long x u p l) h.1
  m := m.middle long x u (view long x u q m) h.2.1
  r := r.right long x u (view long x u s r) h.2.2.1
  paid := by
    intro i
    fin_cases i <;>
      simp [Lane.left,Lane.middle,Lane.right,Lane.delta,Lane.component,view,priced,
        p.pos,q.pos,s.pos,ha,hb,hc]
  diag := by
    rw [expand _ _ _ _ _ h]
    apply value_diag
    simpa [Lane.vector,Lane.colors,Lane.head] using h.2.2.2.1
  support := by
    intro i j k
    rw [expand _ _ _ _ _ h]
    apply value_support
    intro y hy
    simpa [Lane.vector,Lane.colors,Lane.other,Lane.head,hy] using h.2.2.2.2 (u y)
  anchor := by
    intro i
    rw [expand _ _ _ _ _ h]
    exact value_anchor

theorem oriented (ha : -T ≤ a*log p.val) (hb : -T ≤ b*log q.val)
    (hc : -T ≤ c*log s.val) {j : ℕ} (h : order long j l m r) :
    Nonempty (Fit (view long x u p l).list (view long x u q m).list
      (view long x u s r).list x a b c T) := by
  rcases j with _|(_|(_|(_|(_|j))))
  · exact ⟨assemble long x u ha hb hc h⟩
  · exact ⟨(assemble long x u hb ha hc (l:=m) (m:=l) (r:=r) h).swap⟩
  · exact ⟨(assemble long x u ha hc hb (l:=l) (m:=r) (r:=m) h).cycle.cycle.swap⟩
  · exact ⟨(assemble long x u hb hc ha (l:=m) (m:=r) (r:=l) h).cycle.cycle⟩
  · exact ⟨(assemble long x u hc ha hb (l:=r) (m:=l) (r:=m) h).cycle⟩
  · exact ⟨(assemble long x u hc hb ha (l:=r) (m:=m) (r:=l) h).swap.cycle.cycle⟩

end Shannon.Complete.FiniteColumns

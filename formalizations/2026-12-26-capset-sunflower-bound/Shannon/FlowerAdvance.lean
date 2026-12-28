module

public import Shannon.FlowerRecord

@[expose] public section

/-! # Instructions adjoining a single position to a computed product -/

namespace Shannon.Flower.Wide.Parity

def advance (b : Book) (q : Table) (i k : ℕ) (f d : Bool) (r s : Record) : Record :=
  if unused r.mask i ∧ (q i).kind = .bin ∧ (shift f (mark i) → clear r.mask) then
    let y := r.arm r.mask 0 (!d)
    let z := s.arm r.mask (mode (before f (mark i))) d
    ⟨r.mask ||| 2^i,mode f,d,r.origin,binary b k f d (mark i) ((q i).value 0) r.origin y z⟩
  else empty

def finishPair (b : Book) (q : Table) (k : ℕ) (d : Bool) (r s : Record) : Record :=
  let i := if d then 1 else 0
  if unused r.mask i ∧ (q i).kind = .bin then
    let y := r.arm r.mask 1 d
    let z := s.arm r.mask (mode d) (!d)
    ⟨r.mask ||| 2^i,2,d,r.origin,pair b k ((q i).value 0) r.origin y z⟩
  else empty

inductive Rule
  | signed (f d : Bool)
  | corner (f d swap : Bool)
  | special (other : Bool)
  | odd (f : Bool)
  | folded (f d : Bool)
  | plain (d : Bool)

namespace Rule

def kind : Rule → Kind
  | .signed .. | .special .. => .tri
  | .corner .. => .corner
  | _ => .shell

def convention : Rule → Bool
  | .signed f _ | .corner f _ _ | .odd f | .folded f _ => f
  | _ => false

def right : Rule → Bool
  | .signed _ d | .corner _ d _ | .folded _ d | .plain d => d
  | .special .. => true
  | .odd .. => false

def value (b : Book) (k l : ℕ) (w : Row) (c y z a : Quote) : Rule → Quote
  | .signed _ d => triple b k d w c y z a
  | .corner _ d swap => quad b k d swap w c y z a
  | .special other => extra b k l other w c y z
  | .odd _ => shellOdd b k l w c y z a
  | .folded _ d => shellFold b k l d w c y z a
  | .plain d => shellPlain b k l d w c y z

def origin (w : Row) (c : Quote) : Rule → Quote
  | .corner .. => w 0*c+w 1*c
  | _ => w 0*c

def apply (b : Book) (q : Table) (i k l : ℕ) (r s u : Record) (p : Rule) : Record :=
  if unused r.mask i ∧ (q i).kind = p.kind then
    let y := r.arm r.mask 0 false
    let z := s.arm r.mask 0 true
    let a := u.arm r.mask (mode p.convention) p.right
    let w := (q i).value
    ⟨r.mask ||| 2^i,mode p.convention,p.right,p.origin w r.origin,
      p.value b k l w r.origin y z a⟩
  else empty

end Rule

namespace Valid
variable {b : Book} {M : Panel b} {q : Table} {H : World M q} {r s u : Record}

lemma advance (h : Valid H r) (g : Valid H s) (i k : ℕ) (f d : Bool) :
    Valid H (advance b q i k f d r s) := by
  unfold Parity.advance
  split
  next e =>
    obtain ⟨hi,hb,he⟩ := e
    have x := fresh hi
    simp only [Valid,bits_add]
    exact ⟨H.stay_center x hb h.1,
      H.binary_arm k x hb rfl (fun a => quiet (he a)) h.1
        (h.arm _ 0 _) (g.arm _ _ _)⟩
  · exact Valid.empty

lemma finishPair (h : Valid H r) (g : Valid H s) (k : ℕ) (d : Bool) :
    Valid H (finishPair b q k d r s) := by
  cases d <;> simp only [Parity.finishPair,↓reduceIte,Bool.false_eq_true] <;> split
  next e =>
    have x := fresh e.1
    simp only [Valid,bits_add]
    exact ⟨H.stay_center x e.2 h.1,
      H.paired_left k x e.2 h.1 (h.arm _ _ _) (g.arm _ _ _)⟩
  · exact Valid.empty
  next e =>
    have x := fresh e.1
    simp only [Valid,bits_add]
    exact ⟨H.stay_center x e.2 h.1,
      H.paired_right k x e.2 h.1 (h.arm _ _ _) (g.arm _ _ _)⟩
  · exact Valid.empty

lemma apply_rule (h : Valid H r) (g : Valid H s) (a : Valid H u)
    (i k l : ℕ) (p : Rule) : Valid H (p.apply b q i k l r s u) := by
  unfold Rule.apply
  split
  next e =>
    obtain ⟨hi,hg⟩ := e
    have x := fresh hi
    have y := h.arm r.mask (mode false) false
    have z := g.arm r.mask (mode false) true
    have w := a.arm r.mask (mode p.convention) p.right
    simp only [Valid,bits_add]
    constructor
    · cases p
      case corner => exact H.corner_center x hg h.1
      all_goals exact H.to_center x (by rw [hg]; rfl) h.1
    · cases p with
      | signed f d => exact H.triple_arm (f := f) k x hg h.1 y z w
      | corner f d swap => exact H.quad_arm (f := f) k swap x hg h.1 y z w
      | special other => exact H.extra_arm k l other x hg h.1 y z
      | odd f => exact H.shellOdd_arm (f := f) k l x hg h.1 y z w
      | folded f d => exact H.shellFold_arm (f := f) k l x hg h.1 y z w
      | plain d => exact H.shellPlain_arm k l d x hg h.1 y z
  · exact Valid.empty

end Valid
end Shannon.Flower.Wide.Parity

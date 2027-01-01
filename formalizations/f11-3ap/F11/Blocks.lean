module

public import F11.Guards
public import F11.Sites

/-!
# Physical blocks

Every line in the witness has direction (-1,1,0). A point is the
same construction with parameter set {0}. The short block returns to
state 17 and tests the first digit of the continuation.
-/

@[expose] public section
namespace Shannon.F11

structure Point where
  x : F
  y : F
  z : F

def Point.ap (p q r : Point) :=
  P11 p.x q.x r.x ∧ P11 p.y q.y r.y ∧ P11 p.z q.z r.z

def Point.write (p : Point) (w : Word) : Word := p.x :: p.y :: p.z :: w

def Point.offset (p : Point) (d : F) : Point := ⟨p.x-d,p.y+d,p.z⟩

inductive Block
  | full (axis : ℕ) (base : Point) (tag : ℕ)
  | short

def firstDigits : List F := [0,1,2,3,4,5,6,7,10]

namespace Block

def tag : Block → ℕ
  | full _ _ i => i
  | short => 188

def dest (b : Block) := state b.tag

def tests : Block → List Point
  | full a p _ => (digits a).map p.offset
  | short => firstDigits.map fun d => ⟨6,2,d⟩

/-- A short block appends a free digit after the entire continuation.
Thus all words at a given depth have the same length. -/
def words (X : ℕ → Language) : Block → Language
  | full a p i => Finset.image₂ (fun d w => (p.offset d).write (scale (coeff i) w))
      (alphabet a) (X (state i))
  | short => Finset.image₂ (fun w d => 6 :: 2 :: (w ++ [d])) (X 17) Finset.univ

def GoodFirst (X : ℕ → Language) := ∀ w ∈ X 17, ∃ d ∈ firstDigits, ∃ v, w = d :: v

abbrev ofSets (X : ℕ → Language) : Family := fun i w => w ∈ X i

lemma view {X : ℕ → Language} (h : GoodFirst X) {b : Block} {w : Word}
    (hw : w ∈ words X b) :
    ∃ p ∈ b.tests, ∃ v, w = p.write v ∧ (b.tag ≠ 188 → Reads (ofSets X) b.tag v) := by
  cases b with
  | full a q i =>
    obtain ⟨d,hd,w',hw',rfl⟩ := Finset.mem_image₂.mp hw
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_toFinset.mp hd,rfl⟩,_,rfl,fun _ => ⟨_,hw',rfl⟩⟩
  | short =>
    obtain ⟨u,hu,d,_,rfl⟩ := Finset.mem_image₂.mp hw
    obtain ⟨x,hx,v,rfl⟩ := h _ hu
    exact ⟨⟨6,2,x⟩,List.mem_map.mpr ⟨x,hx,rfl⟩,v ++ [d],rfl,fun he => (he rfl).elim⟩

lemma length {X : ℕ → Language} {m : ℕ} (hm : ∀ i, ∀ w ∈ X i, w.length = m)
    {b : Block} {w : Word} (hw : w ∈ words X b) : w.length = m+3 := by
  cases b with
  | full =>
    obtain ⟨_,_,_,h,rfl⟩ := Finset.mem_image₂.mp hw
    simp [Point.write,scale,hm _ _ h]
  | short =>
    obtain ⟨_,h,_,_,rfl⟩ := Finset.mem_image₂.mp hw
    simp [hm _ _ h]

end Block

/-- Neither endpoint may be earlier. The right endpoint is strictly later. -/
def Ordered (g : Table) (l : List Block) : Prop :=
  ∀ ⦃b s⦄, b :: s <:+ l → ∀ a ∈ b :: s, ∀ c ∈ s, ∀ x ∈ a.tests, ∀ y ∈ b.tests, ∀ z ∈ c.tests,
    x.ap y z → a.tag ≠ 188 ∧ b.tag ≠ 188 ∧ c.tag ≠ 188 ∧
      g.contains a.tag (mulTag 9 b.tag) c.tag = true

lemma Ordered.safe {g : Table} {l : List Block} {X : ℕ → Language} (o : Ordered g l)
    (h : Holds g (Block.ofSets X)) (h₀ : Block.GoodFirst X) : Safe (Block.words X) l [] := by
  intro b s hs a ha c hc x hx y hy z hz e
  obtain ⟨p,hp,_,rfl,hx'⟩ := Block.view h₀ hx
  obtain ⟨q,hq,_,rfl,hy'⟩ := Block.view h₀ hy
  obtain ⟨r,hr,_,rfl,hz'⟩ := Block.view h₀ hz
  obtain ⟨i,j,k,hg⟩ := o hs a (by simpa using ha) c (by simpa using hc) p hp q hq r hr
    ⟨e.1,e.2.1,e.2.2.1⟩
  exact h.lookup hg (hx' i) ((hy' j).scale_by 9) (hz' k) (from_ap e.2.2.2)

end Shannon.F11

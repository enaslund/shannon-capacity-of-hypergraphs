module

public import Shannon.AdmValRules

@[expose] public section

/-!
# Reusing previously priced parts

Each entry pays for one specified class on a set of positions. Several
entries may use different orders on that set. Reading an incompatible
entry gives the always available lower bound zero.
-/

namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

structure Entry (α : Type) where
  area : Area
  brief : Bool
  tag : ℕ
  value : α

abbrev Table (α : Type) := List (Entry α)

variable {Ω : Graph} {V : Global Ω} {α : Type} {L : α → ℝ → Prop}
  {w : Assignment} {r s : Area} {e : Bool} {i : ℕ}

def Correct (V : Global Ω) (L : α → ℝ → Prop) (w : Assignment) (z : Entry α) :=
  ∃ x, Class V w z.area z.brief z.tag x ∧ L z.value x

def Checked (V : Global Ω) (L : α → ℝ → Prop) (w : Assignment) (a : Table α) :=
  ∀ z ∈ a, Correct V L w z

variable (F : Ops α)

def blank : Entry α := ⟨⟨0,false⟩,false,0,F.zero⟩

def read (z : Entry α) (r : Area) (e : Bool) (i : ℕ) :=
  if z.area = r ∧ z.tag = i ∧ (z.brief = e ∨ e = false ∨ r.mark = false)
  then z.value else F.zero

def head4 (x : ℕ → α) : Fin 4 → α := ![x 0,F.mul F.sixth (x 0),x 2,x 1]
def tail3 (x : ℕ → α) : Sign → α := ![x 0,x 1,x 2]

def ordinary (r s : Area) (e : Bool) (x y : ℕ → α) (i : ℕ) (t : Tree) : Entry α :=
  ⟨r.join s,e,i,t.run F.toPrices (fun j => F.mul (x (j/5)) (y (j%5)))⟩

def special (r s : Area) (x y : ℕ → α) (i : ℕ) (t : Tree) : Entry α :=
  ⟨r.join s,false,i,t.run F.toPrices (mass F.mul (head4 F x) (tail3 y))⟩

namespace Table

variable (a : Table α) (p : ℕ → ℕ)

def get (i : ℕ) := a[i]?.getD (blank F)
def region (j : ℕ) := (get F a (p j)).area

def series (j : ℕ) (e : Bool) (i : ℕ) :=
  read F (get F a (p (j+i))) (region F a p j) e i

def combine (e : Bool) (b : Rule) : Entry α :=
  let r := region F a p 0
  let s := region F a p 5
  let G := F.use fun j => p (10+j)
  if r.Separate s then
    match b with
    | .join i t _ => ordinary G r s e (series F a p 0 e) (series F a p 5 e) i t
    | .carry i t _ =>
      if r.mark then special G r s (series F a p 0 true) (series F a p 5 false) i t
      else blank F
  else blank F

end Table

variable {F : Ops α} {a : Table α} {z : Entry α}

lemma Sound.blank (h : Sound V F L) : Correct V L w (blank F) :=
  ⟨0,Class.zero ..,h.zero⟩

lemma Correct.read (h : Correct V L w z) (g : Sound V F L) (r : Area) (e : Bool) (i : ℕ) :
    ∃ x, Class V w r e i x ∧ L (read F z r e i) x := by
  unfold AdmVal.read
  split
  next ok =>
    obtain ⟨x,k,d⟩ := h
    refine ⟨x,?_,d⟩
    rcases ok with ⟨rfl,rfl,hr⟩
    rcases hr with rfl|rfl|hr
    · exact k
    · cases he : z.brief <;> rw [he] at k
      · exact k
      · exact k.allow
    · exact k.plain hr e
  · exact ⟨0,Class.zero ..,g.zero⟩

def Pays (V : Global Ω) (L : α → ℝ → Prop) (w : Assignment) (r : Area)
    (e : Bool) (v : ℕ → α) :=
  ∀ i, ∃ x, Class V w r e i x ∧ L (v i) x

lemma Sound.ordinary (h : Sound V F L) {x y : ℕ → α} {t : Tree}
    (d : r.Separate s) (hx : Pays V L w r e x) (hy : Pays V L w s e y)
    (g : classCheck i t = true) :
    Correct V L w (ordinary F r s e x y i t) := by
  choose u hu lu using hx
  choose v hv lv using hy
  exact ⟨_,merge d hu hv g,h.tree (fun j => h.mul (lu (j/5)) (lv (j%5))) _⟩

lemma Sound.special (h : Sound V F L) {x y : ℕ → α} {t : Tree}
    (d : r.Separate s) (hr : r.mark = true)
    (hx : Pays V L w r true x) (hy : Pays V L w s false y)
    (g : carryCheck i t = true) :
    Correct V L w (special F r s x y i t) := by
  choose u hu lu using hx
  choose v hv lv using hy
  let f : Fin 4 → ℝ := ![u 0,(1/6)*u 0,u 2,u 1]
  have hf (j) : Carried V w r j (f j) := by
    fin_cases j
    · exact Class.carried (j := 0) (hu 0) hr
    · exact (hu 0).extra hr
    · exact Class.carried (j := 2) (hu 2) hr
    · exact Class.carried (j := 1) (hu 1) hr
  have hk (j) : L (head4 F x j) (f j) := by
    fin_cases j
    · exact lu 0
    · exact h.mul h.sixth (lu 0)
    · exact lu 2
    · exact lu 1
  have hv' (j : Sign) : Class V w s false j.val (tail3 v j) := by
    fin_cases j <;> exact hv _
  have hl (j) : L (tail3 y j) (tail3 v j) := by fin_cases j <;> exact lv _
  refine ⟨_,carry d hr hf hv' g,?_⟩
  exact h.tree (w := mass F.mul (head4 F x) (tail3 y))
    (u := mass (· * ·) f (tail3 v)) (fun j => h.mul (hk _) (hl _)) t

namespace Checked

open Table

variable (h : Checked V L w a) (g : Sound V F L)
include h g

lemma get_ok (i : ℕ) : Correct V L w (get F a i) := by
  unfold Table.get
  cases k : a[i]? with
  | none => exact g.blank
  | some q => exact h q (List.mem_of_getElem? k)

lemma series_ok (p : ℕ → ℕ) (j : ℕ) (e : Bool) :
    Pays V L w (region F a p j) e (series F a p j e) :=
  fun _ => (h.get_ok g _).read g _ _ _

lemma combine_ok (p : ℕ → ℕ) (e : Bool) (b : Rule) :
    Correct V L w (Table.combine F a p e b) := by
  simp only [Table.combine]
  split
  next d =>
    have hg := g.use (fun j => p (10+j))
    cases b with
    | join i t ok => exact hg.ordinary d (h.series_ok g p 0 e) (h.series_ok g p 5 e) ok
    | carry i t ok =>
      simp only
      split
      next hr => exact hg.special d hr (h.series_ok g p 0 true) (h.series_ok g p 5 false) ok
      · exact g.blank
  · exact g.blank

end Checked
end Shannon.AdmVal

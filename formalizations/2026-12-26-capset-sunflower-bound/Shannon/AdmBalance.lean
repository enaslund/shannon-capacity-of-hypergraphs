module

public import Shannon.AdmProgram

@[expose] public section

/-!
# Pricing the two-arm certificate

A test applies a form to a unit point, bounds the sum of its two arm
coefficients, or uses the elementary lower bound on one coordinate
of a contact. The remaining comparison is the negation of the goal.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit
open Tangent (Bill)

def floorAt (s : Book) (i : ℕ) :=
  match s.keys[i]? with
  | none => zero
  | some k => prod (frac (fraction k).1 (fraction k).2) (atInv s.hints (i+3))

def checkAt (s : Book) (t : Table) (i j : ℕ) :=
  if i = 65535 then floorAt s j else
  let p := t.sign i
  if j = 65535 then add p.b p.c else dot p (s.aux j)

def charges (s : Book) (t : Table) : List ℕ → Bill
  | [] => Bill.zero
  | r::l =>
    (Bill.pay (r >>> 32) (checkAt s t (field r 0) (field r 1))).plus (charges s t l)

def balance (s : Book) (c : Catalog) (l u : List ℕ) :=
  (Bill.pay (10^17) (prod (frac (10^14) 192670555070096) (atInv s.hints 2))).plus
    (charges s (run s c .nil l) u)

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family} {t : Table} {w : World}

lemma OK.pay {p : Term} {a : ℝ} (h : OK y p a) (ha : a ≤ 1) (n : ℕ) :
    Bill.Sound y (Bill.pay n p) := by
  by_cases e : p.ref = 0
  · simpa [Bill.pay,e] using (Bill.sound_zero (x := y))
  exact Bill.sound_pay n (h.2 (Nat.pos_of_ne_zero e)) ha

lemma Live.floorAt (h : Live V s y f) (i n : ℕ) :
    Bill.Sound y (Bill.pay n (floorAt s i)) := by
  unfold Partition.floorAt
  split
  · exact zero_ok.pay zero_le_one _
  next r hr =>
    have hm := List.mem_of_getElem? hr
    obtain ⟨e,d⟩ := h.range r hm
    have hp : 0 < (fraction r).2 := by
      have a := of_decide_eq_true (List.mem_filter.mp hm).2
      unfold fraction
      split <;> simp [a.1.1]
    apply ((frac_ok hp).prod (h.slot hr).2).pay
    rw [← div_eq_mul_inv,div_le_one e.1]
    exact d

lemma Live.checkAt (h : Live V s y f) (g : t.Safe V y w) (i j n : ℕ) :
    Bill.Sound y (Bill.pay n (checkAt s t i j)) := by
  obtain ⟨a,⟨p,q,r⟩,e⟩ := g.sign i
  unfold Partition.checkAt
  split
  · exact h.floorAt _ _
  simp only
  split
  · exact (q.add h.box r).pay (e.arms p.1) _
  obtain ⟨b,⟨x,u,v⟩,d⟩ := h.aux j
  exact (((p.prod x).add h.box (q.prod u)).add h.box (r.prod v)).pay
    ((e.closed p.1 q.1 r.1 x.1 u.1 v.1).trans d.2.le) _

lemma Live.charges (h : Live V s y f) (g : t.Safe V y w) (l : List ℕ) :
    Bill.Sound y (charges s t l) := by
  induction l with
  | nil => exact Bill.sound_zero
  | cons r l ih => exact (h.checkAt g _ _ _).plus ih

theorem lower (s : Book) (c : Catalog) (l u : List ℕ)
    (hw : (balance s c l u).wins = true) : 1.92670555070096 < capacity (Ak 2) := by
  obtain ⟨V⟩ := global_exists adm
  obtain ⟨f,hf⟩ := contact_family V
  have h : Live V s (offset s (market V s f)) f := ⟨hf,rfl⟩
  obtain ⟨w,m⟩ := h.world
  have g := h.run m c l (t := .nil) trivial
  by_contra! bad
  have hi : (↑(10^14:ℕ):ℝ) / ↑(192670555070096:ℕ) * (market V s f 2)⁻¹ ≤ 1 := by
    rw [market,inv_inv]
    norm_num at bad ⊢
    linarith
  have he := ((frac_ok (by decide : 0 < 192670555070096)).prod (h.inv 2)).pay hi (10^17)
  exact Bill.Sound.no_win h.box (he.plus (h.charges g u)) hw

end Shannon.Adm.Partition

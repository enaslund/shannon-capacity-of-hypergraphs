module

public import Shannon.AdmProgram

@[expose] public section

/-!
# Paying for all inequalities in the admissible certificate

A test applies a lower form to a unit point, bounds the sum of the two
arm coefficients, or bounds a coordinate from above. Including the
negation of the desired strict bound yields a contradiction when the
total credit exceeds the debit and the worst possible remainder.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit
open Tangent (Bill)

def fourDot (p q : Four Term) :=
  add (dot (head p) (head q)) (prod p.d q.d)

def rateDot (p q : DirectionPair) :=
  add (prod p.alpha q.left) (prod p.beta q.right)

/-- Fields i and j have 16 bits each. The two reserved form indices
select a coordinate bound and a rate comparison. The last point index
selects the arm sum, and four-letter points start at 10000. -/
def checkAt (s : Book) (a : EvenTable) (t : Table) (i j : ℕ) :=
  if i = 65535 then
    if j < s.keys.length + 3 then atVar s.hints j else zero
  else if i = 65534 then rateDot (s.select (j%256)) (s.select (j/256))
  else if j = 65535 then add (t.sign i).b (t.sign i).c
  else if 10000 ≤ j then fourDot (t.four i) (s.four a (j-10000)).1
  else dot (t.sign i) (s.aux j)

def charges (s : Book) (a : EvenTable) (t : Table) : List ℕ → Bill
  | [] => Bill.zero
  | r::l =>
    (Bill.pay (r >>> 32) (checkAt s a t (field r 0) (field r 1))).plus (charges s a t l)

def claim (s : Book) :=
  Bill.pay (10^17) (prod (frac (10^30) 1928068742663274760795450236140) (atInv s.hints 2))

def balance (s : Book) (c : Catalog) (l u : List ℕ) :=
  (claim s).plus (charges s c.contacts (run s c .nil l) u)

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family} {t : Table} {w : World}
  {a : EvenTable} {d : PlusFamily}

lemma OK.pay {p : Term} {x : ℝ} (h : OK y p x) (ha : x ≤ 1) (n : ℕ) :
    Bill.Sound y (Bill.pay n p) := by
  by_cases e : p.ref = 0
  · simpa [Bill.pay,e] using (Bill.sound_zero (x := y))
  exact Bill.sound_pay n (h.2 (Nat.pos_of_ne_zero e)) ha

set_option maxRecDepth 4096 in
lemma Live.checkAt (h : Live V s y f) (l : h.Corners a d) (g : t.Safe V y w) (i j n : ℕ) :
    Bill.Sound y (Bill.pay n (checkAt s a t i j)) := by
  unfold Partition.checkAt
  split
  · split
    next e => exact (h.var j e).pay (h.limits _).2 _
    · exact zero_ok.pay zero_le_one _
  split
  · obtain ⟨_,_,_,_,_,_,hr,hs,_,le⟩ := h.select (j%256)
    obtain ⟨u,v,_,_,hu,hv,_,_,eq,_⟩ := h.select (j/256)
    exact ((hr.prod hu).add h.box (hs.prod hv)).pay ((le _ _ hu.1 hv.1).trans eq.le) _
  obtain ⟨b,⟨p,q,r⟩,e⟩ := g.sign i
  split
  · exact (q.add h.box r).pay (e.arms p.1) _
  split
  · obtain ⟨_,⟨i₀,i₁,i₂,i₃⟩,le⟩ := g.four i
    obtain ⟨_,⟨j₀,j₁,j₂,j₃⟩,_,eq⟩ := (h.even l (j-10000)).1
    exact ((((i₀.prod j₀).add h.box (i₁.prod j₁)).add h.box (i₂.prod j₂)).add
      h.box (i₃.prod j₃)).pay ((le _ _ _ _ j₀.1 j₁.1 j₂.1 j₃.1).trans eq.le) _
  obtain ⟨_,⟨x,u,v⟩,k⟩ := h.aux j
  exact (((p.prod x).add h.box (q.prod u)).add h.box (r.prod v)).pay
    ((e.closed p.1 q.1 r.1 x.1 u.1 v.1).trans k.2.le) _

lemma Live.charges (h : Live V s y f) (e : h.Corners a d) (g : t.Safe V y w) (l : List ℕ) :
    Bill.Sound y (charges s a t l) := by
  induction l with
  | nil => exact Bill.sound_zero
  | cons r l ih => exact (h.checkAt e g _ _ _).plus ih

theorem lower (s : Book) (c : Catalog) (l u : List ℕ)
    (hw : (balance s c l u).wins = true) :
    1.928068742663274760795450236140 < capacity (Ak 2) := by
  obtain ⟨V⟩ := global_exists adm
  obtain ⟨y,f,d,h,e⟩ := joint_live V s c.contacts
  obtain ⟨w,m⟩ := h.world
  have g := h.run e m l (t := .nil) trivial
  by_contra! bad
  have hi : (↑(10^30:ℕ):ℝ) / ↑(1928068742663274760795450236140:ℕ) *
      (market V s f 2)⁻¹ ≤ 1 := by
    rw [market,inv_inv]
    norm_num at bad ⊢
    linarith
  have he := ((frac_ok (by decide : 0 < 1928068742663274760795450236140)).prod
    (h.inv 2)).pay hi (10^17)
  exact Bill.Sound.no_win h.box (he.plus (h.charges e g u)) hw

end Shannon.Adm.Partition

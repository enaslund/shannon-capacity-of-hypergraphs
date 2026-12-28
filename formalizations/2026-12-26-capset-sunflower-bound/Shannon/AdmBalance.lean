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
open Reverse

def fourDot (p q : Four Term) :=
  add (dot (head p) (head q)) (prod p.d q.d)

def rateDot (p q : DirectionPair) :=
  add (prod p.alpha q.left) (prod p.beta q.right)

/-- Fields i and j have 16 bits each. The two reserved form indices
select a coordinate bound and a rate comparison. The last point index
selects the arm sum, and four-letter points start at 10000. -/
def checkAt (s : Book) (a : EvenTable) (t : Table) (i j : ℕ) :=
  if i = 65535 then
    if j < s.size + 3 then atVar s.hints j else zero
  else if i = 65534 then rateDot (s.select (j%256)) (s.select (j/256))
  else if j = 65535 then add (t.sign i).b (t.sign i).c
  else if 10000 ≤ j then fourDot (t.four i) (s.four a (j-10000)).1
  else dot (t.sign i) (s.aux j)

def charges (s : Book) (a : EvenTable) (t : Table) : List ℕ → Ledger
  | [] => Ledger.zero
  | r::l => Price.pay (r >>> 32) (checkAt s a t (field r 0) (field r 1)) (charges s a t l)

def claim (s : Book) :=
  Price.pay (10^17) (prod (frac (10^30) 1929389206059749833994664655182) (atInv s.hints 2))

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family} {t : Table} {w : World}
  {a : EvenTable} {d : PlusFamily}

lemma OK.pay {p : Term} {x : ℝ} (h : OK y p x) (ha : x ≤ 1) (n : ℕ) {b : Ledger} :
    (Price.pay n p b).value y ≤ b.value y := by
  by_cases e : p.ref = 0
  · simp [Price.pay,e]
  exact (h.2 (Nat.pos_of_ne_zero e)).pay ha n b

set_option maxRecDepth 4096 in
lemma Live.checkAt (h : Live V s y f) (l : h.Corners a d) (g : t.Safe V y w) (i j n : ℕ) (b : Ledger) :
    (Price.pay n (checkAt s a t i j) b).value y ≤ b.value y := by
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
    (charges s a t l).value y ≤ 0 := by
  induction l with
  | nil => exact (Ledger.value_zero y).le
  | cons r l ih => exact (h.checkAt e g _ _ _ _).trans ih

lemma Live.claim (h : Live V s y f)
    (bad : capacity (Ak 2) ≤ 1.929389206059749833994664655182) (b : Ledger) :
    (claim s b).value y ≤ b.value y := by
  have hi : (↑(10^30:ℕ):ℝ) / ↑(1929389206059749833994664655182:ℕ) *
      (market V s f 2)⁻¹ ≤ 1 := by
    rw [market,inv_inv]
    norm_num at bad ⊢
    linarith
  exact ((frac_ok (by decide : 0 < 1929389206059749833994664655182)).prod
    (h.inv 2)).pay hi (10^17)

end Shannon.Adm.Partition

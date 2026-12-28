module

public import Shannon.FlowerSupport
public import Shannon.AdmValTransfer

@[expose] public section

/-!
# Signed factors and their costs

An offer consists of three weights and a reciprocal cost. Its certificate
bounds the signed price times this reciprocal. The product rules combine
offers before evaluating the final signed price. Each additional binary
position uses a unit contact, so no reciprocal is needed for that position.
-/

namespace Shannon.Flower.Wide
open Tensor Target

abbrev Gates := ℕ → ℕ
def gates (k : ℕ) (offset : ℕ := 0) : Gates := fun j => word 12 k (offset+j)

structure Offer where
  x : Quote
  y : Quote
  z : Quote
  disc : Quote

namespace Offer

def flip (p : Offer) : Offer := ⟨p.x,p.z,p.y,p.disc⟩
def orient (p : Offer) (i : ℕ) := if i%2 = 0 then p else p.flip

def step (p : Offer) (b : Book) (i : ℕ) (g : Gates) : Offer :=
  let a := b.point (b.tx i)
  let c := b.point (b.ty i)
  ⟨p.x*c,b.sun (g 0) (a*p.z) (a*p.x+c*p.y),b.sun (g 1) (a*p.y) (c*p.z),p.disc⟩

def join (p q : Offer) (b : Book) (i : ℕ) : Offer :=
  ⟨b.sun i (p.x*q.y+p.z*q.x) (p.x*q.x),p.y*q.y,p.z*q.z,p.disc*q.disc⟩

def pair (p q : Offer) (b : Book) (i : ℕ) (g : Gates) : Offer :=
  let a := b.point (b.tx i)
  let c := b.point (b.ty i)
  ⟨b.sun (g 0) (a*p.x*q.x+c*p.x*q.y) (c*p.x*q.x),
   b.sun (g 2) (a*p.z*q.y) (b.sun (g 1) (c*p.y*q.z+a*p.z*q.x) (c*p.z*q.x)),
   b.sun (g 4) (a*p.y*q.y) (a*p.x*q.z+b.sun (g 3) (a*p.y*q.x+c*p.z*q.z) (c*p.y*q.x)),
   p.disc*q.disc⟩

def tri (p : Offer) (b : Book) (i : ℕ) := b.tri i p.x p.y p.z * p.disc
def face (p : Offer) (b : Book) (i : ℕ) := b.sun i p.y p.x * p.disc
def arm (p : Offer) := p.y * p.disc

def direct (p : Offer) (b : Book) (i : ℕ) (g : Gates) :=
  let a := b.point (b.tx i)
  let c := b.point (b.ty i)
  b.sun (g 1) (a*p.y) (b.sun (g 0) (a*p.x+c*p.z) (c*p.x)) * p.disc

def finish (p : Offer) (b : Book) (i : ℕ) (g : Gates) :=
  let a := b.point (b.tx i)
  let c := b.point (b.ty i)
  b.sun (g 1) (b.sun (g 0) (a*p.z) (a*p.x+c*p.y)) (c*p.x) * p.disc

end Offer

namespace Panel

variable {b : Book} (M : Panel b)

structure Uses (p : Offer) (a c d e : ℝ) : Prop where
  x : M.L p.x a
  y : M.L p.y c
  z : M.L p.z d
  disc : M.L p.disc e

def Covers (p : Offer) (u : ℝ) : Prop :=
  ∃ a c d e, M.Uses p a c d e ∧ A M.V a c d * e ≤ u

def Active (p : Offer) : Prop :=
  ∃ a c d e, M.Uses p a c d e ∧ (0 < a ∨ 0 < c ∨ 0 < d) ∧ A M.V a c d * e ≤ 1

variable {M} {p q : Offer} {a c d e u v : ℝ}

lemma Active.covers (h : M.Active p) : M.Covers p 1 := by
  obtain ⟨a,c,d,e,h,_,k⟩ := h
  exact ⟨a,c,d,e,h,k⟩

lemma Uses.flip (h : M.Uses p a c d e) : M.Uses p.flip a d c e :=
  ⟨h.x,h.z,h.y,h.disc⟩

lemma Active.flip (h : M.Active p) : M.Active p.flip := by
  obtain ⟨a,c,d,e,h,t,k⟩ := h
  exact ⟨a,d,c,e,h.flip,t.imp id Or.symm,by rwa [A_swap]⟩

lemma Active.orient (h : M.Active p) (i : ℕ) : M.Active (p.orient i) := by
  unfold Offer.orient
  split
  · exact h
  · exact h.flip

namespace Covers

lemma flip (h : M.Covers p u) : M.Covers p.flip u := by
  obtain ⟨a,c,d,e,h,k⟩ := h
  exact ⟨a,d,c,e,h.flip,by rwa [A_swap]⟩

lemma orient (h : M.Covers p u) (i : ℕ) : M.Covers (p.orient i) u := by
  unfold Offer.orient
  split
  · exact h
  · exact h.flip

lemma step (h : M.Covers p u) (i : ℕ) (g : Gates) :
    M.Covers (p.step b i g) u := by
  obtain ⟨a,c,d,e,h,k⟩ := h
  have x := M.x i
  have y := M.y i
  have l := M.sun (g 0) (x.mul h.z) (M.plus (x.mul h.x) (y.mul h.y))
  have r := M.sun (g 1) (x.mul h.y) (y.mul h.z)
  have ht := AdmVal.Astep M.V h.x.nonneg h.y.nonneg h.z.nonneg x.nonneg y.nonneg
  rw [(M.t i).unit,mul_one] at ht
  exact ⟨_,_,_,_,⟨h.x.mul y,l,r,h.disc⟩,(mul_le_mul_of_nonneg_right ht h.disc.nonneg).trans k⟩

private lemma combine {T : Graph} {V : Global T} {a c d e f g i j u v w : ℝ}
    (h : A V a c d * e ≤ u) (k : A V f g i * j ≤ v)
    (he : 0 ≤ e) (hj : 0 ≤ j) (hw : w ≤ A V a c d * A V f g i) :
    w * (e*j) ≤ u*v := by
  have t : 0 ≤ A V a c d := signed.nonneg V _
  have s : 0 ≤ A V f g i := signed.nonneg V _
  refine (mul_le_mul_of_nonneg_right hw (mul_nonneg he hj)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul h k (mul_nonneg s hj) ((mul_nonneg t he).trans h)

lemma join (h : M.Covers p u) (k : M.Covers q v) (i : ℕ) :
    M.Covers (p.join q b i) (u*v) := by
  obtain ⟨a,c,d,e,h,t⟩ := h
  obtain ⟨f,g,l,m,k,s⟩ := k
  have x := M.sun i (M.plus (h.x.mul k.y) (h.z.mul k.x)) (h.x.mul k.x)
  have w := AdmVal.Mprod M.V h.x.nonneg h.y.nonneg h.z.nonneg k.x.nonneg k.y.nonneg k.z.nonneg
  exact ⟨_,_,_,_,⟨x,h.y.mul k.y,h.z.mul k.z,h.disc.mul k.disc⟩,
    combine t s h.disc.nonneg k.disc.nonneg w⟩

lemma join_unit (h : M.Covers p 1) (k : M.Covers q 1) (i : ℕ) :
    M.Covers (p.join q b i) 1 := by simpa only [one_mul] using h.join k i

lemma pair (h : M.Covers p 1) (k : M.Covers q 1) (i : ℕ) (g : Gates) :
    M.Covers (p.pair q b i g) 1 := by
  obtain ⟨a,c,d,e,h,t⟩ := h
  obtain ⟨f,u,l,m,k,s⟩ := k
  have x := M.x i
  have y := M.y i
  have cx := M.sun (g 0) (M.plus ((x.mul h.x).mul k.x) ((y.mul h.x).mul k.y))
    ((y.mul h.x).mul k.x)
  have cy := M.sun (g 1) (M.plus ((y.mul h.y).mul k.z) ((x.mul h.z).mul k.x))
    ((y.mul h.z).mul k.x)
  have ly := M.sun (g 2) ((x.mul h.z).mul k.y) cy
  have cz := M.sun (g 3) (M.plus ((x.mul h.y).mul k.x) ((y.mul h.z).mul k.z))
    ((y.mul h.y).mul k.x)
  have rz := M.sun (g 4) ((x.mul h.y).mul k.y) (M.plus ((x.mul h.x).mul k.z) cz)
  have w := AdmVal.Lprod M.V h.x.nonneg h.y.nonneg h.z.nonneg k.x.nonneg k.y.nonneg
    k.z.nonneg x.nonneg y.nonneg
  rw [(M.t i).unit,mul_one] at w
  exact ⟨_,_,_,_,⟨cx,ly,rz,h.disc.mul k.disc⟩,
    (combine t s h.disc.nonneg k.disc.nonneg w).trans_eq (one_mul _)⟩

lemma tri (h : M.Covers p u) (i : ℕ) : M.L (p.tri b i) u := by
  obtain ⟨a,c,d,e,h,k⟩ := h
  exact ((M.tri i h.x h.y h.z).mul h.disc).mono k

lemma face (h : M.Covers p u) (i : ℕ) : M.L (p.face b i) u := by
  obtain ⟨a,c,d,e,h,k⟩ := h
  exact (((M.sun i h.y h.x).mono (Panel.face _ _ _ _)).mul h.disc).mono k

lemma arm (h : M.Covers p u) : M.L p.arm u := by
  obtain ⟨a,c,d,e,h,k⟩ := h
  have hc : c ≤ A M.V a c d := signed.lower M.V ![_,_,_] 1
  exact ((h.y.mono hc).mul h.disc).mono k

lemma direct (h : M.Covers p u) (i : ℕ) (g : Gates) : M.L (p.direct b i g) u := by
  obtain ⟨a,c,d,e,h,k⟩ := h
  have x := M.x i
  have y := M.y i
  have r := M.sun (g 0) (M.plus (x.mul h.x) (y.mul h.z)) (y.mul h.x)
  have l := M.sun (g 1) (x.mul h.y) r
  have w := AdmVal.DIRECT M.V h.x.nonneg h.y.nonneg h.z.nonneg x.nonneg y.nonneg
  rw [(M.t i).unit,mul_one] at w
  exact ((l.mono w).mul h.disc).mono k

lemma finish (h : M.Covers p u) (i : ℕ) (g : Gates) : M.L (p.finish b i g) u := by
  obtain ⟨a,c,d,e,h,k⟩ := h
  have x := M.x i
  have y := M.y i
  have r := M.sun (g 0) (x.mul h.z) (M.plus (x.mul h.x) (y.mul h.y))
  have l := M.sun (g 1) r (y.mul h.x)
  have w := AdmVal.END M.V h.x.nonneg h.y.nonneg h.z.nonneg x.nonneg y.nonneg
  rw [(M.t i).unit,mul_one] at w
  exact ((l.mono w).mul h.disc).mono k

end Covers
end Panel
end Shannon.Flower.Wide

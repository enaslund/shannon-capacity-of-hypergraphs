module

public import Shannon.Region

@[expose] public section

/-!
# Repeating a pair of translated supports

Role 0 denotes the center. Roles 1 to 3 are the first arm with three
different sets of exclusions, and 4 to 6 are the opposite arm. The two
components of a translation act on the first two ternary coordinates.
The supports need not be disjoint.

The two arms use opposite orders on a fresh pair of binary positions
whose weights can be chosen independently.
The center is copied at the all-singleton mask. The finite checks below
prove the first-separation rules and propagate the translation conditions.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target Region
open scoped NNReal

abbrev Trit := Fin 3

abbrev Role := Fin 7
abbrev Shift := Trit × Trit

def left (i : Role) : Bool := i < 4

/-- Forbidden total shifts for a reading through two centers. -/
def banned (i : Role) (d : Shift) : Bool :=
  if i == 0 then d == (1,1) else
    ((i == 1 || i == 2) && d == (1,0)) ||
    ((i == 4 || i == 6) && d == (2,0)) ||
    ((i == 1 || i == 3) && d == (0,2)) ||
    ((i == 4 || i == 5) && d == (0,1))

def allow (i j k : Role) (d : Shift) : Bool :=
  if i == 0 && j == 0 then !banned k d
  else if j == 0 && k == 0 then !banned i d
  else if k == 0 && i == 0 then !banned j d
  else if i == 0 then left j == left k || d != 0
  else if j == 0 then left k == left i || d != 0
  else if k == 0 then left i == left j || d != 0
  else true

def host (G : Graph) : Host G.val.Letter :=
  ⟨G.val.H, fun x => G.val.mass x⟩

structure Supports (G : Graph) where
  part : Role → Shift → G.val.Letter → Prop
  test : ∀ {i j k a b c x y z}, part i a x → part j b y → part k c z →
    G.val.H x y z → allow i j k (a+b+c) = true

variable {G : Graph} {V : Global cap}

def Priced (R : Supports G) (V : Global cap) (p : Role → ℝ) :=
  ∀ i a, Has V (host G) (R.part i a) (p i)

namespace Step

abbrev Path := Fin 7

/-- Paths 00, 010, 011, 10, 110, 111, followed by the new center. -/
def mask (i : Role) (x : Path) : Fin 2 × Fin 2 :=
  let m := ![(0,0),(1,0),(0,0),(0,1),(1,1),(0,1),(1,1)] x
  if left i then m else m.swap

def old (i : Role) : Path → Role :=
  if left i then ![1,5,0,6,if i = 2 then 2 else 1,0,0]
  else ![4,2,0,3,if i = 5 then 5 else 4,0,0]

def shift (i : Role) : Path → Shift :=
  if left i then ![0,(0,2),(0,1),(1,0),0,(2,0),0]
  else ![0,(2,0),(1,0),(0,1),0,(0,2),0]

def paths (i : Role) : List Path := if i = 0 then [6] else [0,1,2,3,4,5]

def possible (i j k : Role) (d : Shift) (x y z : Path) : Prop :=
  S2 (mask i x).1 (mask j y).1 (mask k z).1 ∧
  S2 (mask i x).2 (mask j y).2 (mask k z).2 ∧
  allow (old i x) (old j y) (old k z) (d + shift i x + shift j y + shift k z) = true

set_option maxHeartbeats 12000000 in
private theorem preserve : ∀ i j k d, allow i j k d = false →
    ∀ x ∈ paths i, ∀ y ∈ paths j, ∀ z ∈ paths k, ¬ possible i j k d x y z := by
  unfold possible S2
  simp only [Prod.forall]
  decide +kernel

def bitGraph (v u : ℝ) (G : Graph) :=
  Signed.product (Binary.sun v) (Signed.product (Binary.sun u) G)

variable (v u : ℝ) (R : Supports G)

def block (i : Role) (a : Shift) (l : List Path) (x : (bitGraph v u G).val.Letter) : Prop :=
  ∃ t ∈ l, (x.1,x.2.1) = mask i t ∧ R.part (old i t) (a + shift i t) x.2.2

private lemma read {i j k : Role} {a b c : Shift} {l m n : List Path} {x y z}
    (hx : block v u R i a l x) (hy : block v u R j b m y) (hz : block v u R k c n z)
    (h : (bitGraph v u G).val.H x y z) :
    ∃ t ∈ l, ∃ u ∈ m, ∃ w ∈ n, possible i j k (a+b+c) t u w := by
  obtain ⟨t,ht,ex,hx⟩ := hx
  obtain ⟨u,hu,ey,hy⟩ := hy
  obtain ⟨w,hw,ez,hz⟩ := hz
  refine ⟨t,ht,u,hu,w,hw,?_⟩
  unfold possible
  rw [← ex,← ey,← ez,show a+b+c+shift i t+shift j u+shift k w =
    a+shift i t+(b+shift j u)+(c+shift k w) by abel]
  exact ⟨h.1,h.2.1,R.test hx hy hz h.2.2⟩

def extend : Supports (bitGraph v u G) where
  part i a := block v u R i a (paths i)
  test := by
    intro i j k a b c x y z hx hy hz h
    obtain ⟨t,ht,u,hu,w,hw,he⟩ := read v u R hx hy hz h
    by_contra! bad
    exact preserve i j k _ (by simpa using bad) t ht u hu w hw he

def Fits (s : Bool) (l r : List Path) : Prop :=
  ∀ i : Role, i ≠ 0 → ∀ a b c : Fin 2,
    ∀ x ∈ ![l,r] a, ∀ y ∈ ![l,r] b, ∀ z ∈ ![l,r] c,
      possible i i i 0 x y z → split s a b c

private lemma join {s : Bool} {i : Role} {a : Shift} {l r : List Path} {p q : ℝ}
    (hi : i ≠ 0) (hf : Fits s l r)
    (A : Has V (host (bitGraph v u G)) (block v u R i a l) p)
    (B : Has V (host (bitGraph v u G)) (block v u R i a r) q) :
    Has V (host (bitGraph v u G)) (block v u R i a (l ++ r)) (gate V s p q) := by
  apply Region.pair A B
  · rintro x ⟨t,ht,h⟩
    exact ⟨t,List.mem_append_left _ ht,h⟩
  · rintro x ⟨t,ht,h⟩
    exact ⟨t,List.mem_append_right _ ht,h⟩
  · have adjust (j : Fin 2) (x) :
        ![block v u R i a l,block v u R i a r] j x → block v u R i a (![l,r] j) x := by
      fin_cases j <;> exact id
    intro j k m x y z hx hy hz h
    obtain ⟨t,ht,u,hu,w,hw,he⟩ := read v u R (adjust j x hx) (adjust k y hy) (adjust m z hz) h
    rw [(show ∀ j : Shift, j+j+j=0 by simp only [Prod.forall]; decide) a] at he
    exact hf i hi j k m t ht u hu w hw he

private def cost (v u : ℝ) (m : Fin 2 × Fin 2) :=
  (if m.1 = 0 then v else 1) * (if m.2 = 0 then u else 1)

private lemma leaf (hv : 0 < v) (hu : 0 < u) {p} (hp : Priced R V p) (i : Role) (a : Shift) (t : Path) :
    Has V (host (bitGraph v u G)) (block v u R i a [t]) (cost v u (mask i t) * p (old i t)) := by
  have hc : 0 < cost v u (mask i t) := by unfold cost; split_ifs <;> positivity
  apply (hp (old i t) (a+shift i t)).scaled hc
    (fun x => ((mask i t).1,(mask i t).2,x))
  · exact fun _ hx => ⟨t,by simp,rfl,hx⟩
  · exact fun _ _ _ _ _ _ h => h.2.2
  · intro x _
    change (((Binary.sun v).val.mass _ * ((Binary.sun u).val.mass _ *
      G.val.mass x) : ℝ≥0) : ℝ) = cost v u (mask i t) * (G.val.mass x : ℝ)
    rw [NNReal.coe_mul,NNReal.coe_mul]
    simp only [Binary.sun,Weighted.sun,cost]
    split_ifs <;> simp [Real.coe_toNNReal _ hv.le,Real.coe_toNNReal _ hu.le,mul_assoc]

def arm (V : Global cap) (x y d a b c e : ℝ) :=
  S V (y*S V (x*a) (b+x*d)) (S V (x*c) (e+x*d))

def price (V : Global cap) (v u : ℝ) (p : Role → ℝ) (i : Role) :=
  if i = 0 then p 0 else
    arm V (if left i then v else u) (if left i then u else v) (p 0)
      (p (old i 0)) (p (old i 1)) (p (old i 3)) (p (old i 4))

private lemma factor {x y : ℝ} (hy : 0 ≤ y) (a b d : ℝ) :
    y*S V (x*a) (b+x*d) = S V (y*x*a) (y*b+y*x*d) := by
  rw [S,S,← ordered.scale V _ hy]
  congr 1
  funext j
  fin_cases j <;> simp <;> ring

set_option maxHeartbeats 2300000 in
theorem prices (hv : 0 < v) (hu : 0 < u) {p} (hp : Priced R V p) :
    Priced (extend v u R) V (price V v u p) := by
  intro i a
  by_cases hi : i = 0
  · subst i
    simpa [price,extend,paths,cost,mask,old,left] using leaf v u R hv hu hp 0 a 6
  let x := if left i then v else u
  let y := if left i then u else v
  have hy : 0 < y := by unfold y; split <;> assumption
  have e : ∀ t, cost v u (mask i t) = ![y*x,y,y*x,x,1,x,1] t := by
    intro t
    unfold x y mask cost
    by_cases h : left i <;> fin_cases t <;> simp [h,mul_comm]
  have L (t) := leaf v u R hv hu hp i a t
  simp only [e] at L
  have one := L 4
  change Has _ _ _ (1*p (old i 4)) at one
  rw [one_mul] at one
  have h₁ := join v u R (s := false) hi (by unfold Fits possible split S2; decide +kernel) (L 1) (L 2)
  have h₂ := join v u R (s := false) hi (by unfold Fits possible split S2; decide +kernel) one (L 5)
  have h₃ := join v u R (s := true) hi (by unfold Fits possible split S2; decide +kernel) (L 0) h₁
  have h₄ := join v u R (s := true) hi (by unfold Fits possible split S2; decide +kernel) (L 3) h₂
  have h := join v u R (s := true) hi (by unfold Fits possible split S2; decide +kernel) h₃ h₄
  have e₂ : old i 2 = 0 := (show ∀ j, old j 2 = 0 by decide) i
  have e₅ : old i 5 = 0 := (show ∀ j, old j 5 = 0 by decide) i
  rw [e₂,e₅] at h
  rw [e₂] at h₁
  rw [e₅] at h₂
  have pos₂ : 0 < p (old i 4) + x*p 0 := h₂.pos
  have pos₁ : 0 < y*p (old i 1) + y*x*p 0 := h₁.pos
  have pos₄ : 0 < S V (x*p (old i 3)) (p (old i 4) + x*p 0) :=
    pos₂.trans_le (ordered.lower V ![_,_] 1)
  rw [price,ite_eq_right hi,arm,factor hy.le,ordered_value V _ _ pos₄,ordered_value V _ _ pos₁,
    ordered_value V _ _ pos₂]
  simp only [extend,paths,ite_eq_right hi]
  exact h

end Step
end Shannon.Axial

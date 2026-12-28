module

public import Shannon.AdmJoint
public import Shannon.AdmEuler
public import Shannon.AdmLinear

@[expose] public section

/-!
# One Euler step with a joint class

The state consists of the three prices of the growing block and the price
of the joint even class. The fixed block contributes the coefficients of
the fourth equation. A rotated step uses the two inner signed estimates
of the rotated partition. An ordinary step uses an edge estimate twice.
-/

namespace Shannon.Adm.Partition

open Tensor Region AdmEvolution

structure JointData (τ : Type) where
  u : τ
  v : τ
  α : τ
  β : τ
  η : τ
  θ : τ
  k : Tr τ
  H : Four τ
  B : Tr τ
  C : Tr τ
  P : Tr τ
  O : Tr τ

namespace JointData
section

variable {τ : Type} [Add τ] [Mul τ] [Zero τ]

def three (f : Tr τ) (a b c : τ) := f.a*a + f.b*b + f.c*c

def odd (p x y : Tr τ) :=
  three p (x.a*y.c+x.c*y.a) (x.b*y.c) (x.c*y.b)

def seed (d : JointData τ) (x y : Tr τ) : Four τ :=
  ⟨x.a,x.b,x.c,d.H.a*(x.b*y.a)+d.H.b*(x.a*y.b)+d.H.c*(x.b*y.b)+d.H.d*(x.c*y.c)⟩

def speed (d : JointData τ) (turn : Bool) (y : Tr τ) (x : Four τ) : Four τ :=
  if turn then
    ⟨0,x.a*d.u+d.α*(x.b*d.v)+d.β*(x.c*d.u),
      three d.k (x.a*d.v) (x.c*d.v) (x.b*d.u),
      (x.a*y.a)*d.u +
        d.η*(three d.B (x.c*y.a) (x.c*y.b) (x.b*y.c)*d.u) +
        d.θ*(three d.C (x.a*y.c+x.b*y.a) (x.b*y.b) (x.c*y.c)*d.v)⟩
  else
    ⟨0,three d.k (x.a*d.u) (x.b*d.u) (x.c*d.v),
      x.a*d.v+d.α*(x.c*d.u)+d.β*(x.b*d.v),
      three d.k ((x.a*y.a)*d.u) (x.d*d.u) (odd d.B (head x) y*d.v)⟩

def finish (d : JointData τ) (y : Tr τ) (x : Four τ) :=
  three d.O (x.a*y.a) x.d (odd d.P (head x) y)

def advance (x : Four τ) (h : τ) (w : Four τ) : Four τ :=
  ⟨x.a+h*w.a,x.b+h*w.b,x.c+h*w.c,x.d+h*w.d⟩

end

noncomputable section

structure Valid (V : Global adm) (d : JointData ℝ) : Prop where
  hu : 0 ≤ d.u
  hv : 0 ≤ d.v
  ha : 0 ≤ d.α
  hb : 0 ≤ d.β
  he : 0 ≤ d.η
  ht : 0 ≤ d.θ
  nk : N3 d.k
  nH : N4 d.H
  nB : N3 d.B
  nC : N3 d.C
  nP : N3 d.P
  nO : N3 d.O
  ctrl : direction V ![d.u,d.v] = 1
  left : Rate V d.α d.β
  right : Rate V d.η d.θ
  edge : Through V d.k
  minor : Minor V d.H
  lB : Lower V d.B
  lC : Lower V d.C
  lP : Lower V d.P
  lO : Lower V d.O

variable {V : Global adm} {d : JointData ℝ} {t : Bool} {x : Four ℝ}
  {p w y : Tr ℝ} {h : ℝ} {α β : Type} {D : Host α} {E : Host β}
  {π : α → Sign} {ρ : β → Sign}

def Valid.driver (g : Valid V d) : Driver V :=
  ⟨d.u,d.v,d.α,d.β,g.hu,g.hv,g.ha,g.hb,d.k,g.nk.1,g.nk.2.1,g.nk.2.2,
    g.edge,g.ctrl,g.left⟩

lemma three_nonneg (hp : N3 p) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ three p a b c := by
  obtain ⟨_,_,_⟩ := hp
  unfold three
  positivity

lemma odd_nonneg (hp : N3 p) (hw : N3 w) (hy : N3 y) : 0 ≤ odd p w y := by
  obtain ⟨_,_,_⟩ := hw
  obtain ⟨_,_,_⟩ := hy
  exact three_nonneg hp (by positivity) (by positivity) (by positivity)

lemma odd_le (hp : N3 p) (lp : Lower V p) (hw : N3 w) (hy : N3 y) :
    odd p w y ≤ oddCost V w y := by
  obtain ⟨_,_,_⟩ := hw
  obtain ⟨_,_,_⟩ := hy
  exact lp.closed hp.1 hp.2.1 hp.2.2 (by positivity) (by positivity) (by positivity)

lemma Valid.seed_nn (g : Valid V d) (hw : N3 w) (hy : N3 y) : N4 (d.seed w y) := by
  obtain ⟨a,b,c⟩ := hw
  obtain ⟨_,_,_⟩ := hy
  obtain ⟨_,_,_,_⟩ := g.nH
  exact ⟨a,b,c,by dsimp [seed]; positivity⟩

lemma Valid.seed_joint (g : Valid V d) (hw : N3 w) (hy : N3 y)
    (r : Block V D π w) (s : Block V E ρ y) : Joint V D E π ρ (d.seed w y).d := by
  refine (r.joint s).le (g.seed_nn hw hy).2.2.2 ?_
  obtain ⟨_,_,_⟩ := hw
  obtain ⟨_,_,_⟩ := hy
  exact g.minor _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)

lemma Valid.finish_nn (g : Valid V d) (hx : N4 x) (hy : N3 y) : 0 ≤ d.finish y x :=
  three_nonneg g.nO (mul_nonneg hx.1 hy.1) hx.2.2.2 (odd_nonneg g.nP hx.head hy)

lemma Valid.finish_le (g : Valid V d) (hx : N4 x) (hy : N3 y)
    (r : Block V D π (head x)) (s : Block V E ρ y) (j : Joint V D E π ρ x.d)
    {b c : ℝ} (hd : Costs V D b) (he : Costs V E c) : d.finish y x ≤ b*c :=
  (g.lO.closed g.nO.1 g.nO.2.1 g.nO.2.2 (mul_nonneg hx.1 hy.1) hx.2.2.2
    (odd_nonneg g.nP hx.head hy)).trans
      ((j.block r s (odd_nonneg g.nP hx.head hy) (odd_le g.nP g.lP hx.head hy)).bound (hd.cross he))

lemma Valid.speed_nn (g : Valid V d) (t : Bool) (hx : N4 x) (hy : N3 y) :
    N4 (d.speed t y x) := by
  have hu := g.hu
  have hv := g.hv
  have ha := g.ha
  have hb := g.hb
  have he := g.he
  have ht := g.ht
  have ho := odd_nonneg g.nB hx.head hy
  obtain ⟨_,_,_,_⟩ := hx
  obtain ⟨_,_,_⟩ := hy
  cases t <;> simp only [N4,speed,Bool.false_eq_true,ite_false,ite_true]
  · exact ⟨le_rfl,three_nonneg g.nk (by positivity) (by positivity) (by positivity),
      by positivity,three_nonneg g.nk (by positivity) (by positivity) (by positivity)⟩
  · have h₁ : 0 ≤ three d.B (x.c*y.a) (x.c*y.b) (x.b*y.c) :=
      three_nonneg g.nB (by positivity) (by positivity) (by positivity)
    have h₂ : 0 ≤ three d.C (x.a*y.c+x.b*y.a) (x.b*y.b) (x.c*y.c) :=
      three_nonneg g.nC (by positivity) (by positivity) (by positivity)
    exact ⟨le_rfl,by positivity,three_nonneg g.nk (by positivity) (by positivity)
      (by positivity),by positivity⟩

def step (d : JointData ℝ) (t : Bool) (y : Tr ℝ) (x : Four ℝ) (h : ℝ) :=
  advance x h (d.speed t y x)

lemma Valid.step_nn (g : Valid V d) (t : Bool) (hx : N4 x) (hy : N3 y) (hh : 0 ≤ h) :
    N4 (d.step t y x h) := by
  obtain ⟨_,_,_,_⟩ := g.speed_nn t hx hy
  obtain ⟨_,_,_,_⟩ := hx
  dsimp [N4,step,advance]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

def unitStep (d : JointData ℝ) (h : ℝ) : Tr ℝ := ⟨1,h*d.u,h*d.v⟩

lemma Valid.unit_nonneg (g : Valid V d) (hh : 0 ≤ h) : N3 (d.unitStep h) :=
  ⟨zero_le_one,mul_nonneg hh g.hu,mul_nonneg hh g.hv⟩

lemma Valid.compose (g : Valid V d) (hx : N4 x) (hy : N3 y) (hh : 0 ≤ h)
    (r : Block V D π (head x)) (s : Block V E ρ y) (j : Joint V D E π ρ x.d) :
    let F := ground Target.signed (vec (d.unitStep h))
    Block V (cross D F) (jointColour π id) (head (d.step false y x h)) ∧
    Joint V (cross D F) E (jointColour π id) ρ (d.step false y x h).d := by
  have k := block_ground V (g.unit_nonneg hh).vec
  have hn := g.step_nn false hx hy hh
  have ho := odd_nonneg g.nB hx.head hy
  have a := j.block r s ho (odd_le g.nB g.lB hx.head hy)
  have hu := g.hu
  have hv := g.hv
  obtain ⟨_,_,_,_⟩ := hx
  have hd := hy.1
  have e : (d.step false y x h).b ≤ K V (x.b*1) (x.a*(h*d.u)) (x.b*(h*d.u)) (x.c*(h*d.v)) := by
    refine le_trans ?_ (g.edge _ _ _ _ (by positivity) (by positivity)
      (by positivity) (by positivity))
    simp [step,advance,speed,three]
    exact le_of_eq (by ring)
  have u := (r.joint k).le hn.2.1 e
  have w : (d.step false y x h).c ≤ oddCost V (head x) (d.unitStep h) := by
    change _ ≤ A V (x.a*(h*d.v)+x.c*1) (x.b*(h*d.v)) (x.c*(h*d.u))
    rw [A_swap]
    refine le_trans ?_ (g.left.add (by positivity) (by positivity) (by positivity))
    simp [step,advance,speed]
    exact le_of_eq (by ring)
  constructor
  · simpa [head,step,advance,speed,unitStep] using u.block r k hn.2.2.1 w
  · apply ((a.joint k).commute).le hn.2.2.2
    change _ ≤ K V (x.d*1) (x.a*y.a*(h*d.u)) (x.d*(h*d.u)) (odd d.B (head x) y*(h*d.v))
    refine le_trans ?_ (g.edge _ _ _ _ (by positivity) (by positivity)
      (by positivity) (by positivity))
    simp [step,advance,speed,three]
    exact le_of_eq (by ring)

lemma Valid.turn_le (g : Valid V d) (hx : N4 x) (hy : N3 y) (hh : 0 ≤ h) :
    (d.step true y x h).d ≤ turnCost V (head x) y (d.unitStep h) x.d := by
  have hu := g.hu
  have hv := g.hv
  obtain ⟨_,_,_,_⟩ := hx
  obtain ⟨_,_,_⟩ := hy
  have lb : (three d.B (x.c*y.a) (x.c*y.b) (x.b*y.c)*d.u)*h ≤
      A V (x.c*y.a*(h*d.u)) (x.c*y.b*(h*d.u)) (x.b*y.c*(h*d.u)) := by
    refine le_trans ?_ (g.lB.closed g.nB.1 g.nB.2.1 g.nB.2.2
      (by positivity) (by positivity) (by positivity))
    exact le_of_eq (by unfold three; ring)
  have lc : (three d.C (x.a*y.c+x.b*y.a) (x.b*y.b) (x.c*y.c)*d.v)*h ≤
      A V (x.a*y.c*(h*d.v) + x.b*y.a*(h*d.v)) (x.b*y.b*(h*d.v)) (x.c*y.c*(h*d.v)) := by
    refine le_trans ?_ (g.lC.closed g.nC.1 g.nC.2.1 g.nC.2.2
      (by positivity) (by positivity) (by positivity))
    exact le_of_eq (by unfold three; ring)
  simp only [turnCost,head,unitStep]
  refine le_trans ?_ (g.right.add (by positivity)
    (Target.signed.nonneg V _) (Target.signed.nonneg V _))
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left lb g.he)
    (mul_le_mul_of_nonneg_left lc g.ht)))
  simp [step,advance,speed]
  exact le_of_eq (by ring)

lemma Valid.rotate (g : Valid V d) (hx : N4 x) (hy : N3 y) (hh : 0 ≤ h)
    (r : Block V D π (head x)) (s : Block V E ρ y) (j : Joint V D E π ρ x.d) :
    let F := ground Target.signed (vec (d.unitStep h))
    Block V (cross D F) (nextColour π id) (head (d.step true y x h)) ∧
    Joint V (cross D F) E (nextColour π id) ρ (d.step true y x h).d := by
  have k := block_ground V (g.unit_nonneg hh).vec
  have hn := g.step_nn true hx hy hh
  have a := r.rotate k
  refine ⟨⟨a.rel,fun i => Can.le (a.cover i) (hn.head.vec i) ?_⟩,
    (j.turn r s k).le hn.2.2.2 (g.turn_le hx hy hh)⟩
  have hu := g.hu
  have hv := g.hv
  obtain ⟨_,_,_,_⟩ := hx
  fin_cases i
  · simp [vec,head,step,advance,speed,rotated,unitStep]
  · change _ ≤ A V (x.b*1+x.a*(h*d.u)) (x.b*(h*d.v)) (x.c*(h*d.u))
    refine le_trans ?_ (g.left.add (by positivity) (by positivity) (by positivity))
    simp [vec,head,step,advance,speed]
    exact le_of_eq (by ring)
  · change _ ≤ K V (x.c*1) (x.a*(h*d.v)) (x.c*(h*d.v)) (x.b*(h*d.u))
    refine le_trans ?_ (g.edge _ _ _ _ (by positivity) (by positivity)
      (by positivity) (by positivity))
    simp [vec,head,step,advance,speed,three]
    exact le_of_eq (by ring)

end
end JointData
end Shannon.Adm.Partition

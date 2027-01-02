module

public import Shannon.Angle

@[expose] public section

/-!
# Ordered planes with two lifts

A digit records the first angle q and the sheared second angle s.
Its second comparison uses z. In a high column the two lifts have
the same z but differ by one in s. The lemma `avoid` handles both
a high endpoint in a progression and a high summand in a zero sum.
-/

namespace Shannon
noncomputable section
open Set

abbrev Pair := UnitAddCircle × UnitAddCircle

structure Shape where
  a : ℝ
  b : ℝ
  L : ℝ
  ha : 0 < a
  ha' : a ≤ 1
  hb : 1 ≤ b
  hL : 0 < L
  hL' : L < 1

namespace Shape

variable (p : Shape)

def A := (p.L - 2/3) / p.b
def top := 1 + 1/(3*p.b)
def start (y : ℝ) := min p.A (y-1)
def width (q : ℝ) := 2/3 + p.b*q
def ht (q : ℝ) := 2/3 + 2*p.b - 2*p.b*q
def M := 2*p.b-p.a
def ell (h : ℝ) := max 0 (h-p.a)
def U (h : ℝ) := min h (1+p.ell h/2)

structure Digit where
  q : ℝ
  s : ℝ
  z : ℝ

def point (d : Digit) : Pair := (angle d.q, angle (d.s-p.a*d.q/2))

def Lift (h s z : ℝ) : Prop :=
  0 < z ∧ z < p.U h ∧
  ((p.ell h < z ∧ 2*s = z-h+p.a) ∨ (z < p.M ∧ 2*s = z+2-h+p.a))

def Low (y : ℝ) (d : Digit) : Prop :=
  d.q ∈ Ioo (p.start y) (p.start y+1) ∧ 0 < d.s ∧ d.s < 1 ∧
  d.s < p.width d.q ∧ d.z = d.s

def High (y : ℝ) (d : Digit) : Prop :=
  d.q ∈ Ioo (p.A+1) (min y p.top) ∧ p.Lift (p.ht d.q) d.s d.z

def ok (y : ℝ) (d : Digit) := p.Low y d ∨ p.High y d

def region (y : ℝ) : Set Pair := {x | ∃ d, p.ok y d ∧ p.point d = x}

theorem bpos : 0 < p.b := zero_lt_one.trans_le p.hb

theorem base : p.b*p.A = p.L - 2/3 := by unfold A; field_simp [p.bpos.ne']

theorem endpt : p.b*p.top = p.b + 1/3 := by unfold top; field_simp [p.bpos.ne']

variable {p} {h s u x y z : ℝ} {i j k : Digit}

lemma Lift.bounds (a : p.Lift h s z) : 0 < z ∧ z < h ∧ z < 1+p.ell h/2 :=
  ⟨a.1,lt_min_iff.mp a.2.1⟩

lemma Lift.signed (a : p.Lift h s z) : angle (2*s) = angle (z-h+p.a) := by
  rcases a.2.2 with ⟨_,he⟩ | ⟨_,he⟩
  · rw [he]
  · rw [he, show z+2-h+p.a = z-h+p.a+2 by ring, map_add,angle_two,add_zero]

lemma High.bounds (a : p.High y i) :
    p.A+1 < i.q ∧ i.q < y ∧ i.q < p.top ∧ p.ht i.q < 2 ∧ 0 < p.ht i.q := by
  have hq := a.1.1
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp a.1.2
  refine ⟨hq,h₁,h₂,?_,a.2.1.trans a.2.bounds.2.1⟩
  unfold ht
  nlinarith [p.base, p.hL, mul_lt_mul_of_pos_left hq p.bpos]

lemma Low.bounds (a : p.Low y i) :
    p.start y < i.q ∧ i.q < p.A+1 ∧ i.q < y ∧ 0 < i.s ∧ i.s < 1 ∧
    i.s < p.width i.q ∧ i.z = i.s := by
  have h := a.1.2
  unfold start at h
  exact ⟨a.1.1,by linarith [min_le_left p.A (y-1)],by linarith [min_le_right p.A (y-1)],a.2⟩

lemma ok.bounds (a : p.ok y i) :
    p.start y < i.q ∧ i.q < p.start y + 2 ∧ i.q < y ∧
    -(2/3) < p.b*i.q ∧ p.b*i.q < p.b + 1/3 := by
  rcases a with lo | hi
  · have h := lo.2.2.2.1
    unfold width at h
    refine ⟨lo.1.1, by linarith [lo.1.2], lo.bounds.2.2.1, by linarith [lo.2.1], ?_⟩
    nlinarith [mul_lt_mul_of_pos_left lo.bounds.2.1 p.bpos, p.base,p.hL']
  obtain ⟨h₁,h₂,h₃,-,-⟩ := hi.bounds
  have he : p.start y = p.A := min_eq_left (by linarith)
  rw [he]
  have hq : p.b*i.q < p.b + 1/3 := (mul_lt_mul_of_pos_left h₃ p.bpos).trans_eq p.endpt
  refine ⟨by linarith,?_,h₂,?_,hq⟩
  · apply lt_of_mul_lt_mul_left _ p.bpos.le
    nlinarith [p.hb,p.hL,p.base]
  · nlinarith [mul_lt_mul_of_pos_left h₁ p.bpos,p.hL,p.hb,p.base]

lemma lift_order {a b c : ℝ} (ha : p.Lift h a x) (hb : p.Lift h b y)
    (hc : p.Lift h c z) (hh : h < 2)
    (eq : angle (2*b-a-c) = 0) : 2*y ≤ x+z := by
  have he : angle (2*y-x-z) = 0 := by
    rw [show 2*y-x-z = ((y-h+p.a)+(y-h+p.a))-(x-h+p.a)-(z-h+p.a) by ring,
      map_sub,map_sub,map_add,← hb.signed,← ha.signed,← hc.signed,
      ← map_add,← map_sub,← map_sub,show 2*b+2*b-2*a-2*c = (2*b-a-c)+(2*b-a-c) by ring,
      map_add,eq,add_zero]
  by_cases hs : 2*y-x-z ≤ 0
  · linarith
  have hw := angle_wrap (lt_of_not_ge hs) (by linarith [ha.1,hc.1,hb.bounds.2.1]) he
  have hx : x ≤ p.ell h := by linarith [hb.bounds.2.2,hc.1]
  have ht : z ≤ p.ell h := by linarith [hb.bounds.2.2,ha.1]
  have ha' := (ha.2.2.resolve_left (fun t => hx.not_gt t.1)).2
  have hc' := (hc.2.2.resolve_left (fun t => ht.not_gt t.1)).2
  have h1 := angle_no_zero (x := 1) (by norm_num) (by norm_num)
  rcases hb.2.2 with ⟨_,h₂⟩ | ⟨_,h₂⟩
  · rw [show 2*b-a-c = -1 by linarith, map_neg, neg_eq_zero] at eq
    contradiction
  · rw [show 2*b-a-c = 1 by linarith] at eq
    contradiction

/- The larger support used when a column can be paid as a block. -/
variable (p) in
def Loose (h s z : ℝ) : Prop :=
  0 < z ∧ z < h ∧
  ((p.ell h < z ∧ 2*s = z-h+p.a) ∨ (z < p.M ∧ 2*s = z+2-h+p.a))

variable (p) in
def Base (y : ℝ) (d : Digit) : Prop :=
  d.q ∈ Ioo (p.start y) (p.start y+1) ∧ 0 < d.s ∧ d.s < p.width d.q

variable (p) in
def Top (y : ℝ) (d : Digit) : Prop :=
  d.q ∈ Ioo (p.A+1) (min y p.top) ∧ p.Loose (p.ht d.q) d.s d.z

variable (p) in
def Wide (y : ℝ) (d : Digit) := p.Base y d ∨ p.Top y d

lemma Loose.signed (a : p.Loose h s z) : angle (2*s) = angle (z-h+p.a) := by
  rcases a.2.2 with ⟨_,he⟩ | ⟨_,he⟩
  · rw [he]
  · rw [he, show z+2-h+p.a = z-h+p.a+2 by ring, map_add,angle_two,add_zero]

lemma avoid (a : p.Loose h s z) (hh : h < 2) (hl : 0 < u) (hu : u < 1-p.b+h/2) :
    angle (s+u) ≠ 0 := by
  apply angle_no_zero
  · rcases a.2.2 with ⟨hz,he⟩ | ⟨hz,he⟩
    · exact by linarith [(max_lt_iff.mp hz).2]
    · linarith [a.1,p.ha]
  · rcases a.2.2 with ⟨hz,he⟩ | ⟨hz,he⟩
    · linarith [a.2.1,p.ha',p.hb]
    · unfold M at hz
      linarith

lemma Top.bounds (a : p.Top y i) :
    p.A+1 < i.q ∧ i.q < y ∧ i.q < p.top ∧ p.ht i.q < 2 ∧ 0 < p.ht i.q := by
  have hq := a.1.1
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp a.1.2
  refine ⟨hq,h₁,h₂,?_,a.2.1.trans a.2.2.1⟩
  unfold ht
  nlinarith [p.base, p.hL, mul_lt_mul_of_pos_left hq p.bpos]

lemma Wide.bounds (a : p.Wide y i) :
    p.start y < i.q ∧ i.q < p.start y + 2 ∧ i.q < y ∧
    -(2/3) < p.b*i.q ∧ p.b*i.q < p.b + 1/3 := by
  rcases a with lo | hi
  · have h := lo.2.2
    have hh : i.q < min p.A (y-1)+1 := lo.1.2
    have hz : i.q < p.A+1 := by linarith [min_le_left p.A (y-1)]
    unfold width at h
    refine ⟨lo.1.1, by linarith [lo.1.2], by linarith [min_le_right p.A (y-1)], by linarith [lo.2.1], ?_⟩
    nlinarith [mul_lt_mul_of_pos_left hz p.bpos, p.base,p.hL']
  obtain ⟨h₁,h₂,h₃,-,-⟩ := hi.bounds
  have he : p.start y = p.A := min_eq_left (by linarith)
  rw [he]
  have hq : p.b*i.q < p.b + 1/3 := (mul_lt_mul_of_pos_left h₃ p.bpos).trans_eq p.endpt
  refine ⟨by linarith,?_,h₂,?_,hq⟩
  · apply lt_of_mul_lt_mul_left _ p.bpos.le
    nlinarith [p.hb,p.hL,p.base]
  · nlinarith [mul_lt_mul_of_pos_left h₁ p.bpos,p.hL,p.hb,p.base]

lemma ok.wide (a : p.ok y i) : p.Wide y i := by
  rcases a with b|b
  · exact .inl ⟨b.1,b.2.1,b.2.2.2.1⟩
  exact .inr ⟨b.1,b.2.1,b.2.bounds.2.1,b.2.2.2⟩

lemma Top.scaled (a : p.Top y i) : p.b - 2/3 < p.b*i.q := by
  nlinarith [mul_lt_mul_of_pos_left a.1.1 p.bpos,p.base,p.hL]

private lemma Top.zero (a : p.Top x i) (b : p.Base y j) (c : p.Base z k)
    (hq : i.q+j.q+k.q = 0) : angle (i.s+j.s+k.s) ≠ 0 := by
  rw [add_assoc]
  apply avoid a.2 a.bounds.2.2.2.1 (add_pos b.2.1 c.2.1)
  have h₁ := b.2.2
  have h₂ := c.2.2
  unfold width at h₁ h₂
  unfold ht
  linarith only [h₁,h₂,congrArg (p.b * ·) hq]

lemma Wide.zero_of_lt (a : p.Wide x i) (b : p.Wide y j) (c : p.Wide z k)
    (hu : i.q + j.q + k.q < 2) : p.point i + p.point j + p.point k ≠ 0 := by
  intro he
  have hq : angle (i.q+j.q+k.q) = 0 := by rw [map_add,map_add]; exact congrArg Prod.fst he
  have hl : -2 < i.q+j.q+k.q := by
    apply lt_of_mul_lt_mul_left _ p.bpos.le
    linarith only [a.bounds.2.2.2.1,b.bounds.2.2.2.1,c.bounds.2.2.2.1,p.hb]
  have eq : i.q+j.q+k.q = 0 := angle_inj (by linarith) (by linarith) (by rw [hq,map_zero])
  have hs : angle (i.s+j.s+k.s) = 0 := by
    rw [show i.s+j.s+k.s = i.s-p.a*i.q/2+(j.s-p.a*j.q/2)+(k.s-p.a*k.q/2)
      by linear_combination p.a/2 * eq, map_add,map_add]
    exact congrArg Prod.snd he
  have e := congrArg (p.b * ·) eq
  have hi := a.bounds.2.2.2.1
  have hj := b.bounds.2.2.2.1
  have hk := c.bounds.2.2.2.1
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · have h₁ := a.2.2
    have h₂ := b.2.2
    have h₃ := c.2.2
    unfold width at h₁ h₂ h₃
    exact angle_no_zero (add_pos (add_pos a.2.1 b.2.1) c.2.1)
      (by linarith only [h₁,h₂,h₃,e]) hs
  · exact c.zero a b (by linarith) (by rw [add_assoc,add_comm k.s]; exact hs)
  · exact b.zero a c (by linarith) (by rw [add_comm j.s]; exact hs)
  · linarith only [hi,b.scaled,c.scaled,e,p.hb]
  · exact a.zero b c eq hs
  · linarith only [hj,a.scaled,c.scaled,e,p.hb]
  · linarith only [hk,a.scaled,b.scaled,e,p.hb]
  · linarith only [hk,a.scaled,b.scaled,e,p.hb]

lemma Wide.zero_sum (a : p.Wide x i) (b : p.Wide y j) (c : p.Wide z k)
    (h : x + y + z ≤ 2) : p.point i + p.point j + p.point k ≠ 0 :=
  a.zero_of_lt b c (by linarith only [h,a.bounds.2.2.1,b.bounds.2.2.1,c.bounds.2.2.1])

private lemma Top.mixed (a : p.Top y i) (b : p.Top y j) (c : p.Base y k)
    (hq : 2*j.q-i.q-k.q = 2) :
    angle (i.s+k.s+(p.ht j.q-j.z)) ≠ 0 := by
  rw [add_assoc]
  apply avoid a.2 a.bounds.2.2.2.1 (add_pos c.2.1 (sub_pos.mpr b.2.2.1))
  have h₁ := c.2.2
  unfold width at h₁
  unfold ht
  linarith only [h₁,b.2.1,congrArg (p.b * ·) hq]

lemma Wide.first (a : p.Wide y i) (b : p.Wide y j) (c : p.Wide y k)
    (h : p.point i + p.point k = p.point j + p.point j) :
    2*j.q ≤ i.q+k.q := by
  by_contra! hh
  have hx := a.bounds
  have hy := b.bounds
  have hz := c.bounds
  have he : 2*j.q-i.q-k.q = 2 := by
    apply angle_wrap (by linarith) (by linarith [hx.1,hz.1,hy.2.1])
    rw [two_mul,map_sub,map_sub,map_add,sub_sub,show angle j.q + angle j.q =
      angle i.q + angle k.q from (congrArg Prod.fst h).symm,sub_self]
  have bh : p.Top y j := b.resolve_left fun bl => by linarith [bl.1.2,hx.1,hz.1]
  have hs : angle (i.s+k.s+(p.ht j.q-j.z)) = 0 := by
    have h₀ : angle (i.s+k.s+p.a-2*j.s) = 0 := by
      rw [show i.s+k.s+p.a-2*j.s = i.s-p.a*i.q/2+(k.s-p.a*k.q/2)-
        (j.s-p.a*j.q/2+(j.s-p.a*j.q/2)) by linear_combination -p.a/2 * he,
        map_sub,map_add,map_add,sub_eq_zero]
      exact congrArg Prod.snd h
    rw [map_sub,bh.2.signed,← map_sub,
      show i.s+k.s+p.a-(j.z-p.ht j.q+p.a) = i.s+k.s+(p.ht j.q-j.z) by ring] at h₀
    exact h₀
  rcases a with a|a <;> rcases c with c|c
  · have h₁ := a.2.2
    have h₂ := c.2.2
    unfold width at h₁ h₂
    apply angle_no_zero (add_pos (add_pos a.2.1 c.2.1) (sub_pos.mpr bh.2.2.1)) _ hs
    unfold ht
    linarith only [congrArg (p.b * ·) he,h₁,h₂,bh.2.1]
  · exact c.mixed bh a (by linarith) (by rw [add_comm k.s]; exact hs)
  · exact a.mixed bh c he hs
  · linarith only [a.scaled,c.scaled,hy.2.2.2.2,congrArg (p.b * ·) he,p.hb]

lemma zero_sum (a : p.ok x i) (b : p.ok y j) (c : p.ok z k)
    (h : x + y + z ≤ 2) : p.point i + p.point j + p.point k ≠ 0 := by
  exact a.wide.zero_sum b.wide c.wide h

lemma first (a : p.ok y i) (b : p.ok y j) (c : p.ok y k)
    (h : p.point i + p.point k = p.point j + p.point j) :
    2*j.q ≤ i.q+k.q := by
  exact a.wide.first b.wide c.wide h

lemma second (a : p.ok y i) (b : p.ok y j) (c : p.ok y k)
    (h : p.point i + p.point k = p.point j + p.point j)
    (hi : i.q = j.q) (hk : k.q = j.q) : 2*j.z ≤ i.z+k.z := by
  have e : angle (2*j.s-i.s-k.s) = 0 := by
    rw [show 2*j.s-i.s-k.s = (j.s-p.a*j.q/2+(j.s-p.a*j.q/2))-
      (i.s-p.a*i.q/2+(k.s-p.a*k.q/2)) by rw [hi,hk]; ring,
      map_sub,map_add,map_add,sub_eq_zero]
    exact (congrArg Prod.snd h).symm
  rcases b with b|b
  · have low : i.q < p.A+1 := hi.trans_lt b.bounds.2.1
    have low' : k.q < p.A+1 := hk.trans_lt b.bounds.2.1
    have a := a.resolve_right fun t => not_lt_of_ge low.le t.1.1
    have c := c.resolve_right fun t => not_lt_of_ge low'.le t.1.1
    rw [a.2.2.2.2,b.2.2.2.2,c.2.2.2.2]
    by_contra! hh
    exact angle_no_zero (by linarith) (by linarith [b.2.2.1,a.2.1,c.2.1]) e
  · have a := (a.resolve_left fun t => by linarith [t.bounds.2.1,b.1.1]).2
    have c := (c.resolve_left fun t => by linarith [t.bounds.2.1,b.1.1]).2
    rw [hi] at a
    rw [hk] at c
    exact lift_order a b.2 c b.bounds.2.2.2.1 e

lemma doubled (a : p.ok y i) (b : p.ok y j) (hi : i.q = j.q) (hz : i.z = j.z) :
    p.point i + p.point i = p.point j + p.point j := by
  have hs : angle (2*i.s) = angle (2*j.s) := by
    rcases a with a|a <;> rcases b with b|b
    · rw [← a.2.2.2.2,hz,b.2.2.2.2]
    · linarith [a.bounds.2.1,b.1.1]
    · linarith [b.bounds.2.1,a.1.1]
    · rw [a.2.signed,b.2.signed,hi,hz]
  apply Prod.ext
  · simp [point,hi]
  · simp only [point,Prod.snd_add,hi,← map_add]
    rw [show i.s-p.a*j.q/2+(i.s-p.a*j.q/2) = 2*i.s-p.a*j.q by ring,
      show j.s-p.a*j.q/2+(j.s-p.a*j.q/2) = 2*j.s-p.a*j.q by ring,
      map_sub,map_sub,hs]

end Shape
end
end Shannon

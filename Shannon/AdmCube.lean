module

public import Shannon.AdmTree
public import Shannon.AdmFaces

@[expose] public section

/-! # Linear estimates propagated through a cube -/
namespace Shannon.Adm.Cube

open Tensor Target Region AdmCircuit

def rot (i : ℕ) (x : Word) : Word :=
  if i = 0 then x else if i = 1 then (x.2.1,x.1,x.2.2) else (x.2.2,x.1,x.2.1)

def get {α : Type} (x : Tr α) : Fin 3 → α := ![x.a,x.b,x.c]

def wt (i : ℕ) (k x : Tr ℝ) (s : Word) : ℝ :=
  get x (rot i s).1 * (get k (rot i s).2.1 * get k (rot i s).2.2)

def Pos (x : Tr ℝ) : Prop := 0 < x.a ∧ 0 < x.b ∧ 0 < x.c

lemma get_pos {x : Tr ℝ} (h : Pos x) (i : Fin 3) : 0 < get x i := by
  obtain ⟨ha,hb,hc⟩ := h
  fin_cases i <;> assumption

variable {V : Global adm} {k : Tr ℝ} {t : Tree}

lemma wt_pos (i : ℕ) (hk : Upper V k) {x : Tr ℝ} (hx : Pos x) (s : Word) :
    0 < wt i k x s := by
  have h : Pos k := ⟨hk.1,hk.2.1,hk.2.2.1⟩
  exact mul_pos (get_pos hx _) (mul_pos (get_pos h _) (get_pos h _))

set_option maxHeartbeats 500000 in
lemma price_upper (i : ℕ) (hk : Upper V k) (ht : t.valid = true)
    {x : Tr ℝ} (hx : Pos x) :
    t.price V (wt i k x) ≤ A V x.a x.b x.c := by
  let K := Target.signed.graph (get k) ⟨0,hk.1⟩
  let X := Target.signed.graph (get x) ⟨0,hx.1⟩
  let P := Signed.product K K
  let G := Signed.product X P
  have xeq : A V x.a x.b x.c = V.val X := Target.signed.eq V ⟨0,hx.1⟩
  have keq : A V k.a k.b k.c = V.val K := Target.signed.eq V ⟨0,hk.1⟩
  have kup : V.val K ≤ 1 := keq.symm.trans_le hk.2.2.2
  have hp : V.val G ≤ A V x.a x.b x.c := by
    rw [xeq,V.multiply X P G rfl,V.multiply K K P rfl]
    exact mul_le_of_le_one_right (V.pos _).le
      ((mul_le_of_le_one_right (V.pos _).le kup).trans kup)
  have hpos : Pos k := ⟨hk.1,hk.2.1,hk.2.2.1⟩
  refine le_trans ((Tree.inside V (wt_pos i hk hx) _ ht).bound G (rot i) ?_ ?_) hp
  · intro a b c _ _ _
    change rel (rot i a) (rot i b) (rot i c) → rel a b c
    unfold rot
    split
    · exact id
    split
    · exact fun h => ⟨h.2.1,h.1,h.2.2⟩
    · exact fun h => ⟨h.2.1,h.2.2,h.1⟩
  · intro a _
    open scoped NNReal in
      change (((get x (rot i a).1).toNNReal *
        ((get k (rot i a).2.1).toNNReal * (get k (rot i a).2.2).toNNReal) : ℝ≥0) : ℝ)
          = wt i k x a
    rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal _ (get_pos hx _).le,
      Real.coe_toNNReal _ (get_pos hpos _).le,Real.coe_toNNReal _ (get_pos hpos _).le]
    rfl

def add₃ (a b : Tr Term) : Tr Term := ⟨add a.a b.a,add a.b b.b,add a.c b.c⟩
def mul₃ (m : Term) (a : Tr Term) : Tr Term := ⟨prod m a.a,prod m a.b,prod m a.c⟩

def evaluate (p x : Tr ℝ) := p.a*x.a+p.b*x.b+p.c*x.c

def Minor (y : ℕ → ℝ) (p : Tr Term) (f : Tr ℝ → ℝ) : Prop :=
  ∃ r, Tracks y p r ∧ ∀ x, Pos x → evaluate r x ≤ f x

variable {y : ℕ → ℝ} {p q : Tr Term} {f g : Tr ℝ → ℝ}

lemma Minor.add (ha : Minor y p f) (hb : Minor y q g)
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) :
    Minor y (add₃ p q) (fun x => f x + g x) := by
  obtain ⟨a,⟨a₁,a₂,a₃⟩,h₁⟩ := ha
  obtain ⟨b,⟨b₁,b₂,b₃⟩,h₂⟩ := hb
  refine ⟨⟨_,_,_⟩,⟨a₁.add (nn hy) b₁,a₂.add (nn hy) b₂,a₃.add (nn hy) b₃⟩,?_⟩
  intro x hx
  exact le_trans (le_of_eq (by unfold evaluate; ring)) (add_le_add (h₁ x hx) (h₂ x hx))

lemma Minor.mul (ha : Minor y p f) {m : Term} {r : ℝ} (hm : Valid (costs y) m r) :
    Minor y (mul₃ m p) (fun x => r * f x) := by
  obtain ⟨a,⟨a₁,a₂,a₃⟩,h₁⟩ := ha
  refine ⟨⟨_,_,_⟩,⟨hm.prod a₁,hm.prod a₂,hm.prod a₃⟩,?_⟩
  intro x hx
  exact le_trans (le_of_eq (by unfold evaluate; ring)) (mul_le_mul_of_nonneg_left (h₁ x hx) hm.1)

lemma Minor.le (ha : Minor y p f) (h : ∀ x, Pos x → f x ≤ g x) : Minor y p g := by
  obtain ⟨a,h₁,h₂⟩ := ha
  exact ⟨a,h₁,fun x hx => (h₂ x hx).trans (h x hx)⟩

def spikes (i : Fin 3) (v : Term) : Tr Term :=
  ⟨if i=0 then v else lit 0,if i=1 then v else lit 0,if i=2 then v else lit 0⟩

lemma zero_valid : Valid (costs y) (lit 0) 0 := by simpa [mass] using literal (x := costs y) 0

lemma spike_ok {v : Term} {m : ℝ} (hv : Valid (costs y) v m) (j : Fin 3) :
    Minor y (spikes j v) (fun x => get x j * m) := by
  fin_cases j
  · exact ⟨⟨m,0,0⟩,⟨hv,zero_valid,zero_valid⟩,by intro x _; simp [evaluate,get,mul_comm]⟩
  · exact ⟨⟨0,m,0⟩,⟨zero_valid,hv,zero_valid⟩,by intro x _; simp [evaluate,get,mul_comm]⟩
  · exact ⟨⟨0,0,m⟩,⟨zero_valid,zero_valid,hv⟩,by intro x _; simp [evaluate,get,mul_comm]⟩

lemma get_ok (h : Tracks y p k) (j : Fin 3) : Valid (costs y) (get p j) (get k j) := by
  obtain ⟨ha,hb,hc⟩ := h
  fin_cases j <;> assumption

def Tree.eval (i : ℕ) (K : Tr Term) (L : ℕ → Tr Term) : Tree → Tr Term
  | .leaf s => spikes (rot i s).1 (prod (get K (rot i s).2.1) (get K (rot i s).2.2))
  | .pair false _ a b => add₃ (a.eval i K L) (b.eval i K L)
  | .pair true j a b =>
      add₃ (mul₃ (L j).b (a.eval i K L)) (mul₃ (L j).a (b.eval i K L))
  | .node j a b c =>
      add₃ (add₃ (mul₃ (L j).a (a.eval i K L)) (mul₃ (L j).b (b.eval i K L)))
        (mul₃ (L j).c (c.eval i K L))

set_option maxHeartbeats 600000 in
lemma Tree.correct (i : ℕ) {K : Tr Term} (hw : Tracks y K k) (hk : Upper V k)
    {L : ℕ → Tr Term} (hL : ∀ j, Supports V y (L j))
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (ht : t.valid = true) :
    Minor y (t.eval i K L) (fun x => t.price V (wt i k x)) := by
  have pos (a : Tree) (ha : a.valid = true) (x : Tr ℝ) (hx : Pos x) :
      0 < a.price V (wt i k x) := (Tree.inside V (wt_pos i hk hx) a ha).1
  induction t with
  | leaf s =>
    exact spike_ok ((get_ok hw _).prod (get_ok hw _)) _
  | pair s j a b ih₁ ih₂ =>
    simp only [valid,Bool.and_eq_true] at ht
    have ha := ih₁ ht.1.1
    have hb := ih₂ ht.1.2
    cases s
    · exact ha.add hb hy
    · obtain ⟨p,⟨h₁,h₂,h₃⟩,hp⟩ := hL j
      refine ((ha.mul h₂).add (hb.mul h₁) hy).le ?_
      intro x hx
      have he := hp.sun h₃.1 (pos a ht.1.1 x hx) (pos b ht.1.2 x hx)
      rw [ordered_value V _ _ (pos b ht.1.2 x hx)] at he
      exact he
  | node j a b c ih₁ ih₂ ih₃ =>
    simp only [valid,Bool.and_eq_true] at ht
    obtain ⟨p,⟨h₁,h₂,h₃⟩,hp⟩ := hL j
    refine ((((ih₁ ht.1.1.1).mul h₁).add ((ih₂ ht.1.1.2).mul h₂) hy).add
      ((ih₃ ht.1.2).mul h₃) hy).le ?_
    intro x hx
    exact hp _ _ _ (pos a ht.1.1.1 x hx) (pos b ht.1.1.2 x hx) (pos c ht.1.2 x hx)

lemma Tree.propagate (i : ℕ) {K : Tr Term} (hw : Input V y K)
    {L : ℕ → Tr Term} (hL : ∀ j, Supports V y (L j))
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (ht : t.valid = true) :
    Supports V y (t.eval i K L) := by
  obtain ⟨k,hk,h⟩ := hw
  obtain ⟨r,hr,he⟩ := Tree.correct i hk h hL hy ht
  refine ⟨r,hr,?_⟩
  intro a b c ha hb hc
  have hx : Pos ⟨a,b,c⟩ := ⟨ha,hb,hc⟩
  exact (he _ hx).trans (price_upper i h ht hx)

end Shannon.Adm.Cube

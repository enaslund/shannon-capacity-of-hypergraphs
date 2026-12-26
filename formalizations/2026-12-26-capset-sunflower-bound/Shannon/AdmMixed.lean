module

public import Shannon.AdmCube

@[expose] public section

/-!
# Cubes with two independently chosen auxiliary inputs

The variable coordinate is moved first, and the remaining two coordinates
retain their order. Each auxiliary has price at most one, even when the
associated frequencies differ.
-/
namespace Shannon.Adm.Cube

open Tensor Target Region AdmCircuit

def mixedWeight (i : ℕ) (k l x : Tr ℝ) (s : Word) : ℝ :=
  get x (rot i s).1 * (get k (rot i s).2.1 * get l (rot i s).2.2)

variable {V : Global adm} {k l : Tr ℝ} {t : Tree} {y : ℕ → ℝ}

lemma mixedWeight_pos (i : ℕ) (hk : Upper V k) (hl : Upper V l)
    {x : Tr ℝ} (hx : Pos x) (s : Word) : 0 < mixedWeight i k l x s := by
  have h : Pos k := ⟨hk.1,hk.2.1,hk.2.2.1⟩
  have h' : Pos l := ⟨hl.1,hl.2.1,hl.2.2.1⟩
  exact mul_pos (get_pos hx _) (mul_pos (get_pos h _) (get_pos h' _))

set_option maxHeartbeats 500000 in
lemma mixed_upper (i : ℕ) (hk : Upper V k) (hl : Upper V l) (ht : t.valid = true)
    {x : Tr ℝ} (hx : Pos x) :
    t.price V (mixedWeight i k l x) ≤ A V x.a x.b x.c := by
  let K := Target.signed.graph (get k) ⟨0,hk.1⟩
  let M := Target.signed.graph (get l) ⟨0,hl.1⟩
  let X := Target.signed.graph (get x) ⟨0,hx.1⟩
  let P := Signed.product K M
  let G := Signed.product X P
  have xeq : A V x.a x.b x.c = V.val X := Target.signed.eq V ⟨0,hx.1⟩
  have keq : A V k.a k.b k.c = V.val K := Target.signed.eq V ⟨0,hk.1⟩
  have meq : A V l.a l.b l.c = V.val M := Target.signed.eq V ⟨0,hl.1⟩
  have kup : V.val K ≤ 1 := keq.symm.trans_le hk.2.2.2
  have mup : V.val M ≤ 1 := meq.symm.trans_le hl.2.2.2
  have hp : V.val G ≤ A V x.a x.b x.c := by
    rw [xeq,V.multiply X P G rfl,V.multiply K M P rfl]
    exact mul_le_of_le_one_right (V.pos _).le
      ((mul_le_of_le_one_right (V.pos _).le mup).trans kup)
  have hpos : Pos k := ⟨hk.1,hk.2.1,hk.2.2.1⟩
  have hpos' : Pos l := ⟨hl.1,hl.2.1,hl.2.2.1⟩
  refine le_trans ((Tree.inside V (mixedWeight_pos i hk hl hx) _ ht).bound G (rot i) ?_ ?_) hp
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
        ((get k (rot i a).2.1).toNNReal * (get l (rot i a).2.2).toNNReal) : ℝ≥0) : ℝ)
          = mixedWeight i k l x a
    rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal _ (get_pos hx _).le,
      Real.coe_toNNReal _ (get_pos hpos _).le,Real.coe_toNNReal _ (get_pos hpos' _).le]
    rfl

def Tree.mixed (i : ℕ) (K M : Tr Term) (L : ℕ → Tr Term) : Tree → Tr Term
  | .leaf s => spikes (rot i s).1 (prod (get K (rot i s).2.1) (get M (rot i s).2.2))
  | .pair false _ a b => add₃ (a.mixed i K M L) (b.mixed i K M L)
  | .pair true j a b =>
      add₃ (mul₃ (L j).b (a.mixed i K M L)) (mul₃ (L j).a (b.mixed i K M L))
  | .node j a b c =>
      add₃ (add₃ (mul₃ (L j).a (a.mixed i K M L)) (mul₃ (L j).b (b.mixed i K M L)))
        (mul₃ (L j).c (c.mixed i K M L))

set_option maxHeartbeats 600000 in
lemma Tree.mixed_correct (i : ℕ) {K M : Tr Term} (hw : Tracks y K k) (hw' : Tracks y M l)
    (hk : Upper V k) (hl : Upper V l)
    {L : ℕ → Tr Term} (hL : ∀ j, Supports V y (L j))
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (ht : t.valid = true) :
    Minor y (t.mixed i K M L) (fun x => t.price V (mixedWeight i k l x)) := by
  have pos (a : Tree) (ha : a.valid = true) (x : Tr ℝ) (hx : Pos x) :
      0 < a.price V (mixedWeight i k l x) := (Tree.inside V (mixedWeight_pos i hk hl hx) a ha).1
  induction t with
  | leaf s =>
    exact spike_ok ((get_ok hw _).prod (get_ok hw' _)) _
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

lemma Tree.mixed_propagate (i : ℕ) {K M : Tr Term} (hw : Input V y K) (hw' : Input V y M)
    {L : ℕ → Tr Term} (hL : ∀ j, Supports V y (L j))
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (ht : t.valid = true) :
    Supports V y (t.mixed i K M L) := by
  obtain ⟨k,hk,h⟩ := hw
  obtain ⟨l,hl,h'⟩ := hw'
  obtain ⟨r,hr,he⟩ := Tree.mixed_correct i hk hl h h' hL hy ht
  refine ⟨r,hr,?_⟩
  intro a b c ha hb hc
  have hx : Pos ⟨a,b,c⟩ := ⟨ha,hb,hc⟩
  exact (he _ hx).trans (mixed_upper i h h' ht hx)

end Shannon.Adm.Cube

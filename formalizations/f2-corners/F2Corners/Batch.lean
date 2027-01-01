module

public import F2Corners.Recycling

/-!
# Two stages on three rotated copies

At the low stage the x and z axes carry old labels. At the high stage
x and y do. The remaining shift is always the sum of the other two.
Across three rotated copies each pair has two slots at each stage.
-/

@[expose] public section
noncomputable section
namespace F2Corners

open Fintype

lemma twice {K : Type} (v : Bits K) : v + v = 0 :=
  funext fun i => (show ∀ b : Bit, b + b = 0 by decide) (v i)

namespace Block

variable {I : Type}

def rotate (P : Block I) : Block I where
  K := P.K
  x := P.z
  y := P.x
  z := P.y
  sum i := by rw [← P.sum, add_right_comm, twice, zero_add]

@[simp] lemma len_rotate (P : Block I) : P.rotate.len = P.len := rfl

lemma test_rotate {P : Block I} {i j k} (h : P.rotate.test i j k) :
    P.test k i j := ⟨h.2.1.symm, h.2.2.symm, h.1⟩

/-- Add shifts to x and y. -/
def shift (P : Block I) (u v : I → Bits P.K) : Block I where
  K := P.K
  x i := P.x i + u i
  y i := P.y i + v i
  z i := P.z i + (u i + v i)
  sum i := by rw [add_add_add_comm, P.sum]

end Block

/-- Data needed from a family of fillings. Both blocks are unshifted.
Only the active axes need to be readable at the start of a stage. -/
structure Filling (I X Y Z : Type) where
  low : Block I
  high : Block I
  x : I → X
  y : I → Y
  z : I → Z
  readLow : ∀ i j k, Agree x y z i j k → low.x i = low.x j ∧ low.z j = low.z k
  readHigh : ∀ i j k, Agree x y z i j k → low.test i j k →
    high.x i = high.x j ∧ high.y i = high.y k
  finish : ∀ i j k, Agree x y z i j k → low.test i j k → high.test i j k →
    i = j ∧ i = k

namespace Filling

variable {I X Y Z : Type} (F : Filling I X Y Z)

abbrev A := Bits F.low.K × Bits F.low.K
abbrev B := Bits F.high.K × Bits F.high.K
abbrev Local := I × F.A × F.B
abbrev Input := Triple I × Triple F.A × Triple F.B

def cell : Block F.Local :=
  ((F.low.pull Prod.fst).shift (fun i => i.2.1.1) (fun i => i.2.1.1 + i.2.1.2)).join
  ((F.high.pull Prod.fst).shift (fun i => i.2.2.1) (fun i => i.2.2.2))

private lemma first {i j k : I} {a b c : F.A} {d e f : F.B} (t : Agree F.x F.y F.z i j k)
    (h : F.cell.test (i,a,d) (j,b,e) (k,c,f)) : a.1 = b.1 ∧ b.2 = c.2 := by
  obtain ⟨hx, hz⟩ := F.readLow i j k t
  obtain ⟨⟨p, _, q⟩, _⟩ := Block.test_join h
  change F.low.x i + a.1 = F.low.x j + b.1 at p
  change F.low.z j + (b.1 + (b.1 + b.2)) = F.low.z k + (c.1 + (c.1 + c.2)) at q
  rw [hx] at p
  rw [hz, ← add_assoc b.1, ← add_assoc c.1, twice, twice, zero_add, zero_add] at q
  exact ⟨add_left_cancel p, add_left_cancel q⟩

private lemma unshift {J : Type} {P : Block J} {u v : J → Bits P.K} {i j k : J}
    (h : (P.shift u v).test i j k) (hu : u i = u j) (hv : v i = v k)
    (hw : u j + v j = u k + v k) : P.test i j k := by
  change Agree (fun i => P.x i + u i) (fun i => P.y i + v i)
    (fun i => P.z i + (u i + v i)) i j k at h
  unfold Agree at h
  dsimp only at h
  rw [hu, hv, hw] at h
  exact ⟨add_right_cancel h.1, add_right_cancel h.2.1, add_right_cancel h.2.2⟩

private lemma second {i j k : I} {a : F.A} {d e f : F.B} (t : Agree F.x F.y F.z i j k)
    (h : F.cell.test (i,a,d) (j,a,e) (k,a,f)) : d.1 = e.1 ∧ d.2 = f.2 := by
  obtain ⟨lo, ⟨p, q, _⟩⟩ := Block.test_join h
  have h₀ := unshift lo rfl rfl rfl
  obtain ⟨hx, hy⟩ := F.readHigh i j k t h₀
  change F.high.x i + d.1 = F.high.x j + e.1 at p
  change F.high.y i + d.2 = F.high.y k + f.2 at q
  rw [hx] at p
  rw [hy] at q
  exact ⟨add_left_cancel p, add_left_cancel q⟩

private lemma last {i j k : I} {a : F.A} {d : F.B} (t : Agree F.x F.y F.z i j k)
    (h : F.cell.test (i,a,d) (j,a,d) (k,a,d)) : i = j ∧ i = k := by
  obtain ⟨lo, hi⟩ := Block.test_join h
  have h₀ := unshift lo rfl rfl rfl
  have h₁ := unshift hi rfl rfl rfl
  exact F.finish i j k t h₀ h₁

/- The first component of each shift goes to a local x axis, the
second to a z axis (low) or a y axis (high). -/
def left (u : F.Input) : F.Local :=
  (u.1.1, (u.2.1.1.1, u.2.1.2.2.2), (u.2.2.1.1, u.2.2.2.1.2))

def middle (u : F.Input) : F.Local :=
  (u.1.2.1, (u.2.1.2.1.1, u.2.1.1.2), (u.2.2.2.1.1, u.2.2.2.2.2))

def right (u : F.Input) : F.Local :=
  (u.1.2.2, (u.2.1.2.2.1, u.2.1.2.1.2), (u.2.2.2.2.1, u.2.2.1.2))

def batch : Block F.Input :=
  (F.cell.pull F.left).join <|
    (F.cell.pull F.middle).rotate.join (F.cell.pull F.right).rotate.rotate

private lemma tests {i j k : F.Input} (h : F.batch.test i j k) :
    F.cell.test (F.left i) (F.left j) (F.left k) ∧
    F.cell.test (F.middle k) (F.middle i) (F.middle j) ∧
    F.cell.test (F.right j) (F.right k) (F.right i) := by
  obtain ⟨p, h⟩ := Block.test_join h
  obtain ⟨q, r⟩ := Block.test_join h
  exact ⟨p, Block.test_rotate q, Block.test_rotate (Block.test_rotate r)⟩

def tags (i : Triple I) : Triple (X × Y × Z) :=
  ((F.x i.1, F.y i.2.2, F.z i.2.1), (F.x i.2.1, F.y i.1, F.z i.2.2),
    (F.x i.2.2, F.y i.2.1, F.z i.1))

private lemma reads {i j k : Triple I} (t : Triple.link (F.tags i) (F.tags j) (F.tags k)) :
    Agree F.x F.y F.z i.1 j.1 k.1 ∧ Agree F.x F.y F.z k.2.1 i.2.1 j.2.1 ∧
      Agree F.x F.y F.z j.2.2 k.2.2 i.2.2 := by
  obtain ⟨a, b⟩ := Prod.mk.inj t.1
  obtain ⟨c, d⟩ := Prod.mk.inj t.2.1
  obtain ⟨e, f⟩ := Prod.mk.inj t.2.2
  obtain ⟨b₁, b₂⟩ := Prod.mk.inj b
  obtain ⟨d₁, d₂⟩ := Prod.mk.inj d
  obtain ⟨f₁, f₂⟩ := Prod.mk.inj f
  exact ⟨⟨a, d₁, f₂⟩, ⟨c.symm, f₁.symm, b₂⟩, ⟨e, b₁.symm, d₂.symm⟩⟩

/-- Three copies rotate the pairs of roles, so every outgoing label
contains one x record, one y record and one z record. -/
def step [Fintype I] [Nonempty I] (E : (X × Y × Z) ↪ (F.A × F.B)) : Step F.A F.B where
  I := Triple I
  phys := F.batch
  tag i := Triple.map E (F.tags i)
  first := by
    intro i j k a b c d e f h t
    obtain ⟨u, v, w⟩ := F.reads (Triple.inj E.injective t)
    obtain ⟨p, q, r⟩ := F.tests h
    have g := F.first u p
    have h := F.first v q
    have k := F.first w r
    exact ⟨Prod.ext g.1 h.2, Prod.ext h.1.symm k.2.symm, Prod.ext k.1 g.2⟩
  second := by
    intro i j k a d e f h t
    obtain ⟨u, v, w⟩ := F.reads (Triple.inj E.injective t)
    obtain ⟨p, q, r⟩ := F.tests h
    have g := F.second u p
    have h := F.second v q
    have k := F.second w r
    exact ⟨Prod.ext g.1 k.2.symm, Prod.ext h.1.symm g.2, Prod.ext k.1 h.2.symm⟩
  last := by
    intro i j k a d h t
    obtain ⟨u, v, w⟩ := F.reads (Triple.inj E.injective t)
    obtain ⟨p, q, r⟩ := F.tests h
    have g := F.last u p
    have h := F.last v q
    have k := F.last w r
    exact ⟨Prod.ext g.1 (Prod.ext (h.1.symm.trans h.2) k.2.symm),
      Prod.ext g.2 (Prod.ext h.1.symm (k.2.symm.trans k.1))⟩

open scoped Classical

lemma slot_card (K : Type) [Fintype K] :
    card (Bits K × Bits K) = 2 ^ (2 * card K) := by
  simp only [card_prod, Bits, card_fun, Bit, ZMod.card, ← pow_add, two_mul]

/-- The finite bound. A filling of length m has a budget of 2m bits
in total across its three labels. -/
theorem bound [Fintype I] [Nonempty I] [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    (hp : 0 < F.low.len + F.high.len)
    (budget : size X + size Y + size Z ≤
      2 * (F.low.len + F.high.len : ℝ) * Real.log 2) :
    size I ≤ (F.low.len + F.high.len : ℝ) * rate := by
  obtain ⟨e⟩ : Nonempty ((X × Y × Z) ↪ (F.A × F.B)) := by
    apply Function.Embedding.nonempty_of_card_le
    apply card_of_size_le
    rw [size_prod, size_prod, size_prod]
    unfold size at budget ⊢
    unfold A B
    rw [slot_card, slot_card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    push_cast
    unfold Block.len at budget
    linarith
  have h := (F.step e).bound (slot_card _) (slot_card _) (by unfold Block.len at hp; omega)
  change size (I × I × I) ≤ F.batch.len * rate at h
  rw [size_prod, size_prod] at h
  have hl : F.batch.len = 3 * (F.low.len + F.high.len) := by
    simp only [batch, Block.len_join, Block.len_pull, Block.len_rotate, cell]
    change F.low.len + F.high.len + (F.low.len + F.high.len + (F.low.len + F.high.len)) = _
    omega
  rw [hl, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h
  linarith

end Filling
end F2Corners

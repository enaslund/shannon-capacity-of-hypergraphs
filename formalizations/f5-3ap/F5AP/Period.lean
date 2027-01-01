module

public import F5AP.Value

/-!
# Two suffixes and a period

Prices are measured in a positive real unit. A room can cost at most d units.
The unit multiplies when we concatenate rooms. This lets all the transition
counts, including those for rational prices, use natural number arithmetic.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

variable {T : Graph}

/-- A finite ambient alphabet, with a bound on its value. -/
structure Room (V : Global T) (d : ℕ) where
  α : Type
  [add : AddCommMonoid α]
  [finite : Fintype α]
  space : Set α
  unit : ℝ
  pos : 0 < unit
  bound : val V space ≤ d * unit

attribute [instance] Room.add Room.finite

variable {V : Global T} {d e a b c f k x y : ℕ}

namespace Room

abbrev prod (R : Room V d) (S : Room V e) : Room V (d*e) where
  α := R.α × S.α
  space := R.space ×ˢ S.space
  unit := R.unit * S.unit
  pos := mul_pos R.pos S.pos
  bound := by
    rw [val_prod, Nat.cast_mul, mul_mul_mul_comm]
    exact mul_le_mul R.bound S.bound (val_nonneg _ _) ((val_nonneg _ _).trans R.bound)

/-- A lies in this room and is worth at least a units. -/
structure Pays (R : Room V d) (A : Set R.α) (a : ℕ) : Prop where
  sub : A ⊆ R.space
  le : a * R.unit ≤ val V A

variable {R : Room V d} {S : Room V e} {A B : Set R.α} {C : Set S.α}

lemma Pays.weaken (ha : R.Pays A a) (h : b ≤ a) : R.Pays A b :=
  ⟨ha.sub, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) R.pos.le).trans ha.le⟩

lemma Pays.prod (ha : R.Pays A a) (hc : S.Pays C c) :
    (R.prod S).Pays (A ×ˢ C) (a*c) := by
  refine ⟨Set.prod_mono ha.sub hc.sub, ?_⟩
  change (↑(a*c) : ℝ) * (R.unit * S.unit) ≤ _
  rw [Nat.cast_mul, mul_mul_mul_comm, val_prod]
  exact mul_le_mul ha.le hc.le (mul_nonneg (Nat.cast_nonneg _) S.pos.le) (val_nonneg _ _)

lemma Pays.add (ha : R.Pays A a) (hb : R.Pays B b)
    (h : Apart A A B) (h' : Apart A B B) : R.Pays (A ∪ B) (a+b) := by
  refine ⟨Set.union_subset ha.sub hb.sub, ?_⟩
  rw [Nat.cast_add, add_mul]
  exact (add_le_add ha.le hb.le).trans (val_add V h h')

lemma Pays.le_cost (ha : R.Pays A a) : a ≤ d :=
  Nat.cast_le.mp (le_of_mul_le_mul_right (ha.le.trans ((val_mono V ha.sub).trans R.bound)) R.pos)

end Room

/-- The only exclusion required of two input alphabets. -/
structure Pair (V : Global T) (x y d : ℕ) where
  room : Room V d
  X : Set room.α
  Y : Set room.α
  left : room.Pays X x
  right : room.Pays Y y
  sep : Apart Y X X

def Pair.weaken (P : Pair V x y d) (hx : a ≤ x) (hy : b ≤ y) : Pair V a b d :=
  ⟨P.room, P.X, P.Y, P.left.weaken hx, P.right.weaken hy, P.sep⟩

/-- A matrix with rows (a,b), (c,f) and cost k, acting on all pairs. -/
def Step (V : Global T) (a b c f k : ℕ) : Prop :=
  ∀ ⦃x y d : ℕ⦄, Pair V x y d → Nonempty (Pair V (a*x+b*y) (c*x+f*y) (k*d))

private def seed (V : Global T) (x y : ℕ) : Pair V x y (3*(x+y+1)) := by
  let W := (Set.univ : Set (Fin 3))
  let R : Room V (3*(x+y+1)) := {
    α := Fin 3
    space := W
    unit := ((x+y+1 : ℕ) : ℝ)⁻¹
    pos := by positivity
    bound := by
      rw [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one,
        val, dite_eq_left Set.univ_nonempty]
      refine (V.bounds _).2.trans ?_
      simp [massSum, graph, W]
      exact (Finset.card_le_univ _).trans (by simp) }
  have get (i : Fin 3) (j : ℕ) (h : j ≤ x+y+1) : R.Pays {i} j := by
    refine ⟨Set.subset_univ _, le_trans ?_ (one_le_val V (Set.mem_singleton i))⟩
    change (j : ℝ) * ((x+y+1 : ℕ) : ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact Nat.cast_le.mpr h
  refine ⟨R, {0}, {1}, get _ x (by omega), get _ y (by omega), ?_⟩
  change Apart ({1} : Set (Fin 3)) {0} {0}
  rintro _ _ _ rfl rfl rfl
  decide

/-- Both components of a positive column cannot grow faster than the room. -/
theorem Step.impossible (H : Step V a b c f k) (hk : 0 < k) (hx : 0 < x)
    (h₁ : (k+1)*x ≤ a*x+b*y) (h₂ : (k+1)*y ≤ c*x+f*y) : False := by
  have loop (n : ℕ) : Nonempty
      (Pair V ((k+1)^n*x) ((k+1)^n*y) (k^n * (3*(x+y+1)))) := by
    induction n with
    | zero => simp only [pow_zero, one_mul]; exact ⟨seed V x y⟩
    | succ n ih =>
      obtain ⟨P⟩ := ih
      obtain ⟨Q⟩ := H P
      rw [pow_succ' k, mul_assoc]
      refine ⟨Q.weaken ?_ ?_⟩
      · convert Nat.mul_le_mul_left ((k+1)^n) h₁ using 1 <;> ring
      · convert Nat.mul_le_mul_left ((k+1)^n) h₂ using 1 <;> ring
  let m := 3*(x+y+1)
  have hp : (0 : ℝ) < k := by positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (m : ℝ)
    ((one_lt_div hp).mpr (show (k : ℝ) < ↑(k+1 : ℕ) by simp))
  obtain ⟨P⟩ := loop n
  have h : (k+1)^n ≤ k^n*m :=
    (Nat.le_mul_of_pos_right _ hx).trans P.left.le_cost
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hn
  exact hn.not_ge (by exact_mod_cast h)

end Shannon.Five

/-!
## Permuting product coordinates

An additive map to the original coordinates and a section suffice
to pull back all the exclusions and prices.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e a b : ℕ}
  {R : Room v d} {S : Room v e} {A B : Set S.α}

/-- Coordinate change from R to S. -/
structure Change (R : Room v d) (S : Room v e) (f : R.α → S.α) : Prop where
  add : ∀ x y, f (x+y) = f x+f y
  onto : ∃ g : S.α → R.α, ∀ x, f (g x) = x
  space : f ⁻¹' S.space ⊆ R.space
  unit : R.unit = S.unit

namespace Change

variable {f : R.α → S.α} (h : Change R S f)
include h

lemma pay (p : S.Pays A a) : R.Pays (f ⁻¹' A) a := by
  obtain ⟨g,hg⟩ := h.onto
  refine ⟨(Set.preimage_mono p.sub).trans h.space,?_⟩
  rw [h.unit]
  refine p.le.trans (val_map _ g (fun x hx => show f (g x) ∈ A by rwa [hg]) ?_)
  intro x y z e
  simpa only [h.add,hg] using congrArg f e

lemma separate {D : Set S.α} (p : Apart A B D) : Apart (f ⁻¹' A) (f ⁻¹' B) (f ⁻¹' D) :=
  fun _ _ _ hy hx hz e => p hy hx hz (by simpa only [h.add] using congrArg f e)

end Change

variable {k x : ℕ} {P : Room v k}

def shuffle {α β γ : Type} (t : (α × β) × γ) := (t.1.2,t.1.1,t.2)

lemma unshuffle {α β γ : Type} (A : Set α) (B : Set β) (C : Set γ) :
    shuffle ⁻¹' (B ×ˢ A ×ˢ C) = (A ×ˢ B) ×ˢ C := by
  ext; simp only [shuffle, Set.mem_preimage, Set.mem_prod]; tauto

def regroup {α β γ : Type} (t : (α × β) × γ) := (t.1.1,t.1.2,t.2)

lemma ungroup {α β γ : Type} (A : Set α) (B : Set β) (C : Set γ) :
    regroup ⁻¹' (A ×ˢ B ×ˢ C) = (A ×ˢ B) ×ˢ C := by
  ext; simp only [regroup, Set.mem_preimage, Set.mem_prod]; tauto

lemma shuffle_change (R : Room v d) (S : Room v e) (P : Room v k) :
    Change ((R.prod S).prod P) (S.prod (R.prod P)) shuffle :=
  ⟨fun _ _ => rfl, ⟨fun t => ((t.2.1,t.1),t.2.2),fun _ => rfl⟩,
    fun _ h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,by
      change R.unit * S.unit * P.unit = S.unit * (R.unit * P.unit)
      ring⟩

lemma regroup_change (R : Room v d) (S : Room v e) (P : Room v k) :
    Change ((R.prod S).prod P) (R.prod (S.prod P)) regroup :=
  ⟨fun _ _ => rfl, ⟨fun t => ((t.1,t.2.1),t.2.2),fun _ => rfl⟩,
    fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,mul_assoc _ _ _⟩

lemma Room.Pays.shuffle {A : Set (S.α × R.α × P.α)}
    (h : (S.prod (R.prod P)).Pays A x) :
    ((R.prod S).prod P).Pays (Five.shuffle ⁻¹' A) x :=
  (shuffle_change R S P).pay h

lemma Room.Pays.regroup {A : Set (R.α × S.α × P.α)}
    (h : (R.prod (S.prod P)).Pays A x) :
    ((R.prod S).prod P).Pays (Five.regroup ⁻¹' A) x :=
  (regroup_change R S P).pay h

end Shannon.Five

/-!
## Markers and pivots

A list of markers can precede the ordinary part when they carry the Y and X
suffixes respectively. Keeping this as a property for *every* pair of
suffixes lets us compose lists by substitution.
-/

namespace Shannon.Five
open Tensor

namespace Apart

variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β]
  {A B C A' B' C' : Set α} {X Y Z : Set β}

lemma fst (h : Apart A B C) : Apart (A ×ˢ X) (B ×ˢ Y) (C ×ˢ Z) :=
  fun _ _ _ hy hx hz he => h hy.1 hx.1 hz.1 (congrArg Prod.fst he)

lemma snd (h : Apart X Y Z) : Apart (A ×ˢ X) (B ×ˢ Y) (C ×ˢ Z) :=
  fun _ _ _ hy hx hz he => h hy.2 hx.2 hz.2 (congrArg Prod.snd he)

lemma mono (h : Apart A B C) (ha : A' ⊆ A) (hb : B' ⊆ B) (hc : C' ⊆ C) :
    Apart A' B' C' :=
  fun _ _ _ hy hx hz => h (ha hy) (hb hx) (hc hz)

lemma union (h : Apart A B C) (k : Apart A' B C) : Apart (A ∪ A') B C :=
  fun _ _ _ hy hx hz he => hy.elim (fun ht => h ht hx hz he) (fun ht => k ht hx hz he)

lemma mix (h : Apart A B C) (k : Apart A B C') : Apart A B (C ∪ C') :=
  fun _ _ _ hy hx hz he => hz.elim (fun ht => h hy hx ht he) (fun ht => k hy hx ht he)

lemma split (h : Apart A B B) (k : Apart A B C) (l : Apart A C C) :
    Apart A (B ∪ C) (B ∪ C) :=
  ((h.mix k).flip.mix (k.flip.mix l).flip).flip

end Apart

variable {T : Graph} {V : Global T} {d e a b c f m n p q x y : ℕ}
  {R : Room V d} {S : Room V e} {M N U W : Set R.α}

/-- Markers whose order works against U followed by any input X. -/
def Markers (R : Room V d) (M U : Set R.α) (m a : ℕ) : Prop :=
  ∀ ⦃k x y⦄ (P : Pair V x y k),
    (R.prod P.room).Pays ((M ×ˢ P.Y) ∪ (U ×ˢ P.X)) (a*x + m*y)

/-- The upper triangular step with costs (a, m, b). -/
structure Upper (R : Room V d) (U M W : Set R.α) (a m b : ℕ) : Prop where
  ordinary : R.Pays U a
  outside : R.Pays W b
  order : Markers R M U m a
  cross : Apart W M (M ∪ U)

namespace Upper

variable (h : Upper R U M W a m b)
include h

def push (P : Pair V x y e) : Pair V (a*x + m*y) (b*y) (d*e) where
  room := R.prod P.room
  X := (M ×ˢ P.Y) ∪ (U ×ˢ P.X)
  Y := W ×ˢ P.Y
  left := h.order P
  right := h.outside.prod P.right
  sep :=
    (h.cross.mono Set.Subset.rfl Set.Subset.rfl Set.subset_union_left).fst.split
      (h.cross.mono Set.Subset.rfl Set.Subset.rfl Set.subset_union_right).fst P.sep.snd

theorem step : Step V a m 0 b d := by
  intro x y k P
  rw [zero_mul, zero_add]
  exact ⟨h.push P⟩

/-- Apply the old marker order to a new suffix pair, then permute coordinates. -/
lemma compose {B C : Set S.α} (old : Markers S B C p q) :
    Markers (R.prod S) ((W ×ˢ B) ∪ (M ×ˢ C)) (U ×ˢ C) (b*p + m*q) (a*q) := by
  intro k r s P
  rw [show a*q*r+(b*p+m*q)*s = q*(a*r+m*s)+p*(b*s) by ring]
  convert (old (h.push P)).shuffle using 1
  ext x
  change _ ↔ (x.1.2 ∈ B ∧ x.1.1 ∈ W ∧ x.2 ∈ P.Y) ∨
    x.1.2 ∈ C ∧ ((x.1.1 ∈ M ∧ x.2 ∈ P.Y) ∨ (x.1.1 ∈ U ∧ x.2 ∈ P.X))
  simp only [Set.mem_union, Set.mem_prod]
  tauto

end Upper

/-- A lower triangular step. Its X-transition into the second row
will seed a new mark in both rows at each extension. -/
structure Pivot (V : Global T) (a b c d : ℕ) where
  base : Pair V a c d
  B : Set base.room.α
  order : Markers base.room B base.Y b c

namespace Pivot

def extend (P : Pivot V p q c e)
    (h : Upper R U M W a m b) (g : Upper R W N L b n f) :
    Pivot V (a*p+m*c) (f*q+n*c) (b*c) (d*e) where
  base := h.push P.base
  B := (L ×ˢ P.B) ∪ (N ×ˢ P.base.Y)
  order := g.compose P.order

theorem step (H : Pivot V a b c d) : Step V a 0 c b d := by
  intro x y k P
  rw [zero_mul, add_zero]
  exact ⟨H.base.room.prod P.room, H.base.X ×ˢ P.X, _,
    H.base.left.prod P.left, H.order P, P.sep.snd.union H.base.sep.fst⟩

end Pivot
end Shannon.Five

/-!
## Integer transfer matrices

The fifth entry is the cost. The first four are the matrix entries in row order.
For simultaneous extensions of a lower triangular matrix, both new marks
come from its lower left entry.
-/

namespace Shannon.Five
open Tensor

structure Mat where
  a : ℕ
  b : ℕ
  c : ℕ
  f : ℕ
  cost : ℕ

namespace Mat

def up (a m b d : ℕ) : Mat := ⟨a,m,0,b,d⟩

def mul (L R : Mat) : Mat :=
  ⟨L.a*R.a+L.b*R.c, L.a*R.b+L.b*R.f,
    L.c*R.a+L.f*R.c, L.c*R.b+L.f*R.f, L.cost*R.cost⟩

def rep (M : Mat) : ℕ → Mat
  | 0 => ⟨1,0,0,1,1⟩
  | n+1 => M.mul (M.rep n)

def extend (r m v n l d : ℕ) (P : Mat) : Mat :=
  ⟨r*P.a+m*P.c, 0, v*P.c, l*P.f+n*P.c, d*P.cost⟩

variable {T : Graph} {V : Global T} {L R : Mat}

def Valid (V : Global T) (M : Mat) := Step V M.a M.b M.c M.f M.cost

lemma Valid.mul (hl : Valid V L) (hr : Valid V R) : Valid V (L.mul R) := by
  intro x y d P
  obtain ⟨Q⟩ := hr P
  obtain ⟨S⟩ := hl Q
  simp only [Mat.mul, mul_assoc]
  refine ⟨S.weaken ?_ ?_⟩ <;> exact le_of_eq (by ring)

lemma Valid.rep (h : Valid V L) (n : ℕ) : Valid V (L.rep n) := by
  induction n with
  | zero =>
    intro x y d P
    simp only [Mat.rep, one_mul, zero_mul, add_zero, zero_add]
    exact ⟨P⟩
  | succ _ ih => exact h.mul ih

/-- A lower triangular matrix with the physical data needed for extension. -/
def Lower (V : Global T) (P : Mat) :=
  P.b = 0 ∧ Nonempty (Pivot V P.a P.f P.c P.cost)

lemma Lower.valid (h : Lower V L) : Valid V L := by
  obtain ⟨h,⟨P⟩⟩ := h
  rw [Valid,h]
  exact P.step

lemma Lower.extend {d r m v n l : ℕ} {A : Room V d} {U M W N B : Set A.α}
    (h : Lower V L) (u : Upper A U M W r m v) (w : Upper A W N B v n l) (t : ℕ) :
    Lower V ((Mat.extend r m v n l d)^[t] L) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨_,⟨P⟩⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨rfl,⟨P.extend u w⟩⟩

lemma Valid.impossible (h : Valid V L) (x y : ℕ) (hk : 0 < L.cost) (hx : 0 < x)
    (h₁ : (L.cost+1)*x ≤ L.a*x+L.b*y) (h₂ : (L.cost+1)*y ≤ L.c*x+L.f*y) : False :=
  Step.impossible h hk hx h₁ h₂

end Mat
end Shannon.Five

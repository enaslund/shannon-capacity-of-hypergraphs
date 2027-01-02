module

public import Shannon.Fixed.Coefficients

@[expose] public section

/-! # Parity classes in an even cyclic group -/

namespace Shannon.Dyad

abbrev Flags (n : ℕ) := Space 2 n
variable {q n : ℕ}

lemma card_space (q n : ℕ) [NeZero q] : Fintype.card (Space q n) = q^n := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

def embed (m : ℕ) (u : Flags n) : Space m n := fun i => ((u i).val : ZMod m)

def bottom (q : ℕ) : ZMod (q*2) →+* ZMod 2 := ZMod.castHom (dvd_mul_left 2 q) _

def flag (x : Space (q*2) n) : Flags n := fun i => bottom q (x i)

@[simp] lemma flag_embed (u : Flags n) : flag (embed (q*2) u) = u := by
  ext i
  simp [flag,embed]

lemma flag_even {x y : Space (q*2) n} (h : Even (x-y)) : flag x = flag y := by
  obtain ⟨a,ha⟩ := h
  funext i
  apply sub_eq_zero.mp
  have ht := congrArg (bottom q) (congrFun ha i)
  rw [Pi.sub_apply,Pi.add_apply,map_sub,map_add,← two_mul,
    show (2:ZMod 2) = 0 by decide,zero_mul] at ht
  exact ht

def twiceNat (q a : ℕ) : ZMod (q*2) := ((2*a:ℕ):ZMod (q*2))

lemma twiceNat_eq (a b : ℕ) :
    twiceNat q a = twiceNat q b ↔ (a:ZMod q) = b := by
  unfold twiceNat
  rw [ZMod.natCast_eq_natCast_iff,ZMod.natCast_eq_natCast_iff,Nat.mul_comm q 2]
  exact ⟨Nat.ModEq.mul_left_cancel' (by decide),Nat.ModEq.mul_left' 2⟩

variable [NeZero q]

def twice : Space q n →+ Space (q*2) n where
  toFun x := fun i => twiceNat q (x i).val
  map_zero' := by ext; simp [twiceNat]
  map_add' x y := by
    funext i
    change twiceNat q (x i + y i).val = twiceNat q (x i).val + twiceNat q (y i).val
    rw [show twiceNat q (x i).val + twiceNat q (y i).val =
      twiceNat q ((x i).val + (y i).val) by simp [twiceNat,mul_add],twiceNat_eq]
    simp

lemma twice_inj : Function.Injective (twice (q := q) (n := n)) := by
  intro x y e
  funext i
  simpa using (twiceNat_eq (q := q) (x i).val (y i).val).mp (congrFun e i)

lemma twice_embed (u : Flags n) : twice (embed q u) = embed (q*2) u + embed (q*2) u := by
  funext i
  have h : twiceNat q ((embed q u i).val) = twiceNat q (u i).val :=
    (twiceNat_eq _ _).mpr (ZMod.natCast_zmod_val _)
  exact h.trans (by simp [twiceNat,embed,two_mul])

def assemble (u : Flags n) (x : Space q n) := embed (q*2) u + twice x

lemma flag_assemble (u : Flags n) (x : Space q n) : flag (assemble u x) = u := by
  funext i
  change bottom q (embed (q*2) u i + twiceNat q (x i).val) = u i
  simp only [embed,twiceNat,map_add,map_mul,map_ofNat,map_natCast,Nat.cast_mul,Nat.cast_ofNat,
    ZMod.natCast_zmod_val,show (2:ZMod 2) = 0 by decide,zero_mul,add_zero]

noncomputable def splitEquiv : Flags n × Space q n ≃ Space (q*2) n :=
  Equiv.ofBijective (fun w => assemble w.1 w.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨u,x⟩ ⟨v,y⟩ e
      change assemble u x = assemble v y at e
      have f := congrArg flag e
      rw [flag_assemble,flag_assemble] at f
      subst v
      exact Prod.ext rfl (twice_inj (add_left_cancel e))
    rw [Fintype.card_prod,card_space,card_space,card_space,mul_pow,mul_comm])

lemma assemble_sum (u v : Flags n) (x y z : Space q n) :
    assemble u x + assemble u z = assemble v y + assemble v y ↔
      embed q u + x + z = embed q v + y + y := by
  rw [← (twice_inj (q := q)).eq_iff]
  simp only [map_add,twice_embed,assemble]
  rw [add_add_add_comm (embed _ u) (twice x),add_add_add_comm (embed _ v) (twice y)]
  simp only [add_assoc]

end Shannon.Dyad

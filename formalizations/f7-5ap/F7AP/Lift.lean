module

public import F7AP.Block
public import F7AP.Projection

/-!
# The common scalar inequality

The two maps below take values in exactly 13k + 7 coordinates. On
the nonzero side the six auxiliary coordinates are free. On the
zero side the 3k padding coordinates are free.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Lift

variable {k : ℕ}

def mask (u : U) := marked (Q u)

theorem block_lower : gain 33 x ≤ (Block.model mask).val := by
  have h₁ : gain 33 x ≤ (Block.fixed mask).val := by
    have n : Fintype.card {u // mask u} = 33 := count_marked
    simpa only [n, Nat.cast_ofNat] using Block.contribution mask
  apply h₁.trans
  apply (Block.model mask).score (Block.fixed mask)
    (fun y => Radial.price (Q (Block.body y).1) (Block.flag y))
  intro t h
  obtain ⟨d, hd, he⟩ := Block.step h
  exact (Radial.scored (f := fun i => (Block.body (t i)).1) (d := d)
    hd (fun i => Block.flag (t i)) (fun i => (t i).property.2) he).imp (fun hs => ⟨h, hs⟩)

abbrev NonzeroLetter (k : ℕ) := NZ × (Fin k → Block.Letter mask) × Extra
abbrev ZeroLetter (k : ℕ) := (Fin k → T) × Zero.Letter k

def nonzeroMap (a : NonzeroLetter k) : Ambient k :=
  (a.1.val, fun j => scale a.1 (Block.body (a.2.1 j)), fun j => Block.pad (a.2.1 j), a.2.2)

def zeroMap (a : ZeroLetter k) : Ambient k :=
  (0, Zero.block a.2, a.1, Zero.extra a.2)

theorem nonzero_good (a : NonzeroLetter k) : (nonzeroMap a).1 ≠ 0 ∧ Scalar.Good (nonzeroMap a) := by
  refine ⟨a.1.property, fun _ j => ?_, fun e => (a.1.property e).elim⟩
  change Allowed a.1.val⁻¹ (normal a.1.val⁻¹ (a.1.val⁻¹ • scale a.1 _))
  rw [recover]
  exact allowed _ _ (Block.flag (a.2.1 j)) (a.2.1 j).property

theorem zero_good (a : ZeroLetter k) : (zeroMap a).1 = 0 ∧ Scalar.Good (zeroMap a) :=
  ⟨rfl, fun h => (h rfl).elim, fun _ => Zero.eligible _⟩

theorem nonzero_bound (hk : 0 < k) :
    punctured.val * ((gain 33 x)^k * x^6) ≤ ((space (Ambient k)).pull nonzeroMap).val := by
  let X := (Block.model mask).power k
  have hx := x_pos
  have hg : 0 ≤ gain 33 x :=
    add_nonneg (mul_nonneg (by norm_num) (by positivity)) (by norm_num)
  have hX : (gain 33 x)^k ≤ X.val := by
    rw [show X = (Block.model mask).power k from rfl, Model.power_val _ _ hk]
    exact pow_le_pow_left₀ hg block_lower _
  have hE : (space Extra).val = x^6 :=
    space_val _ (by simp [Extra, U, P, Module.finrank_prod]) (by decide)
  rw [← hE]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hX (space Extra).nonneg).trans (X.prod_le _))
    punctured.nonneg).trans ?_
  apply punctured.substitute (X.prod (space Extra)) ((space (Ambient k)).pull nonzeroMap) Prod.mk
  · intro a b h
    have ht : AP (fun i => nonzeroMap (a i, b i)) := h
    exact ht.fst
  · intro z b h
    have ht : AP (fun i => nonzeroMap (z, b i)) := h
    refine ⟨fun j => ?_, ht.snd.snd.snd⟩
    have hb : AP (fun i => scale z (Block.body ((b i).1 j))) := ht.snd.fst.eval j
    exact hb.unscale.pair (ht.snd.snd.fst.eval j)

theorem zero_bound (hk : 0 < k) :
    x^(3*k) * (x^(10*k) * Zero.mass k) ≤ ((space (Ambient k)).pull zeroMap).val := by
  let X := space (Fin k → T)
  have hX : X.val = x^(3*k) := by
    apply space_val _ _ (by omega)
    simp [T, Module.finrank_pi_fintype, Module.finrank_prod, mul_comm]
  rw [← hX]
  refine (mul_le_mul_of_nonneg_left (Zero.lower hk) X.nonneg).trans
    ((X.prod_le _).trans ?_)
  apply Model.map_le _ _ id
  intro t h
  have ht : AP (fun i => zeroMap (t i)) := h
  exact ⟨ht.snd.snd.fst, ht.snd.fst.pair ht.snd.snd.snd⟩

/-- The normalized bound holds for every positive block count. -/
theorem bound (hk : 0 < k) :
    punctured.val * (gain 33 x / x^13)^k + Zero.mass k / x^6 ≤ x := by
  have hx := x_pos
  have h := (add_le_add (nonzero_bound hk) (zero_bound hk)).trans
    (Scalar.separate nonzeroMap zeroMap nonzero_good zero_good)
  apply le_of_mul_le_mul_right _ (show 0 < x^(13*k) * x^6 by positivity)
  rw [div_pow, ← pow_mul, add_mul, mul_assoc, ← mul_assoc (_ / _),
    div_mul_cancel₀ _ (by positivity)]
  convert h using 1
  · rw [show 13*k = 3*k + 10*k by omega, pow_add]
    field_simp
  · rw [pow_add]
    ring

end Shannon.Five.Lift

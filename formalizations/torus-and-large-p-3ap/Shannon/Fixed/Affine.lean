module

public import Shannon.Fixed.Counts

@[expose] public section

/-! # Testing on a random affine image

A single input is sent to a uniform point. Two inputs are sent to
independent uniform points if their difference has an odd coordinate.
-/

namespace Shannon.Dyad
open Finset
open scoped BigOperators

lemma uniform {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    (f : X → Y) (ha : ∀ x y, f (x+y) = f x + f y) (hs : Function.Surjective f) (g : Y → ℝ) :
    (𝔼 x, g (f x)) = 𝔼 y, g y := by
  have h (y) : (𝔼 x, g (f x + y)) = 𝔼 x, g (f x) := by
    obtain ⟨z,rfl⟩ := hs y
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun x => congrArg g (ha x z).symm
  have k (x) : (𝔼 y, g (f x + y)) = 𝔼 y, g y :=
    Fintype.expect_equiv (Equiv.addLeft (f x)) _ _ (fun _ => rfl)
  have a := expect_comm univ univ (fun x y => g (f x + y))
  simpa only [h,k,Fintype.expect_const] using a.symm

namespace Affine
variable {q n r : ℕ}

abbrev Test (q n r : ℕ) := (Fin r → Space q n) × Space q n

def applyAt (T : Test q n r) (x : Space q r) : Space q n := (∑ i, x i • T.1 i) + T.2

lemma add (x : Space q r) (T U : Test q n r) :
    applyAt (T + U) x = applyAt T x + applyAt U x := by
  simp only [applyAt,Prod.fst_add,Prod.snd_add,Pi.add_apply,smul_add,sum_add_distrib]
  abel

lemma ap (T : Test q n r) (x y : Space q r) :
    applyAt T (y+y-x) = applyAt T y + applyAt T y - applyAt T x := by
  simp only [applyAt,Pi.add_apply,Pi.sub_apply,sub_smul,add_smul,sum_sub_distrib,sum_add_distrib]
  abel

lemma single (x : Space q r) : Function.Surjective (fun T : Test q n r => applyAt T x) :=
  fun a => ⟨(0,a),by simp [applyAt]⟩

lemma some_unit (hq : ∃ h : ℕ, q = 2^h) {x : Space q r} (h : ¬ Even x) :
    ∃ i, IsUnit (x i) := by
  obtain ⟨k,rfl⟩ := hq
  by_contra! hn
  apply h
  have he (i) : Even (x i).val := by
    rcases Nat.even_or_odd (x i).val with e|e
    · exact e
    apply (hn i).elim
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_two_right.mpr e).pow_right k)
  choose a ha using he
  exact ⟨fun i => a i,funext fun i => by
    change x i = ↑(a i) + ↑(a i)
    rw [← Nat.cast_add,← ha,ZMod.natCast_zmod_val]⟩

lemma pair (hq : ∃ h : ℕ, q = 2^h) {x y : Space q r} (h : ¬ Even (x-y)) :
    Function.Surjective (fun T : Test q n r => (applyAt T x,applyAt T y)) := by
  obtain ⟨j,hj⟩ := some_unit hq h
  rw [Pi.sub_apply] at hj
  rintro ⟨a,b⟩
  let d := (x j - y j)⁻¹ • (a-b)
  have hd : (x j - y j) • d = a-b := by
    unfold d
    rw [← mul_smul,ZMod.mul_inv_of_unit _ hj,one_smul]
  let T : Test q n r := (Pi.single j d,b - y j • d)
  have he (z : Space q r) : applyAt T z = z j • d + (b - y j • d) := by
    simp [applyAt,T,Pi.single_apply,smul_ite]
  refine ⟨T,Prod.ext ?_ ?_⟩
  · change applyAt T x = a
    rw [he]
    rw [sub_smul] at hd
    calc
      _ = x j • d - y j • d + b := by abel
      _ = a := by rw [hd,sub_add_cancel]
  change applyAt T y = b
  rw [he]
  abel

end Affine
end Shannon.Dyad

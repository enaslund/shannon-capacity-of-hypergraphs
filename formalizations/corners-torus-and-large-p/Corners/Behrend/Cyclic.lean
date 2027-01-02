module

public import Corners.Grid

/-! # Passing between an integer square and a cyclic group -/

public section
namespace Corners
open Set

lemma group_spec (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ s : Finset (G × G), IsCornerFree (s : Set (G × G)) ∧ groupR G = s.card := by
  apply Nat.sSup_mem (s := {k | ∃ s : Finset (G × G), IsCornerFree (s : Set (G × G)) ∧ k = s.card})
    ⟨0,∅,by simp,rfl⟩
  refine ⟨Fintype.card (G × G),?_⟩
  rintro _ ⟨s,_,rfl⟩
  exact Finset.card_le_univ _

lemma grid_le {N : ℕ} {s : Finset (ℤ × ℤ)}
    (hb : ∀ z ∈ s, z.1 ∈ Icc 1 (N:ℤ) ∧ z.2 ∈ Icc 1 (N:ℤ))
    (h : IsCornerFree (s : Set (ℤ × ℤ))) : s.card ≤ gridR N := by
  let I := Finset.Icc 1 (N:ℤ)
  refine le_csSup (s := {k | ∃ t : Finset (ℤ × ℤ),
    (∀ z ∈ t, z.1 ∈ Icc 1 (N:ℤ) ∧ z.2 ∈ Icc 1 (N:ℤ)) ∧
    IsCornerFree (t : Set (ℤ × ℤ)) ∧ k = t.card}) ⟨(I ×ˢ I).card,?_⟩ ⟨s,hb,h,rfl⟩
  rintro _ ⟨t,ht,_,rfl⟩
  exact Finset.card_le_card fun z hz => Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (ht z hz).1,Finset.mem_Icc.mpr (ht z hz).2⟩

theorem min_eq_cyclic (N : ℕ) [NeZero N] : minR N = groupR (ZMod N) := by
  obtain ⟨s,hs,h⟩ := group_spec (ZMod N)
  let f (x : ZMod N) := (x.val:ℤ) + 1
  have hf (x) : f x ∈ Icc 1 (N:ℤ) := by
    have := ZMod.val_lt x
    simp only [mem_Icc,f]; omega
  have hi : Function.Injective f := fun _ _ e => ZMod.val_injective N
    (by simpa only [f,add_left_inj,Nat.cast_inj] using e)
  let t := s.image (Prod.map f f)
  unfold minR
  apply min_eq_right
  rw [h,← Finset.card_image_of_injective s (hi.prodMap hi)]
  apply grid_le
  · intro z hz
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hf _,hf _⟩
  · let g (x : ℤ) := (x:ZMod N)-1
    have ge (x) : g (f x) = x := by simp [g,f]
    have pre {x y} (h : (x,y) ∈ t) : (g x,g y) ∈ s ∧ f (g x) = x := by
      obtain ⟨⟨a,b⟩,hab,e⟩ := Finset.mem_image.mp h
      change (f a,f b) = (x,y) at e
      cases e
      simp [ge,hab]
    rintro x y u v ⟨h₁,h₂,h₃,e⟩
    have a : g x + g v = g u + g y := by
      have he := congrArg (fun z : ℤ => (z : ZMod N)) e
      simp only [Int.cast_add] at he
      unfold g
      rw [sub_add_sub_comm,he,sub_add_sub_comm]
    have k := hs (x₁ := g x) (y₁ := g y) (x₂ := g u) (y₂ := g v)
      ⟨(pre h₁).1,(pre h₂).1,(pre h₃).1,a⟩
    exact (pre h₁).2.symm.trans ((congrArg f k).trans (pre h₃).2)

theorem minR_pos (N : ℕ) [NeZero N] : 0 < minR N := by
  rw [min_eq_cyclic]
  have h := le_groupR (s := ({(0,0)} : Finset (ZMod N × ZMod N))) (by simp)
  exact Nat.succ_le_iff.mp (by simpa using h)

theorem minR_le (N : ℕ) [NeZero N] : minR N ≤ N^2 := by
  rw [min_eq_cyclic]
  obtain ⟨s,_,h⟩ := group_spec (ZMod N)
  rw [h]
  simpa [ZMod.card,sq] using Finset.card_le_univ s

end Corners

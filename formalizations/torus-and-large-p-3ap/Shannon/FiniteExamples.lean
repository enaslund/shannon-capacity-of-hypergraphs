module

public import Shannon.IntervalExample
public import Shannon.Lists

@[expose] public section

/-!
# One-dimensional orders and midpoints
-/

namespace Shannon
open Finset

lemma OrderedList.half {m d n : ℕ} [NeZero m] (hm : Odd m) (h : OrderedList m d n) :
    2*n ≤ m^d+1 := by
  obtain ⟨w,hw,ho⟩ := h
  let s := univ.image w
  have H : Reducible (s : Set (Fin d → ZMod m)) := by
    intro F hF hn
    have hex (x : F) : ∃ i, w i = x.val := by
      obtain ⟨i,_,e⟩ := mem_image.mp (show x.val ∈ s from hF x.property)
      exact ⟨i,e⟩
    choose a ha using hex
    have : Nonempty F := hn.to_subtype
    obtain ⟨y,_,hy⟩ := exists_min_image univ a univ_nonempty
    refine ⟨y,y.property,fun x hx z hz he => ?_⟩
    let u : F := ⟨x,hx⟩
    let v : F := ⟨z,hz⟩
    have e : w (a u) + w (a v) = w (a y) + w (a y) := by
      rw [ha,ha,ha]
      exact he
    rcases ho _ _ _ e with h | h | ⟨h,k⟩
    · exact ((hy u (mem_univ _)).not_gt h).elim
    · exact ((hy v (mem_univ _)).not_gt h).elim
    · exact (ha u).symm.trans ((congrArg w (h.trans k)).trans (ha v))
  simpa [s,card_image_of_injective _ hw] using H.half_grid hm s

theorem line_size {m n : ℕ} [NeZero m] (hm : Odd m) :
    OrderedList m 1 n ↔ 2*n ≤ m+1 := by
  refine ⟨fun h => by simpa using h.half hm, fun hn => ?_⟩
  let w : Fin n → Fin 1 → ZMod m := fun i _ => i.val
  have ev (i : Fin n) : (w i 0).val = i.val := by
    rw [show w i 0 = (i.val : ZMod m) from rfl,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  refine ⟨w,fun i j e => Fin.ext ((ev i).symm.trans
    ((congrArg ZMod.val (congrFun e 0)).trans (ev j))),?_⟩
  intro i j k he
  have h := congrArg ZMod.val (show (i.val : ZMod m) + k.val = j.val + j.val from congrFun he 0)
  rw [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : i.val+k.val < m),Nat.mod_eq_of_lt (by omega : j.val+j.val < m)] at h
  omega

theorem every_midpoint (a : ZMod 101) :
    ∀ y ∈ arc 101 59 a, ∃ x ∈ arc 101 59 a, ∃ z ∈ arc 101 59 a, x ≠ z ∧ x+z = y+y := by
  rintro _ ⟨i,rfl⟩
  have hex : ∃ j k : Fin 59, j.val ≠ k.val ∧ (j.val+k.val)%101 = (i.val+i.val)%101 := by
    by_cases h : i.val = 0
    · exact ⟨50,51,by simp [h]⟩
    by_cases hh : i.val = 58
    · exact ⟨7,8,by simp [hh]⟩
    exact ⟨⟨i.val-1, by omega⟩,⟨i.val+1,by omega⟩,by simp only; omega⟩
  obtain ⟨j,k,h,e⟩ := hex
  refine ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,?_,?_⟩
  · intro eq
    have q := congrArg ZMod.val (add_left_cancel eq)
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : j.val < 101),
      Nat.mod_eq_of_lt (by omega : k.val < 101)] at q
    exact h q
  · rw [add_add_add_comm, add_add_add_comm a (i.val : ZMod 101)]
    congr 1
    apply ZMod.val_injective
    rwa [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast]

end Shannon

module

public import Shannon.Flags
public import Shannon.Target

@[expose] public section

/-!
# The binary point system including the origin

At positive origin weight the repeated triples (x,x,0) matter. The
relation records them for all values of the parameter.
-/

noncomputable section
namespace Shannon.Target.Points

open Tensor Flags

def model (m : ℕ) : Model (Fin m → F) :=
  ⟨fun x y z => (x = y ∧ y = z) ∨ x+y+z = 0,fun _ => .inl ⟨rfl,rfl⟩⟩

def w (m : ℕ) (t : ℝ) (x : Fin m → F) : ℝ := if x = 0 then t else 1

def price (V : Global cap) (m : ℕ) (t : ℝ) := (model m).price V (w m t)

lemma w_pos {m : ℕ} (hm : 0 < m) (t : ℝ) : ∃ x, 0 < w m t x := by
  have hn : (fun _ : Fin m => (1 : F)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h ⟨0,hm⟩)
  exact ⟨fun _ => 1,by rw [w,ite_eq_right hn]; norm_num⟩

lemma at_least_one (V : Global cap) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    1 ≤ price V m t := by
  have hn : (fun _ : Fin m => (1 : F)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h ⟨0,hm⟩)
  unfold price
  simpa only [w,ite_eq_right hn] using (model m).lower V (w m t) (fun _ => 1)

end Shannon.Target.Points
end

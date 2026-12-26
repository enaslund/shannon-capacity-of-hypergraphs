module

public import Shannon.EdgeBinary
public import Shannon.EdgeMasks

@[expose] public section

/-!
# Adaptive signed-edge splits in a product host

For every subtree the realized price is at least `1 + a*c`.
The positive leaves pay for the constant term and the optional centres
pay for the coefficient `c`.
-/

noncomputable section
namespace Shannon.Edge

open Tensor Target Region

variable {V : Global cap} {g : Grid}

private lemma merge {H : Host Cell} (he : H.H = weak) {p q r : Cell → Prop}
    {a b : ℝ} {s : Bool} (A : Has V H p a) (B : Has V H q b)
    (left : ∀ x, p x → r x) (right : ∀ x, q x → r x)
    (ha : Avoid p q) (hb : s = false → Avoid q p) :
    Has V H r (gate V s a b) := by
  refine Region.pair A B left right ?_
  intro i j k x y z hx hy hz h
  rw [he] at h
  cases s <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
      | unfold Region.split S2; decide
      | exact False.elim (ha x y z hx hy hz h)
      | exact False.elim (ha y x z hy hx hz h.xy)
      | exact False.elim (ha z x y hz hx hy h.yz.xy)
      | exact False.elim (hb rfl x y z hx hy hz h)
      | exact False.elim (hb rfl y x z hy hx hz h.xy)
      | exact False.elim (hb rfl z x y hz hx hy h.yz.xy)

variable (d : Contacts V g) (ids : ℕ → ℕ) (a : ℝ)

def scalar (i : ℕ) (m : Mask) := if i ∈ m then d.X (ids i) else d.Y (ids i)
def mass (P : Mask) (x : Cell) :=
  (∏ i ∈ P,scalar d ids i x.1) * (if x.2 = 0 then a else 1)
def host (P : Mask) : Host Cell := ⟨weak,mass d ids a P⟩

def Earn (P : Mask) (s : Bool) (C : Centers) (c : ℝ) :=
  Has V (host d ids a P) (allowed P s C) (1+a*c)

lemma empty (s : Bool) : Earn d ids a ∅ s ∅ 0 := by
  refine point (x := (∅,color s ∅)) ⟨Finset.empty_subset _,.inr rfl⟩ (by simp) ?_
  simp [host,mass,color_ne]

variable {d ids a} {P : Mask} {s : Bool} {C D : Centers} {i : ℕ} {c e : ℝ}

private lemma left (hi : i ∉ P) (h : Earn d ids a P (!s) C c) :
    Has V (host d ids a (insert i P)) (first P s C i) (d.X (ids i)*(1+a*c)) := by
  refine Has.scaled h (d.xp _) (extend i) (fun x hx => ⟨x,hx,rfl⟩)
    (fun _ _ _ hx hy hz => within_first hx.1 hy.1 hz.1 hi) ?_
  intro x _
  have he : (∏ j ∈ P, scalar d ids j (insert i x.1)) =
      (∏ j ∈ P, scalar d ids j x.1) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [scalar,hn]
  simp only [host,mass,extend,Finset.prod_insert hi,he,mul_assoc]
  simp [scalar]

private lemma right (hi : i ∉ P) (h : Earn d ids a P s D e) :
    Has V (host d ids a (insert i P)) (allowed P s D) (d.Y (ids i)*(1+a*e)) := by
  refine Has.scaled h (d.yp _) id (fun _ hx => hx) (fun _ _ _ _ _ _ hr => hr) ?_
  intro x hx
  simp [host,mass,Finset.prod_insert hi,scalar,show i ∉ x.1 from fun t => hi (hx.1 t),mul_assoc]

private lemma center_value (ha : 0 < a) (hi : i ∉ P) :
    Has V (host d ids a (insert i P)) (fun x => x = center i)
      (d.X (ids i)*(∏ j ∈ P,d.Y (ids j))*a) := by
  refine point rfl (mul_pos (mul_pos (d.xp _) (Finset.prod_pos (fun _ _ => d.yp _))) ha) ?_
  have he : (∏ j ∈ P,scalar d ids j {i}) = (∏ j ∈ P,d.Y (ids j)) := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [scalar,hn]
  simp only [host,mass,center,Finset.prod_insert hi,he]
  simp [scalar]

private lemma eval_split (d : Contacts V g) (j : ℕ) {c e a z : ℝ}
    (hx : 0 < d.X j*(1+a*c)) (hy : 0 < d.Y j*(1+a*e)+z*a) :
    1+a*(p g j*c + q g j*e + q g j/d.Y j*z) ≤
      gate V true (d.X j*(1+a*c)) (d.Y j*(1+a*e)+z*a) := by
  simp only [gate,ite_true,← ordered_value V _ _ hy]
  refine le_trans ?_ (d.support j _ _ hx.le hy.le)
  apply le_of_eq
  have hr : p g j / d.X j * d.X j = p g j := div_mul_cancel₀ _ (d.xp j).ne'
  have hs : q g j / d.Y j * d.Y j = q g j := div_mul_cancel₀ _ (d.yp j).ne'
  rw [← mul_assoc,hr,mul_add (q g j / _),← mul_assoc,hs]
  linear_combination -(total g j)

lemma plain (hi : i ∉ P) (hc : Earn d ids a P (!s) C c)
    (he : Earn d ids a P s D e) (ha : 0 < 1+a*(p g (ids i)*c + q g (ids i)*e)) :
    Earn d ids a (insert i P) s (joined i C D) (p g (ids i)*c + q g (ids i)*e) := by
  have H := left hi hc
  have J := right hi he
  have HJ : Has V _ (allowed (insert i P) s (joined i C D)) (gate V true _ _) :=
    merge rfl H J (fun _ => first_allowed hi) (fun _ => second_allowed)
      (avoid_first hi) (by simp)
  obtain ⟨_,X,hX,F⟩ := HJ
  refine ⟨ha,X,le_trans ?_ hX,F⟩
  simpa only [mul_zero,zero_mul,add_zero] using
    eval_split d (ids i) (z := 0) (e := e) H.pos (by simpa using J.pos)

lemma mark (hi : i ∉ P) (hd : Disjoint C D) (hc : Earn d ids a P (!s) C c)
    (he : Earn d ids a P s D e) (h : 0 < a)
    (ha : 0 < 1+a*(p g (ids i)*c + q g (ids i)*e +
      q g (ids i)/d.Y (ids i)*(d.X (ids i)*(∏ j ∈ P,d.Y (ids j))))) :
    Earn d ids a (insert i P) s (insert ({i} : Mask) (joined i C D))
      (p g (ids i)*c + q g (ids i)*e +
        q g (ids i)/d.Y (ids i)*(d.X (ids i)*(∏ j ∈ P,d.Y (ids j)))) := by
  have H := left hi hc
  have J := right hi he
  have K := center_value (d := d) (ids := ids) h hi
  have JK : Has V _ (fun x => allowed P s D x ∨ x = center i) (gate V false _ _) :=
    merge rfl J K (fun _ => Or.inl) (fun _ => Or.inr)
      (avoid_double_center hi) (fun _ => avoid_center hi)
  let r := allowed (insert i P) s (insert ({i} : Mask) (joined i C D))
  have HJK : Has V _ r (gate V true _ _) := merge rfl H JK
    (fun _ hx => more_allowed (first_allowed hi hx))
    (fun _ hx => hx.elim (fun h' => more_allowed (second_allowed h'))
      (fun h' => h'.symm ▸ center_allowed))
    (avoid_with_center hi hd) (by simp)
  obtain ⟨_,X,hX,F⟩ := HJK
  exact ⟨ha,X,(eval_split d (ids i) H.pos (add_pos J.pos K.pos)).trans hX,F⟩

end Shannon.Edge
end

module

public import Shannon.AdmLayout

@[expose] public section

/-!
# Binary steps for the four parity classes

An appended factor (1,0,h/λ) leaves the empty class unchanged. The even
class, and its union with the empty class, gain h times the odd class.
The odd class gains h times the even class and h/λ times the empty class.
The same estimates apply if the shorter strings use different partitions
at each step.
-/

noncomputable section
namespace Shannon.Adm.Partition
open Tensor Region Finset

variable {V : Global adm} {w : Assignment}

lemma empty_class (V : Global adm) (w : Assignment) :
    Class V w ∅ 0 1 := by
  refine Can.point (x := fun _ => 0) ?_ zero_le_one ?_
  · simp [part,colour,vacant]
  · simp [space]

namespace Pulse

private def slope (V : Global adm) : Prices ℝ :=
  ⟨(·+·),fun _ a b => b + lam V*a,fun _ _ _ _ => 0,fun _ _ _ _ _ => 0⟩

private theorem slope_ok (V : Global adm) : Honest V (slope V) :=
  ⟨(exact_honest V).plus,
   fun _ _ _ ha hb => ⟨add_nonneg hb (mul_nonneg (lam_pos V).le ha),S_est V ha hb⟩,
   fun _ _ _ _ _ _ _ => ⟨le_rfl,Target.signed.nonneg V _⟩,
   fun _ _ _ _ _ _ _ _ _ => ⟨le_rfl,evenModel.nonneg V _⟩⟩

private def levels (a b c d : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => 0

private lemma levels_ok {s : Mask} {a b c d : ℝ}
    (ha : Class V w s 0 a) (hb : Class V w s 1 b)
    (hc : Class V w s 2 c) (hd : Class V w s 3 d) (j : ℕ) :
    Class V w s j (levels a b c d j) := by
  match j with
  | 0 => exact ha
  | 1 => exact hb
  | 2 => exact hc
  | 3 => exact hd
  | k+4 => exact Or.inl rfl

lemma column_nn (V : Global adm) {h : ℝ} (hh : 0 ≤ h) :
    Nonneg ![1,0,h*(lam V)⁻¹] := by
  intro i
  fin_cases i
  · exact zero_le_one
  · exact le_rfl
  · exact mul_nonneg hh (inv_nonneg.mpr (lam_pos V).le)

private theorem append {s : Mask} {i : ℕ} {a b c d h : ℝ}
    (e : i ∉ s) (hw : w i = ![1,0,h*(lam V)⁻¹]) (hh : 0 ≤ h)
    (ha : Class V w s 0 a) (hb : Class V w s 1 b)
    (hc : Class V w s 2 c) (hd : Class V w s 3 d) :
    Class V w (insert i s) 0 a ∧
    Class V w (insert i s) 1 (b + h*c) ∧
    Class V w (insert i s) 2 (c + h*((lam V)⁻¹*a+b)) ∧
    Class V w (insert i s) 3 (d + h*c) := by
  have hp := initial_point V (w := w) (j := i) (hw.symm ▸ column_nn V hh)
  rw [hw] at hp
  have hy := levels_ok (V := V) (w := w) (s := {i})
    (a := 1) (b := 0) (c := h*(lam V)⁻¹) (d := 0) (hp 0) (Or.inl rfl) (hp 2) (Or.inl rfl)
  have build := @combine_classes _ V w s {i} (slope V) (levels a b c d)
    (levels 1 0 (h*(lam V)⁻¹) 0)
  have run (j : ℕ) (T : Tree) (ht : classCheck j T = true) :=
    build (j := j) (T := T) (by simpa using e) (slope_ok V) (levels_ok ha hb hc hd) hy ht
  rw [union_singleton] at run
  have hl := (lam_pos V).ne'
  refine ⟨?_,?_,?_,?_⟩
  · have p := run 0 (.leaf 0) (by decide +kernel)
    change Class _ _ _ _ (a*1) at p
    rwa [mul_one] at p
  · have p := run 1 (.pair true 0 (.leaf 12) (.leaf 5)) (by decide +kernel)
    change Class _ _ _ _ (b*1 + lam V*(c*(h*(lam V)⁻¹))) at p
    convert p using 1
    field_simp
  · have p := run 2 (.pair true 0 (.leaf 7) (.pair false 0 (.leaf 10) (.leaf 2)))
      (by decide +kernel)
    change Class _ _ _ _ (c*1 + a*(h*(lam V)⁻¹) + lam V*(b*(h*(lam V)⁻¹))) at p
    convert p using 1
    field_simp
    ring
  · have p := run 3 (.pair true 0 (.leaf 12) (.leaf 15)) (by decide +kernel)
    change Class _ _ _ _ (d*1 + lam V*(c*(h*(lam V)⁻¹))) at p
    convert p using 1
    field_simp


end Pulse

lemma IndexedClass.nonneg {u : Timings} {s : Layout} {i : ℕ} {x : ℝ} (h : IndexedClass V u w s i x) :
    0 ≤ x := by
  obtain ⟨f,rfl,h⟩ := h
  exact s.average_nn _ fun m => Can.nonneg (h m)

lemma IndexedClass.le {u : Timings} {s : Layout} {i : ℕ} {x z : ℝ} (h : IndexedClass V u w s i x)
    (hz : 0 ≤ z) (he : z ≤ x) : IndexedClass V u w s i z := by
  rcases (hz.trans he).eq_or_lt with h0|hp
  · rw [hz.antisymm (he.trans h0.ge) |>.symm]
    exact .zero
  obtain ⟨f,hf,h⟩ := h
  have e := div_nonneg hz hp.le
  have k := (div_le_one hp).mpr he
  refine ⟨fun m => z/x*f m,?_,fun m => ?_⟩
  · rw [Layout.average_mul,hf,div_mul_cancel₀ z hp.ne']
  · have g := Can.nonneg (h m)
    exact Can.le (h m) (mul_nonneg e g) (mul_le_of_le_one_left g k)

namespace Pulse

variable {s : Layout} {u : Timings} {t j i : ℕ} {x a b c : ℝ}

structure Step (V : Global adm) (w : Assignment) (u : Timings) (s : Layout) (t j : ℕ) : Prop where
  plain : s.tail = none
  valid : Valid V t (u t)
  coeff : j < 10
  place : ∀ i, w (pin t i) = ![1,0,(u t).h*(lam V)⁻¹]

namespace Step

private lemma advance (p : Step V w u s t j) (hx : IndexedClass V u w s i x)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m)
    (move : ∀ m y, Class V w ((s.place t j).group m) i y →
      Class V w (insert (pin t m) ((s.place t j).group m)) i (y+(u t).h*f m)) :
    IndexedClass V u w (s.place t j) i (weight t j*x+(u t).avg t (j+1) f) := by
  have he := (u t).lower t p.valid p.coeff hx.nonneg
  have hg : ∀ m, Class V w ((s.place t j).group m) i (x+(u t).upto f m) := by
    intro m
    induction m with
    | zero =>
      change Class _ _ (s.ordinary ∪ pins t 0) _ _
      simpa [pins,Span.upto] using hx.plain p.plain
    | succ m ih =>
      have g := move m _ ih
      change Class _ _ (s.ordinary ∪ pins t (m+1)) _ _
      rw [pins_step,union_insert]
      simpa only [Span.upto,sum_range_succ,mul_add,← add_assoc] using! g
  have g : IndexedClass V u w (s.place t j) i ((u t).avg t j (fun _ => x)+(u t).avg t (j+1) f) :=
    ⟨_,(u t).avg_add t j (fun _ => x) ((u t).upto f),hg⟩
  exact g.le (add_nonneg (mul_nonneg (weight_nn t j) hx.nonneg) ((u t).avg_nn _ _ hf))
    (add_le_add_left he _)

private lemma fresh (s : Layout) (t j m : ℕ) : pin t m ∉ (s.place t j).group m := by
  change pin t m ∉ s.ordinary ∪ pins t m
  simp [s.even_pin,pin_fresh]

lemma empty (p : Step V w u s t j) (hx : IndexedClass V u w s 0 x) :
    IndexedClass V u w (s.place t j) 0 (weight t j*x) := by
  have g := p.advance hx (fun _ => 0) (fun _ => le_rfl) (by
    intro m y h
    simpa using (append (fresh s _ _ _) (p.place m) (u t).nn h
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).1)
  simpa [(u t).avg_zero] using g

lemma even (p : Step V w u s t j) (hx : IndexedClass V u w s 1 x)
    (hc : IndexedClass V u w (s.place t (j+1)) 2 c) :
    IndexedClass V u w (s.place t j) 1 (weight t j*x+c) := by
  obtain ⟨f,rfl,h⟩ := hc
  refine p.advance hx f (fun m => Can.nonneg (h m)) ?_
  intro m y hy
  exact (append (fresh s t j m) (p.place m) (u t).nn (Or.inl rfl) hy
    (h m) (Or.inl rfl)).2.1

lemma odd (p : Step V w u s t j) (hx : IndexedClass V u w s 2 x)
    (ha : IndexedClass V u w (s.place t (j+1)) 0 a) (hb : IndexedClass V u w (s.place t (j+1)) 1 b) :
    IndexedClass V u w (s.place t j) 2 (weight t j*x+((lam V)⁻¹*a+b)) := by
  obtain ⟨f,rfl,h⟩ := ha
  obtain ⟨g,rfl,k⟩ := hb
  have e := p.advance hx (fun m => (lam V)⁻¹*f m+g m)
    (fun m => add_nonneg (mul_nonneg (inv_nonneg.mpr (lam_pos V).le)
      (Can.nonneg (h m))) (Can.nonneg (k m)))
    (fun m y hy => (append (fresh s t j m) (p.place m) (u t).nn (h m) (k m) hy (Or.inl rfl)).2.2.1)
  rw [Span.avg_add,Span.avg_mul] at e
  exact e

lemma both (p : Step V w u s t j) (hx : IndexedClass V u w s 3 x)
    (hc : IndexedClass V u w (s.place t (j+1)) 2 c) :
    IndexedClass V u w (s.place t j) 3 (weight t j*x+c) := by
  obtain ⟨f,rfl,h⟩ := hc
  refine p.advance hx f (fun m => Can.nonneg (h m)) ?_
  intro m y hy
  exact (append (fresh s t j m) (p.place m) (u t).nn (Or.inl rfl) (Or.inl rfl)
    (h m) hy).2.2.2

end Step
end Pulse
end Shannon.Adm.Partition
end

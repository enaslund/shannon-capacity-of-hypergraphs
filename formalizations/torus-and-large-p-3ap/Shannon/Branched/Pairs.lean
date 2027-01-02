module

public import Shannon.Branched.Reserve

@[expose] public section

/-!
# Averaging over a bin

Choose two reflected widths with at most the mean price. In the
endpoint calculation the convex contribution is charged at the centre.
For a middle the chord between the two ends of the bin suffices.
-/

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral

namespace Bin

def area (p : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, p t

def twice (p : ℝ → ℝ) (x : ℝ) := area p x + area p (1-x)

lemma chord {p : ℝ → ℝ} (h : Antitone p) {a b u v : ℝ}
    (ha : a ≤ u) (hb : u ≤ b) (hs : a+b=u+v) :
    area p a + area p b ≤ area p u + area p v := by
  have ht : Antitone (fun x => p (x+(v-a))) := fun _ _ h' => h (by linarith)
  have hi := integral_mono_on_of_le_Ioo (μ := volume) ha ht.intervalIntegrable h.intervalIntegrable
    (fun x _ => h (by linarith : x ≤ x+(v-a)))
  rw [integral_comp_add_right,add_sub_cancel,show u+(v-a)=b by linarith] at hi
  have add (s t) : area p s + (∫ x in s..t, p x) = area p t :=
    integral_add_adjacent_intervals h.intervalIntegrable h.intervalIntegrable
  linarith only [hi,add a u,add v b]

lemma chord_pair {p : ℝ → ℝ} (h : Antitone p) {a b u v : ℝ}
    (ha : a ≤ u) (hb : u ≤ b) (hs : a+b=u+v) :
    twice p a + twice p b ≤ twice p u + twice p v := by
  unfold twice
  linarith only [chord h ha hb hs,chord h (a := 1-b) (b := 1-a) (u := 1-u) (v := 1-v)
    (by linarith) (by linarith) (by linarith)]

def extra (p : ℝ → ℝ) (c e : ℝ) :=
  max 0 ((∫ t in 2-3/5*e..2, p t) + e*(c - 3/5))

lemma convex_extra {p : ℝ → ℝ} (h : Antitone p) {u v e : ℝ} (hs : u+v=2*e) (c : ℝ) :
    2*extra p c e ≤ extra p c u + extra p c v := by
  have hc : area p (2-3/5*u) + area p (2-3/5*v) ≤ 2 * area p (2-3/5*e) := by
    rcases le_total u v with hu|hu
    · linarith only [chord h (a := 2-3/5*v) (b := 2-3/5*u) (u := 2-3/5*e) (v := 2-3/5*e)
        (by linarith) (by linarith) (by linarith)]
    linarith only [chord h (a := 2-3/5*u) (b := 2-3/5*v) (u := 2-3/5*e) (v := 2-3/5*e)
      (by linarith) (by linarith) (by linarith)]
  have hd (x) : (∫ t in 2-3/5*x..2, p t) = area p 2 - area p (2-3/5*x) := by
    rw [eq_sub_iff_add_eq',area,area]
    exact integral_add_adjacent_intervals h.intervalIntegrable h.intervalIntegrable
  unfold extra
  simp_rw [hd]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply max_le (by rw [mul_zero]; positivity)
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  nlinarith only [hc,congrArg (· * (c-3/5)) hs]

variable [regime : Policy] (V : Prices) {l h : ℝ}

def price (l h : ℝ) := 1 + (∫ t in l..h, bonus V t)/(h-l)

lemma slope_price (hl : 0 < l) (hgap : l < h) (hh : h ≤ 0.4) :
    1 + (l+h)/2*saved V ≤ price V l h := by
  have hi := integral_mono_on_of_le_Ioo (μ := volume) hgap.le
    (intervalIntegrable_id.mul_const (saved V)) (bonus_mono V).intervalIntegrable
    (fun x hx => show x*saved V ≤ bonus V x by
      have hp := hl.trans hx.1
      unfold bonus
      linarith only [mul_le_mul_of_nonneg_left (saved_le V) hp.le,
        slope V hp (by linarith [hx.2]),V.band_value (q := 1+x) le_rfl])
  rw [intervalIntegral.integral_mul_const,integral_id] at hi
  apply add_le_add le_rfl
  rw [le_div_iff₀ (by linarith : 0 < h-l)]
  linarith

lemma select (hgap : l < h) :
    ∃ f ∈ Ioo l h, ∃ g ∈ Ioo l h, f+g=l+h ∧
      2*V.val (interval f)+2*V.val (interval g) ≤ 2*price V l h := by
  have hi := bonus_mono V
  have hx : Antitone (fun x => bonus V (l+h-x)) := fun _ _ h' => hi (by linarith)
  by_contra! h'
  have ht := intervalIntegral_pos_of_pos_on
    ((hi.intervalIntegrable.add hx.intervalIntegrable).sub
      (intervalIntegrable_const (c := 2*((∫ t in l..h, bonus V t)/(h-l)))))
    (fun x hxx => by
      have hy := h' x hxx (l+h-x) ⟨by linarith [hxx.2],by linarith [hxx.1]⟩ (by ring)
      unfold price bonus at hy
      unfold bonus
      linarith only [hy,V.band_value (q := 1+x) le_rfl,V.band_value (q := 1+(l+h-x)) le_rfl])
    hgap
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable.add hx.intervalIntegrable)
      intervalIntegrable_const,
    intervalIntegral.integral_add hi.intervalIntegrable hx.intervalIntegrable,
    integral_comp_sub_left,add_sub_cancel_right,add_sub_cancel_left,
    intervalIntegral.integral_const,smul_eq_mul] at ht
  have hd := sub_pos.mpr hgap
  field_simp at ht
  linarith
end Bin

variable [regime : Policy] {V : Prices} (P : Probe V)

/-- Stop outside the active range. At the right endpoint keep the
test, so the continuous model can be evaluated at the last knot. -/
def patch : Probe V where
  base := P.base
  op := P.op
  pos := P.pos
  sets b := {x | 0 < flip b x.1 ∧
    (x ∈ P.sets b ∨ len b < flip b x.1 ∧ x.2 ∈ P.base.support)}
  opens b := by
    have hc : Continuous (fun x : ℝ × P.base => flip b x.1) := by unfold flip; split <;> fun_prop
    exact (isOpen_lt continuous_const hc).inter ((P.opens b).union
      ((isOpen_lt continuous_const hc).inter (P.op.preimage continuous_snd)))
  sub b x h := Or.elim h.2 (P.sub b _) And.right
  mixed := by
    intro s u t _ _ _ h a b c
    simp only [flip,len,Bool.false_eq_true,ite_false,ite_true,mem_ofPred_eq] at a b c
    exact P.mixed h (by grind) (by grind) (by grind)

lemma patch_le {b x} (h : 0 < x) :
    P.earn b (flip b x) ≤ P.patch.earn b (flip b x) := by
  apply div_le_div_of_nonneg_right _ P.pos.le
  apply V.pay_mono (P.part_open _ _).measurableSet (P.patch.part_open _ _).measurableSet
  exact fun _ hy => ⟨by cases b <;> simp [flip,h],Or.inl hy⟩

lemma patch_one {b x} (h : len b < x) : P.patch.earn b (flip b x) = 1 := by
  have hx : 0 < x := lt_trans (by cases b <;> norm_num [len]) h
  have he : P.patch.part b (flip b x) = P.patch.base.support := by
    ext t
    refine ⟨P.patch.sub b _,fun ht => ⟨?_,Or.inr ⟨?_,ht⟩⟩⟩ <;>
      cases b <;> simpa [flip,len] using by first | exact hx | exact h
  rw [earn,he,V.pay_full,div_self P.patch.pos.ne']


namespace Bin

def income (l h c : ℝ) (b : Bool) (p : ℝ → ℝ) :=
  if b then (twice p l + twice p h)/2
  else area p 1 + extra p c ((l+h)/2)

theorem read (M : Mix V) {l h : ℝ} (hl : 0 < l) (hgap : l < h) (hh : h ≤ 0.4) :
    ∃ R : Mix V, ∀ b s (p : ℝ → ℝ), Antitone p → (∀ t, p t ∈ Icc (0:ℝ) 1) →
      (∀ t, p t ≤ M.value b (s-flip b t)) →
      income l h (saved V) b p ≤ price V l h * R.value b s := by
  obtain ⟨u,hu,v,hv,hs,hc⟩ := select V hgap
  have hu₀ := hl.trans hu.1
  have hu₁ := hu.2.le.trans hh
  have hv₀ := hl.trans hv.1
  have hv₁ := hv.2.le.trans hh
  let L := M.map (fun P => P.expanded hu₀ hu₁)
  let R := M.map (fun P => P.expanded hv₀ hv₁)
  have hp : 0 < 2*V.val (interval u) := by linarith [V.interval_lower hu₀.le]
  have hq : 0 < 2*V.val (interval v) := by linarith [V.interval_lower hv₀.le]
  refine ⟨L.join R hp hq,fun b s p ha hb hd => ?_⟩
  have hs' : u+v=2*((l+h)/2) := by linarith
  have hsum := (L.join_val R hp hq b s).symm.le.trans
    (mul_le_mul_of_nonneg_left hc ((L.join R hp hq).vnonneg b s))
  cases b
  · have h₁ : area p 1 + extra p (saved V) u ≤ 2*V.val (interval u)*L.value false s :=
      expanded_payment hu₀ hu₁ ha hb hd
    have h₂ : area p 1 + extra p (saved V) v ≤ 2*V.val (interval v)*R.value false s :=
      expanded_payment hv₀ hv₁ ha hb hd
    simp only [income,Bool.false_eq_true,ite_false]
    linarith only [hsum,h₁,h₂,convex_extra ha hs' (saved V)]
  have aux (w : ℝ) (hw : 0 < w) (hw' : w ≤ 0.4) :
      twice p w ≤ 2*V.val (interval w)*(M.map (fun P => P.expanded hw hw')).value true s := by
    apply le_trans _ (M.avg_regular hw hw' true s)
    exact add_le_add (integral_mono_on_of_le_Ioo hw.le ha.intervalIntegrable
      (M.local_int true s _ _) fun t _ => hd t)
      (integral_mono_on_of_le_Ioo (by linarith) ha.intervalIntegrable
        (M.local_int true s _ _) fun t _ => hd t)
  simp only [income,ite_true]
  unfold L R at hsum
  linarith only [hsum,chord_pair ha hu.1.le hu.2.le hs.symm,aux u hu₀ hu₁,aux v hv₀ hv₁]

end Bin
end
end Shannon.Probe


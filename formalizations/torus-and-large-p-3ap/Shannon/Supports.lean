module

public import Shannon.Demands

@[expose] public section

/-!
# Supports of the recursive families

Only the sum condition is imposed on a support. Different subsets
of it can use different comparison rules when their prices are
estimated. This separates compatibility of the rows from the choice
of an order within each row.
-/

namespace Shannon.Row.Law
noncomputable section
open Set Shannon.Tree

variable (p e : Law) (H G F : Family)

/-- One ordinary digit, or a digit which could be the exceptional
summand and has to handle a demand on the second position. -/
def admissible (x r : ℝ) (Y : Tree) :=
  (p.move r Y ∈ F r ∧
    (r < e.A x + 3*e.d → p.Leg H F r (e.Φ x r) (p.move r Y))) ∨
  (e.A x + 1 < r ∧
    (r-1 < e.A x + 3*e.d → p.Covers H F r (p.C-e.Φ x (r-1)) (p.move r Y)))

structure Spot (x r : ℝ) (X : Tree) : Prop where
  atHead : head X = angle r
  range : r ∈ Ioo (e.A x) (e.b x)
  bottom : -1/2 < r
  test : e.charge G x r (branch false X)
  use : p.admissible e H F x r (branch true X)

def step : Family :=
  fun q => {X | ∃ x ≤ q, ∃ r, p.Spot e H G F x r X}

variable {p e H G F} {x y z r s t : ℝ} {X Y Z : Tree}

lemma sum_b (h : x+y+z ≤ 0) :
    e.b x+e.b y+e.b z ≤ 2+3*e.D := by
  unfold b β
  linarith [mul_nonpos_of_nonneg_of_nonpos e.Bpos h]

lemma sum_A (h : x+y+z ≤ 0) :
    -1-3*e.d ≤ e.A x+e.A y+e.A z := by
  unfold A
  linarith [mul_nonpos_of_nonneg_of_nonpos e.gpos h]

lemma two (hh : Safe G) (a : p.Spot e H G F x r X)
    (b : p.Spot e H G F y s Y) (c : p.Spot e H G F z t Z)
    (h : x+y+z ≤ 0) (ht : r+s+t=2) : X+Y+Z ≠ 0 := by
  have h₁ := a.range.2
  have h₂ := b.range.2
  have h₃ := c.range.2
  have hd := sum_b (e := e) h
  apply fun he => hh (a.test (by linarith)) (b.test (by linarith))
    (c.test (by linarith)) (e.fee_sum h (by linarith)) ?_
  rw [← smul_add,← smul_add,←map_add,←map_add,he,map_zero,smul_zero]

lemma rare (hh : Safe H) (hf : Safe F) (hc : e.C = p.C) (a : p.Spot e H G F x r X)
    (b : p.Spot e H G F y s Y) (_c : p.Spot e H G F z t Z)
    (h : x+y+z ≤ 0) (ht : r+s+t=0)
    (w : e.A z + 1 < t)
    (k : t-1 < e.A z + 3*e.d →
      p.Covers H F t (p.C-e.Φ z (t-1)) (p.move t (branch true Z))) :
    X+Y+Z ≠ 0 := by
  intro he
  have hg := sum_A (e := e) h
  have h₁ := a.range.1
  have h₂ := b.range.1
  have ha : p.Leg H F r (e.Φ x r) (p.move r (branch true X)) := by
    rcases a.use with f|f
    · exact f.2 (by linarith)
    · linarith [e.dsmall,f.1]
  have hb : p.Leg H F s (e.Φ y s) (p.move s (branch true Y)) := by
    rcases b.use with f|f
    · exact f.2 (by linarith)
    · linarith [e.dsmall,f.1]
  have hp : e.Φ x r + e.Φ y s ≤ p.C-e.Φ z (t-1) := by
    unfold Φ
    have hm := mul_nonpos_of_nonneg_of_nonpos e.eta h
    linarith [congrArg (e.K*·) ht]
  exact rebut hh hf ha hb (k (by linarith)) ht hp
    (p.move_sum ht (by rw [←map_add,←map_add,he,map_zero]))

lemma zero (hh : Safe H) (hf : Safe F) (hc : e.C = p.C) (a : p.Spot e H G F x r X)
    (b : p.Spot e H G F y s Y) (c : p.Spot e H G F z t Z)
    (h : x+y+z ≤ 0) (ht : r+s+t=0) : X+Y+Z ≠ 0 := by
  intro he
  rcases c.use with wc|wc
  · rcases a.use with wa|wa
    · rcases b.use with wb|wb
      · exact hf wa.1 wb.1 wc.1 ht.le
          (p.move_sum ht (by rw [←map_add,←map_add,he,map_zero]))
      · exact rare hh hf hc a c b (by linarith) (by linarith) wb.1 wb.2 (by
          rwa [add_right_comm])
    · exact rare hh hf hc b c a (by linarith) (by linarith) wa.1 wa.2 (by
        rwa [add_comm _ X,←add_assoc])
  · exact rare hh hf hc a b c h ht wc.1 wc.2 he

theorem safe_step (hh : Safe H) (hg : Safe G) (hf : Safe F) (p e : Law) (hc : e.C = p.C) :
    Safe (p.step e H G F) := by
  rintro _ _ _ X Y Z ⟨x,hx,r,a⟩ ⟨y,hy,s,b⟩ ⟨z,hz,t,c⟩ hs he
  have h : x+y+z ≤ 0 := (add_le_add (add_le_add hx hy) hz).trans hs
  have hh' : angle (r+s+t) = 0 := by
    rw [map_add,map_add,←a.atHead,←b.atHead,←c.atHead,←map_add,←map_add,he,map_zero]
  by_cases hk : r+s+t ≤ 0
  · have e' : r+s+t = 0 := angle_inj (by linarith) (by linarith [a.bottom,b.bottom,c.bottom])
      (by rw [hh',map_zero])
    exact zero hh hf hc a b c h e' he
  · have e' := angle_wrap (not_le.mp hk)
      (by linarith [sum_b (e := e) h,e.Dsmall,a.range.2,b.range.2,c.range.2]) hh'
    exact two hg a b c h e' he

lemma Leg.mono {u v : ℝ} {F' : Family} (h : p.Leg H F x u X) (k : F ≤ F') (l : u ≤ v) :
    p.Leg H F' x v X := by
  obtain ⟨r,e,⟨a,b⟩,c,d⟩ := h
  exact ⟨r,e,⟨a,b.trans_le l⟩,c,k r d⟩

lemma Covers.mono {u v : ℝ} {F' : Family} (h : p.Covers H F x v X) (k : F ≤ F') (l : u ≤ v) :
    p.Covers H F' x u X :=
  fun t ht e => (h t ⟨ht.1,ht.2.trans_le l⟩ e).imp_right (fun e => k _ e)

lemma step_mono (p e : Law) (H G : Family) : Monotone (p.step e H G) := by
  rintro F F' h q X ⟨x,hx,r,hs⟩
  refine ⟨x,hx,r,hs.atHead,hs.range,hs.bottom,hs.test,?_⟩
  rcases hs.use with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨h _ a,fun k => (b k).mono h le_rfl⟩
  · exact .inr ⟨a,fun k => (b k).mono h le_rfl⟩

lemma input_mono (p e : Law) (H G F : Family) : Monotone (p.step e H G F) := by
  rintro x y h X ⟨z,hz,a⟩
  exact ⟨z,hz.trans h,a⟩

/-- A chain of safe families has a safe union. This argument only
needs three members of a chain at a time. -/
theorem fixed (p : Law) (hh : Safe H) :
    ∃ F, Safe F ∧ F = p.step p H H F := by
  let S := {F : Family | Safe F ∧ F ≤ p.step p H H F}
  obtain ⟨F,hf⟩ := zorn_le₀ S (by
    intro c hc h
    let U : Family := fun x => ⋃ f ∈ c, f x
    have hl (f) (a : f ∈ c) : f ≤ U := fun _ _ b => mem_iUnion₂.mpr ⟨f,a,b⟩
    refine ⟨U,⟨?_,?_⟩,hl⟩
    · intro x y z X Y Z ha hb hd
      obtain ⟨f,hf,af⟩ := mem_iUnion₂.mp ha
      obtain ⟨g,hg,bg⟩ := mem_iUnion₂.mp hb
      obtain ⟨j,hj,dj⟩ := mem_iUnion₂.mp hd
      obtain ⟨l,hl,hf',hg'⟩ := h.directedOn _ hf _ hg
      obtain ⟨m,hm,hl',hj'⟩ := h.directedOn _ hl _ hj
      exact (hc hm).1 (hl' _ (hf' _ af)) (hl' _ (hg' _ bg)) (hj' _ dj)
    · intro x X hx
      obtain ⟨f,hf,af⟩ := mem_iUnion₂.mp hx
      exact p.step_mono p H H (hl _ hf) _ ((hc hf).2 _ af))
  obtain ⟨a,b⟩ := hf.1
  exact ⟨F,a,hf.eq_of_le ⟨safe_step hh hh a p p rfl,p.step_mono p H H b⟩ b⟩

end
end Shannon.Row.Law

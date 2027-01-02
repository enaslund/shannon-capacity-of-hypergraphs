module

public import Shannon.Instruments

@[expose] public section

/-! # Total price of a list of disjoint panels -/

namespace Shannon.Row
open Set Alphabet Shannon.Tree

structure Settlement where
  price : Patch
  exits : Face

namespace Settlement
instance : Zero Settlement := ⟨⟨.flat 0,0⟩⟩
instance : Add Settlement := ⟨fun A B => ⟨A.price+B.price,A.exits+B.exits⟩⟩

noncomputable def due (D : Settlement) (v u s : ℝ) :=
  s*D.price.eval v u-(s-1)*D.exits.eval v u

@[simp] lemma due_zero (v u s) : due 0 v u s = 0 := by
  change s*(Patch.flat 0).eval v u - (s-1)*(0:Face).eval v u = 0
  simp

@[simp] lemma due_add (A B : Settlement) (v u s) :
    (A+B).due v u s = A.due v u s+B.due v u s := by
  change s*(A.price+B.price).eval v u-(s-1)*(A.exits+B.exits).eval v u = _
  simp [due]; ring

end Settlement

namespace Panel
open Face Canvas
variable (W : Panel) (C : Canvas) (A : Register) (paired j : Bool)

def loss : Exact :=
  if W.K.route = .free ∧ W.K.test = .free then W.mult else 0

def settle (n : ℕ) : Settlement :=
  ⟨(W.estimate A n).byLength (W.c-W.b),W.loss • (W.c-W.b)⟩

def check :=
  W.inRange && W.b.le W.c &&
    (if W.K.twin then paired && W.clear C A.p false && W.clear C A.p true
      else W.clear C A.p j)

noncomputable section
lemma loss_real : W.loss.real = W.K.forgone := by
  simp [loss,Ticket.forgone,apply_ite Exact.real,mult_real]

variable {W C A paired j} {v u : ℝ} {n : ℕ}
variable [regime : Policy] {V : Prices} {H F : Family} {a s w l : ℝ} {h : A.Sound}

theorem earn (d : Funds V H F h.rates a s) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hf : (C.board v u).Fits h.params.law w l)
    (hn : 0 < n) (hw : W.check C A paired j) :
    a*(W.settle A n).due v u s ≤
      ((C.board v u).lane h.params.law (C.r.eval v u) V H F w l (C.last.eval v u)
        paired (index j)).pay (W.b.eval v u) (W.c.eval v u) := by
  simp only [check,Bool.and_eq_true] at hw
  obtain ⟨⟨he,hb⟩,ht⟩ := hw
  have hc := Face.mono hv hu hb
  have hd : 0 ≤ (W.c-W.b).eval v u := by rw [eval_sub]; exact sub_nonneg.mpr hc
  have hh := (W.estimate A n).eval_length (W.c-W.b) hv hu
  have hi := hh.trans (mul_le_mul_of_nonneg_left (eval_estimate h hn he hv hu) hd)
  rw [eval_sub] at hi
  simp only [Settlement.due,settle,eval_smul,loss_real,eval_sub]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hi
    (zero_le_one.trans d.hs)) le_rfl) d.ha.1.le) ?_
  rw [mul_comm W.K.forgone]
  simp only [inRange,Bool.and_eq_true] at he
  obtain ⟨⟨⟨ha,hx⟩,hy⟩,hz⟩ := he
  have lower {x : Face} (hl : (const (-1/2)).lt x) : -0.5 < x.eval v u := by
    have hg := Face.strict hv hu hl
    rw [eval_const] at hg
    norm_num at hg ⊢; exact hg
  apply Ticket.integrate d h.params.k hf (lower ha) (lower hx) (lower hy) (lower hz)
    _ (index_eq j) hc
  · intro i hj
    split at ht
    · rename_i e
      simp only [e,ite_true] at hj
      simp only [Bool.and_eq_true] at ht
      rcases hj with rfl | rfl
      · exact span h.params hv hu ht.1.2
      exact span h.params hv hu ht.2
    rename_i e
    rw [ite_eq_right e] at hj
    rw [hj]
    exact span h.params hv hu ht
  intro e
  simp only [e,ite_true,Bool.and_eq_true] at ht
  exact ht.1.1

end
end Panel

structure Item where
  panel : Panel
  count : ℕ

namespace Item
variable (C : Canvas) (A : Register) (paired j : Bool)

def run : List Item → Settlement
  | [] => 0
  | k :: t => k.panel.settle A k.count + run t

def verify : Face → List Item → Bool
  | _, [] => true
  | b, k :: t => decide (0 < k.count) && b.le k.panel.b &&
      k.panel.check C A paired j && verify k.panel.c t

noncomputable section
variable {C A paired j} {v u : ℝ}
variable [regime : Policy] {V : Prices} {H F : Family} {a s w l : ℝ} {h : A.Sound}

lemma total (d : Funds V H F h.rates a s) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hf : (C.board v u).Fits h.params.law w l)
    {T : List Item} {b : Face} (hb : b.eval v u ≤ 2) (ht : verify C A paired j b T) :
    a*(run A T).due v u s ≤
      ((C.board v u).lane h.params.law (C.r.eval v u) V H F w l (C.last.eval v u)
        paired (Canvas.index j)).pay (b.eval v u) 2 := by
  let G := (C.board v u).lane h.params.law (C.r.eval v u) V H F w l (C.last.eval v u)
    paired (Canvas.index j)
  induction T generalizing b with
  | nil =>
    rw [run,Settlement.due_zero,mul_zero]
    exact G.nonneg hb
  | cons k ks ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hn,hb'⟩,he⟩,hh⟩ := ht
    have ht := Panel.earn d hv hu hf hn he
    have hc : k.panel.c.le 2 := by
      simp only [Panel.check,Bool.and_eq_true] at he
      have hs : ∃ i, k.panel.clear C A.p i := by
        split at he
        · simp only [Bool.and_eq_true] at he; exact ⟨true,he.2.2⟩
        exact ⟨j,he.2⟩
      obtain ⟨i,hi⟩ := hs
      simp only [Panel.clear,Panel.base,Bool.and_eq_true] at hi
      exact hi.1.1.1.1.1.1.2
    have hl : k.panel.c.eval v u ≤ 2 := by simpa using Face.mono hv hu hc
    rw [run,Settlement.due_add,mul_add]
    refine (add_le_add ht (ih hl hh)).trans ?_
    rw [G.add]
    exact G.subpay (Face.mono hv hu hb') le_rfl

end
end Item
end Shannon.Row

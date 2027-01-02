module

public import Shannon.Cover

@[expose] public section

/-!
# Passing the row comparison to the fixed family

The joint calculation stops at scale one. With separate tests the first
comparison starts the iteration and the second comparison increases the
scale, until it would exceed the maximum possible price.
-/

namespace Shannon.Row
noncomputable section
open Set Alphabet Shannon.Tree

namespace Book.Sound

lemma short_bonus {B : Book} (h : B.Sound) (m : h.law.Suitable) {n k}
    (hc : B.shortScan n k = true)
    (hf : Exact.le (B.p.c*(287/10000)) (B.p.t*B.feePay (-1/2) n)) :
    (h.pattern bonus).Short := by
  apply h.short bonus m hc
  intro x hx
  have hi : 0 < n := by
    simp only [shortScan,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hc.1.1.1
  have hy := h.feePay bonus m (r := -1/2) (by norm_num) hi
  have hz := h.fee_mono bonus (show (-1/2:Exact).real ≤ x by norm_num; linarith [hx.1])
  rw [Exact.le_iff,Exact.real_mul,Exact.real_mul] at hf
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.params.cp.le)
    (hf.trans (mul_le_mul_of_nonneg_left (hy.trans hz) h.params.tp.1.le))
  simp only [bonus,initialPart]
  split_ifs <;> norm_num

end Book.Sound

variable [regime : Policy] (A : Register) (joint grow : Bool)

structure Trial : Prop where
  ok : A.Sound
  start : Start ok.params.law
  short : (ok.toSound.pattern bonus).Short
  long : ∃ l r, Cover A joint grow l r ∧ Cover.ends A l r

namespace Trial
variable {A joint grow} (b : Trial A joint grow) {V : Prices}

include b in
theorem step (mode : joint = false → regime.split) (hu : 2*V.val full ≤ A.p.c.real)
    {s} (hs : s ∈ Icc (1:ℝ) (1/A.p.t.real)) (fixed : grow = false → s = 1)
    {H : Family} (safe : Safe H) (mono : Monotone H)
    (funded : ∀ y, -0.5 < y → s*A.aux y ≤ cash V H y)
    (pair : ∀ y, -0.5 < y → s*A.J.val y ≤ testPrice V H true y) :
    Reach V (fun x => s*A.p.t.real*A.T.spline.val x+A.p.t.real*A.δ.real) := by
  obtain ⟨F,hF,he⟩ := b.ok.params.law.fixed safe
  let P := b.ok.toSound.pattern bonus
  let B := P.bid hs.1
  have d : B.Context V H F := ⟨hu,safe,mono,hF,he,funded⟩
  have hl : B.Long V H F := by
    intro a ha k u x _ hx
    obtain ⟨l,r,h,g⟩ := b.long
    exact Cover.all h g ⟨b.ok,V,H,F,s,a,hs,ha,k,u,pair⟩ mode fixed x hx
  have h := Bid.advance b.ok.clear b.start (P.bounded hs)
    (mul_pos (zero_lt_one.trans_le hs.1) b.ok.active) (b.short.lift hs.1) d hl
  exact ⟨F,hF,d.mono,fun x hx => (add_le_add_left (B.req_main _) _).trans (h x hx)⟩

include b in
theorem first (mode : joint = false → regime.split) (hu : 2*V.val full ≤ A.p.c.real)
    (funded : ∀ y, -0.5 < y → A.aux y ≤ testPrice V Plane.backing false y)
    (pair : ∀ y, -0.5 < y → A.J.val y ≤ testPrice V Plane.backing true y) :
    Reach V (fun x => A.p.t.real*A.T.spline.val x+A.p.t.real*A.δ.real) := by
  have hs : (1:ℝ) ∈ Icc (1:ℝ) (1/A.p.t.real) :=
    ⟨le_rfl,one_le_div b.ok.params.tp.1 |>.mpr b.ok.params.tp.2⟩
  simpa only [one_mul] using b.step mode hu hs (fun _ => rfl)
    Plane.backing_safe Plane.backing_mono (by simpa only [one_mul] using! funded)
    (by simpa only [one_mul] using pair)

include b in
theorem stop (h : Reach V (fun x => A.p.t.real*A.T.spline.val x+A.p.t.real*A.δ.real))
    (ht : A.p.t.real = 1) : False := by
  have he := h.bound (x := 0.5) (by norm_num)
  rw [Spline.right _ le_rfl,b.ok.top,ht] at he
  linarith [b.ok.pos]

theorem loop (a : Trial A false true) (mode : regime.split)
    (hu : 2*V.val full ≤ A.p.c.real)
    (init : Reach V (fun x => A.p.t.real*A.T.spline.val x))
    (aux : ∀ x, A.aux x = A.p.t.real*A.T.spline.val x)
    (twin : ∀ x, A.J.val x = 0) : False := by
  apply Reach.increase a.ok.params.tp (mul_pos a.ok.params.tp.1 a.ok.pos)
    a.ok.table.inc a.ok.top init
  intro s hs h
  obtain ⟨H,hH,hm,hf⟩ := h
  refine a.step (fun _ => mode) hu hs (by simp) hH hm ?_ ?_
  · intro y hy; rw [aux,←mul_assoc]; exact hf _ hy
  intro y _; rw [twin,mul_zero]; exact test_pos _ _ _ _

end Trial
end
end Shannon.Row

module

public import Shannon.EdgeProgram

@[expose] public section

/-!
# Soundness of the signed-edge transcript

A failure of the linear estimate at any one positive centre weight
would provide a feasible assignment to every test in the transcript.
-/

namespace Shannon.Edge

open Tensor Target AdmCircuit

variable {V : Global cap} {g : Grid} (d : Contacts V g)

lemma contact_ok (i j s t w : ℕ) :
    0 ≤ cost (costs (coords d)) (bill (contact g i j s t) w) :=
  payable (two_ok d s t ((sx_ok d i).prod (xt_ok d j))
    ((sy_ok d i).prod (yt_ok d j))) (d.compare i j) w

lemma cap_ok (h : capacity C3 ≤ 2.24222) (i s t w : ℕ) :
    0 ≤ cost (costs (coords d)) (bill (capTest g i s t) w) := by
  have ha : Valid (costs (coords d)) (Adm.frac 2 1) 2 := by
    simpa using (Adm.frac_ok (y := coords d) (m := 2) (d := 1) (by decide))
  have hb : Valid (costs (coords d)) (Adm.frac 1 1) 1 := by
    simpa using (Adm.frac_ok (y := coords d) (m := 1) (d := 1) (by decide))
  have hc := two_ok d s t ((sx_ok d i).prod ha) ((sy_ok d i).prod hb)
  refine payable ((Adm.frac_ok (m := 100000) (d := 224222) (by decide)).prod hc) ?_ w
  push_cast
  linarith only [d.line i,h]

lemma square_ok (l k i j s t u w : ℕ) :
    0 ≤ cost (costs (coords d)) (bill (square g l k i j s t u) w) := by
  have h := two_ok d s t ((sx_ok d k).prod (xt_ok d i))
    ((sy_ok d k).prod ((yt_ok d i).prod (xt_ok d j)))
  exact payable (two_ok d (s+t) u ((sx_ok d l).prod h)
    ((sy_ok d l).prod ((yt_ok d i).prod (yt_ok d j)))) (d.order l k i j) w

variable {a : ℝ}

lemma adaptive_ok (ha : 0 < a) (hf : A V a 1 1 ≤ 1+0.87127*a)
    (w k : ℕ) (ls : List ℕ) :
    0 ≤ cost (costs (coords d)) (adaptive g w k ls) := by
  unfold adaptive
  split
  next t he =>
    obtain ⟨c,hc,he'⟩ := tree_ok (d := d) _ _ ha k false he
    have hp := (he'.price ha.le).trans hf
    have hq : c ≤ 0.87127 := le_of_mul_le_mul_left (by linarith only [hp]) ha
    refine payable ((Adm.frac_ok (m := 100000) (d := 87127) (by decide)).prod hc) ?_ w
    push_cast
    linarith only [hq]
  simp [cost]

lemma test_ok (h : capacity C3 ≤ 2.24222) (ha : 0 < a) (hf : A V a 1 1 ≤ 1+0.87127*a)
    (row : List ℕ) : 0 ≤ cost (costs (coords d)) (test g row) := by
  unfold test
  split
  · exact contact_ok d _ _ _ _ _
  · exact cap_ok d h _ _ _ _
  · exact square_ok d _ _ _ _ _ _ _ _
  · exact adaptive_ok d ha hf _ _ _
  · simp [cost]

lemma collect_ok (h : capacity C3 ≤ 2.24222) (ha : 0 < a) (hf : A V a 1 1 ≤ 1+0.87127*a)
    (rows : List (List ℕ)) : 0 ≤ cost (costs (coords d)) (collect g rows) := by
  induction rows with
  | nil => simp [collect,cost]
  | cons r rs ih =>
    rw [collect,cost_plus]
    exact add_nonneg (test_ok d h ha hf r) ih

lemma total_ok (h : capacity C3 ≤ 2.24222) (ha : 0 < a) (hf : A V a 1 1 ≤ 1+0.87127*a)
    (bs : List Block) (ok : bs.all (correct g) = true) :
    0 ≤ cost (costs (coords d)) (payout bs) := by
  induction bs with
  | nil => simp [payout, cost]
  | cons b bs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have he : collect g b.1 = b.2 := of_decide_eq_true ok.1
    rw [payout, cost_plus, ← he]
    exact add_nonneg (collect_ok d h ha hf _) (ih ok.2)

theorem estimate (V : Global cap) (h : capacity C3 ≤ 2.24222) (ha : 0 < a)
    (g : Grid) (bs : List Block) (ok : bs.all (correct g) = true)
    (checked : exceeds (payout bs) (floors g) = true) :
    1+0.87127*a < A V a 1 1 := by
  by_contra! hf
  obtain ⟨e⟩ := obtain_contacts V g
  apply cost_contradiction _ _ checked (box e) _ (total_ok e h ha hf bs ok)
  intro i n m he
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  rw [List.getElem?_eq_getElem hi] at he
  simp only [floors,List.getElem_ofFn,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  unfold coords
  split
  · exact e.lowX _
  · exact e.lowY _

end Shannon.Edge

module

public import F7AP.Block

/-!
# The 21-point plane from the single-block construction

A moving second vector permits just one high flag. A score on its
norm forces this vector to be fixed first. The 49 rows of `plane.txt`
then supply the score on the first vector and the flag.
-/

@[expose] public section
namespace Shannon.Five.Plane

def rows : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (1,1112,670,0,221), (1,785,321,241,473), (0,729,0,333,0), (0,675,0,221,0),
    (0,686,0,197,0), (0,761,0,290,0), (1,862,364,199,448), (1,855,413,300,521),
    (0,592,0,306,0), (1,673,281,201,397), (0,627,0,195,0), (0,670,0,444,0),
    (1,792,296,190,438), (1,979,493,100,343), (0,717,0,326,0), (1,498,0,188,437),
    (1,799,351,187,411), (0,858,0,287,0), (0,792,0,277,0), (1,823,357,279,512),
    (1,850,352,158,407), (1,720,428,179,325), (1,633,137,89,337), (0,935,0,257,0),
    (0,733,0,346,0), (0,772,0,210,0), (0,855,0,181,0), (0,835,0,209,0), (1,756,464,188,334),
    (0,818,0,257,0), (0,902,0,150,0), (0,826,0,204,0), (0,785,0,361,0), (0,916,0,255,0),
    (1,655,35,44,354), (0,819,0,195,0), (1,808,310,168,417), (0,929,0,172,0), (0,798,0,320,0),
    (0,892,0,210,0), (1,798,356,198,419), (1,538,72,186,419), (1,859,417,263,484),
    (1,902,404,155,404), (0,827,0,110,0), (0,841,0,250,0), (0,735,0,247,0),
    (1,742,384,256,435), (0,750,0,138,0)]

def lookup (p : P) := rows[p.1.val + 7*p.2.val]?.getD (0,0,0,0,0)
def high (p : P) := decide ((lookup p).1 = 1)
def mask (u : U) := high u.1 && decide (u.2 = 0)
def price (p : P) (e : Bool) : Score :=
  let (_, a, b, c, d) := lookup p
  if e then (b, d) else (a, c)

theorem count : Fintype.card {u // mask u} = 21 := by
  let f : {u // mask u} ≃ {a // high a} :=
    { toFun := fun u => ⟨u.val.1, (Bool.and_eq_true _ _ |>.mp u.property).1⟩
      invFun := fun a => ⟨(a.val, 0), by simp [mask, a.property]⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl
        (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp u.property).2).symm)
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr f]
  decide +kernel

def Test (e : Row Bool) : Prop :=
  ∀ d : P, (q d)^2 + delta e = 0 →
    ∀ a : P, (∀ i, e i → high (a + slot i • d)) →
      Scored (fun i => price (a + slot i • d) (e i)) (d = 0)

instance (e : Row Bool) : Decidable (Test e) := by unfold Test; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem verified : ∀ e : Row Bool, Test e := by decide +kernel

def fee (z : K) : Score :=
  ![(1, 1), (2, 0), (0, 1), (3, 0), (3, 0), (0, 1), (2, 0)] ⟨z.val, z.val_lt⟩

private theorem moving :
    ∀ j : Fin 5, ∀ a b : K, b ≠ 0 → q (a, b) + delta (fun i => decide (i=j)) = 0 →
      let c i := fee ((slot i - slot j)^2 * b)
      center c < outer c := by decide +kernel

private theorem scored {f : Row U} {d : U} (h : ∀ i, f i = f 0 + slot i • d) (e : Row Bool)
    (hm : ∀ i, e i → mask (f i)) (he : q (Q d) + delta e = 0) :
    Scored (fun i => fee (q (f i).2))
      (Scored (fun i => price (f i).1 (e i)) (Same f)) := by
  have high_at (i) (hi : e i) : high (f i).1 ∧ (f i).2 = 0 := by
    simpa [mask] using hm i hi
  by_cases hz : d.2 = 0
  · have hb : Same (fun i => (f i).2) := by
      intro i
      simpa [hz] using congrArg Prod.snd (h i)
    apply hb.scored (fun p => fee (q p))
    have eq : (q d.1)^2 + delta e = 0 := by simpa [Q, q, hz] using he
    have ha (i) : (f 0).1 + slot i • d.1 = (f i).1 := congrArg Prod.fst (h i).symm
    have t := verified e d.1 eq (f 0).1
    simp only [ha] at t
    exact (t (fun i hi => (high_at i hi).1)).imp fun h₁ i => by
      simpa [show d = 0 from Prod.ext h₁ hz] using h i
  · obtain ⟨j, hj⟩ : ∃ j, e j = true := by
      by_contra! hno
      exact hz (congrArg Prod.snd (Q_zero (q_zero _ (by simpa [delta, hno, bit] using he))))
    have pos (i) : (f i).2 = (slot i - slot j) • d.2 := by
      have hj' : (f 0).2 + slot j • d.2 = 0 :=
        (congrArg Prod.snd (h j)).symm.trans (high_at j hj).2
      rw [h i, Prod.snd_add, Prod.smul_snd, sub_smul, eq_neg_of_add_eq_zero_left hj']
      abel
    have heq : e = fun i => decide (i=j) := by
      have inj : ∀ i j, slot i = slot j → i = j := by decide
      funext i
      by_cases hi : e i
      · have zero := (high_at i hi).2
        rw [pos] at zero
        have := inj i j (sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right hz))
        simp [this, hj]
      · have : i ≠ j := fun h => hi (h.symm ▸ hj)
        simp [hi, this]
    rw [heq] at he
    have ht := moving j (q d.1) (q d.2) (fun eq => hz (q_zero _ eq)) he
    have norm (i) : q (f i).2 = (slot i - slot j)^2 * q d.2 := by
      rw [pos]
      simp [q]
      ring
    simp only [norm]
    exact ⟨ht.le, fun eq => (ht.ne eq).elim⟩

open Block

/-- The two plane scores are applied successively, with the norm test first. -/
theorem quartic : gain 21 x ≤ x^13 := by
  let p (a : Letter mask) := price (body a).1.1 (flag a)
  let D : Model (Letter mask) :=
    ⟨fun t => Scored (fun i => p (t i)) ((fixed mask).edge t),
      fun a => Same.scored (t := fun _ => a) (fun _ => rfl) p ((fixed mask).diag a)⟩
  have lower : gain 21 x ≤ (fixed mask).val := by
    simpa only [count, Nat.cast_ofNat] using contribution mask
  refine (lower.trans (D.score (fixed mask) p (fun _ h => h))).trans (le_trans ?_ (upper mask))
  apply (model mask).score D (fun a => fee (q (body a).1.2))
  intro t h
  obtain ⟨d, hd, he⟩ := step h
  exact (scored (f := fun i => (body (t i)).1) (d := d) hd
    (fun i => flag (t i)) (fun i => (t i).property.2) he).imp
    fun hx => hx.imp (fun e => ⟨h, e⟩)

end Shannon.Five.Plane

module

public import CompleteGraph.Profiles

@[expose] public section

/-!
# Certifying the intercept of a profile

Sum inequalities for normalized products. Remove the two desired
coefficients and charge the full rounding error on every remaining
column, including the two that were just adjusted.
-/

namespace Shannon.Complete.Profiles
open Tensor Target Real Flower.Wide Flower.Stream

def Proven (b : Book) (z : Bill) := ∀ {T : Graph} (M : Table T b), z.Sound M.wallet 0

variable {b : Book} {a u : Bill}

theorem Proven.plus (ha : Proven b a) (hu : Proven b u) :
    Proven b (a.add u) := fun M => ((ha M).add (hu M)).mono (add_zero _).le

theorem Proven.freeze {t : Data} (ha : Proven b a) (test : agrees a t = true) :
    Proven b (asBill t) := agrees_eq test ▸ ha

theorem many {α : Type} {f : Book → α → Quote}
    (h : ∀ {T : Graph} (M : Table T b) (x : α), M.Valid (f b x) 1)
    (l : List (ℕ × ℕ × α)) : Proven b (batch f b l) := by
  induction l with
  | nil => exact fun _ => Bill.sound_zero
  | cons v _ ih =>
    obtain ⟨n,t,x⟩ := v
    exact Proven.plus (fun M => (h M x).pay n t le_rfl) ih

def remove (b : Book) (z : Bill) (p q : ℕ) :=
  (z.main.add (Columns.item (b.slot 0 .bin 0) p).neg).add
    (Columns.item (b.slot 0 .bin 1) q).neg

def check (b : Book) (z : Bill) (p q h : ℕ) : Bool :=
  let e := remove b z p q
  decide (b.kind 0 = .bin ∧ b.mass 0 .bin 0 = p ∧ b.mass 0 .bin 1 = q ∧
    b.slot 0 .bin 0 < columns ∧ b.slot 0 .bin 1 < columns ∧
    z.aux.bound < radix ∧ z.aux.credit = z.aux.debit ∧ e.bound < radix ∧
    z.loss + precision * (h + radius * residue e) ≤ z.gain)

theorem line_at {T : Graph} (M : Table T b) (ha : a.Sound M.wallet 0)
    {p q h : ℕ} (test : check b a p q h = true) {t : ℝ} (ht : 0 < t) :
    (h:ℝ)/(p+q) + (p:ℝ)/(p+q) * log t ≤ log (S M.V t 1) := by
  obtain ⟨ek,hp,hq,cu,cv,ha',eq,small,score⟩ := of_decide_eq_true test
  obtain ⟨z,w,hz,hw,he⟩ := ha M.wallet.saved (fun _ _ => rfl)
  rw [hw.cancel ha' eq,add_zero,mul_zero] at he
  let x := M.x 0 .bin
  let r := residue (remove b a p q)
  have ui (i : Kind.bin.Index) : M.wallet.price (b.slot 0 .bin i) = log (x i) :=
    congrArg log (M.coord_slot 0 .bin ek i)
  have hr := ((hz.add (Columns.value_item cu p).neg).add (Columns.value_item cv q).neg
    ).residue_bound M.bounded small
  rw [ui,ui] at hr
  have sc : (a.loss:ℝ) + precision * ((h:ℝ) + radius * (r:ℝ)) ≤ a.gain := by
    exact_mod_cast score
  have target : (h:ℝ) + p * log (x 0) + q * log (x 1) ≤ 0 := by
    change -((radius:ℝ)*r) ≤ _ at hr
    apply nonpos_of_mul_nonpos_right _ precision_pos
    linarith only [he,sc,mul_le_mul_of_nonneg_left hr precision_pos.le]
  have e : b.total 0 .bin = p + q :=
    (congrArg₂ Nat.add hp hq : b.mass 0 .bin 0 + b.mass 0 .bin 1 = p+q)
  have hpq : 0 < (p:ℝ)+q := by exact_mod_cast e ▸ b.total_pos 0 .bin
  have bound := M.support ht
  change _ - (_ * log (x 0) + _ * log (x 1)) ≤ log (S M.V t 1) at bound
  simp only [Book.freq,hp,hq,e,Nat.cast_add] at bound
  refine le_trans ?_ bound
  field_simp
  linarith only [target]

theorem line (ha : Proven b a) {p q h : ℕ} (test : check b a p q h = true) :
    Profile ((p:ℝ)/(p+q)) ((h:ℝ)/(p+q)) := by
  intro t ht
  let M := Table.make b (global_exists (Binary.sun t)).some
  rw [F_exact]
  exact line_at M (ha M) test ht

end Shannon.Complete.Profiles

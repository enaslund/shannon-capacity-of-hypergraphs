module

public import Shannon.Dual
public import Shannon.Logarithm

@[expose] public section

/-!
# A linear certificate sweep for the common residual

The potential is L*(x-y) + H*y, with y=h+p*x. On an interval of
constant sign the supporting lines or the relative entropy comparisons
control the difference of the potential directly. At a frequency the
two coefficient changes remove the corresponding summand. Extra events
with zero changes allow cuts anywhere in the gaps, including at exact
zeros of the affine kernel.

All computations in `run` use integers. The real-valued functions are
used only to specify and prove its soundness.
-/

namespace Shannon.Sweep

open Logarithm Set

noncomputable def potential (h x : ℝ → ℝ) (L H p : ℝ) : ℝ :=
  L * (x p - (h p + p*x p)) + H * (h p + p*x p)

private lemma mix {p q L H y w : ℝ} (hpq : p < q)
    (hl : 0 ≤ line L H p) (hr : 0 ≤ line L H q)
    (h₁ : p*(w+y) ≤ y) (h₂ : y ≤ q*(w+y)) : 0 ≤ L*w + H*y := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hpq)
  have h := add_nonneg (mul_nonneg hl (sub_nonneg.mpr h₂))
    (mul_nonneg hr (sub_nonneg.mpr h₁))
  unfold line at h
  linarith only [h]

variable {h x : ℝ → ℝ}

private lemma pos_interval (P : ProfileInequalities h x)
    {p q L H : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hl : p = 0 → L = 0) (hr : q = 1 → H = 0)
    (h₁ : 0 ≤ line L H p) (h₂ : 0 ≤ line L H q) :
    potential h x L H p ≤ potential h x L H q := by
  rcases hp.eq_or_lt with rfl | hp
  · have he := hl rfl
    subst L
    rcases hq.eq_or_lt with rfl | hq
    · simp [potential, hr rfl]
    · have hh : 0 ≤ H := nonneg_of_mul_nonneg_right (by simpa [line] using h₂) hpq
      simpa [potential, P.zero] using mul_nonneg hh (P.price q ⟨hpq,hq⟩).1
  rcases hq.eq_or_lt with rfl | hq
  · have he := hr rfl
    subst H
    have hh : 0 ≤ L := nonneg_of_mul_nonneg_right (by simpa [line] using h₁) (sub_pos.mpr hpq)
    simpa [potential, P.one] using
      mul_nonpos_of_nonneg_of_nonpos hh (P.complement p ⟨hp,hpq⟩).2
  have pi : p ∈ Ioo (0:ℝ) 1 := ⟨hp,hpq.trans hq⟩
  have qi : q ∈ Ioo (0:ℝ) 1 := ⟨hp.trans hpq,hq⟩
  have hm := mix (w := (x q - (h q + q*x q)) - (x p - (h p + p*x p)))
    (y := (h q + q*x q) - (h p + p*x p)) hpq h₁ h₂
    (by linarith only [(P.comparison q qi p pi).2])
    (by linarith only [(P.comparison p pi q qi).2])
  unfold potential
  linarith only [hm]

private lemma neg_interval (P : ProfileInequalities h x)
    {p q L H : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hl : p = 0 → L = 0) (hr : q = 1 → H = 0)
    (h₁ : line L H p ≤ 0) (h₂ : line L H q ≤ 0) :
    potential h x L H p + L * (rightBound q - rightBound p) +
      H * (leftBound q - leftBound p) ≤ potential h x L H q := by
  rcases hp.eq_or_lt with rfl | hp
  · have he := hl rfl
    subst L
    rcases hq.eq_or_lt with rfl | hq
    · simp [potential, hr rfl]
    · have hh : H ≤ 0 := nonpos_of_mul_nonpos_right (by simpa [line] using h₂) hpq
      have hb : leftBound 0 = 0 := by simp [leftBound]
      simpa [potential, P.zero,hb] using mul_le_mul_of_nonpos_left (P.price q ⟨hpq,hq⟩).2 hh
  rcases hq.eq_or_lt with rfl | hq
  · have he := hr rfl
    subst H
    have hh : L ≤ 0 := nonpos_of_mul_nonpos_right (by simpa [line] using h₁) (sub_pos.mpr hpq)
    have hb : rightBound 1 = 0 := by simp [rightBound]
    simp [potential,P.one,hb]
    linarith only [mul_le_mul_of_nonpos_left (P.complement p ⟨hp,hpq⟩).1 hh]
  have pi : p ∈ Ioo (0:ℝ) 1 := ⟨hp,hpq.trans hq⟩
  have qi : q ∈ Ioo (0:ℝ) 1 := ⟨hp.trans hpq,hq⟩
  have hm := mix (L := -L) (H := -H)
    (w := rightBound q - rightBound p - ((x q - (h q + q*x q)) - (x p - (h p + p*x p))))
    (y := leftBound q - leftBound p - ((h q + q*x q) - (h p + p*x p))) hpq
    (by unfold line at *; linarith only [h₁]) (by unfold line at *; linarith only [h₂])
    (by linarith only [(P.comparison q qi p pi).1])
    (by linarith only [(P.comparison p pi q qi).1])
  unfold potential
  linarith only [hm]

structure Point where
  num : ℕ
  den : ℕ
  deriving Repr, DecidableEq

structure Event where
  p : Point
  left : ℤ
  right : ℤ
  deriving Repr

def start : Point := ⟨0,1⟩
def stop : Point := ⟨1,1⟩

noncomputable def Point.val (p : Point) : ℝ := p.num / (p.den : ℝ)

def score (L H : ℤ) (p : Point) : ℤ :=
  (p.den - (p.num:ℤ)) * L + p.num * H

/-- Advance two truncated powers per term, sharing the previous powers. -/
def accumulate (u : ℕ) : ℕ → ℕ × ℕ
  | 0 => (u,0)
  | k+1 =>
    let (p,s) := accumulate u k
    ((p*u/scale)*u/scale,s+2*p/(2*k+1))

private theorem accumulate_eq (u k : ℕ) :
    accumulate u k = (power u (2*k+1), ∑ i ∈ Finset.range k, term u i) := by
  induction k with
  | zero => simp [accumulate, power_one]
  | succ k ih =>
    rw [accumulate,ih,Finset.sum_range_succ,show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    rfl

def fastLn (n d : ℕ) := (accumulate (argument n d) 85).2

def fastDenom := fastLn 2 1 + 7 * 85 + 1

def fastShift (k : ℤ) (n d : ℕ) : ℤ :=
  k*scale + (↑(fastLn n d * scale / fastDenom) : ℤ)

def fastLog (n d : ℕ) : ℤ :=
  let N := n * 2^d.log2
  let D := d * 2^n.log2
  let k := (n.log2 : ℤ) - d.log2
  if N < D then fastShift (k-1) (2*N) D else fastShift k N D

private lemma fastLn_eq (n d : ℕ) : fastLn n d = lnLower n d := by
  unfold fastLn lnLower
  generalize 85 = k
  rw [accumulate_eq]

private lemma fastDenom_eq : fastDenom = lnUpper 2 1 := by
  unfold fastDenom lnUpper
  rw [fastLn_eq]

private theorem fastShift_eq (k : ℤ) (n d : ℕ) :
    fastShift k n d = addExponent k n d := by
  unfold fastShift addExponent ticks
  simp only [fastDenom_eq,fastLn_eq]

private lemma fastLog_eq (n d : ℕ) : fastLog n d = logLower n d := by
  simp only [fastLog,logLower,fastShift_eq]

def signed (w : ℤ) (n d : ℕ) : ℤ :=
  if w = 0 then 0 else if w < 0 then -w * fastLog d n else w * fastLog n d

def cost (L H : ℤ) (p q : Point) : ℤ :=
  if 0 ≤ score L H p ∧ 0 ≤ score L H q then 0
  else signed L (q.num*p.den) (p.num*q.den) +
    signed H ((p.den-p.num)*q.den) ((q.den-q.num)*p.den)

def valid (L H : ℤ) (p q : Point) : Bool := decide (
  0 < p.den ∧ p.num ≤ p.den ∧ 0 < q.den ∧ q.num ≤ q.den ∧ p.num*q.den < q.num*p.den ∧
  (p.num = 0 → L = 0) ∧ (q.num = q.den → H = 0) ∧
  ((0 ≤ score L H p ∧ 0 ≤ score L H q) ∨ (score L H p ≤ 0 ∧ score L H q ≤ 0)))

/-- The running sum is an integer in units of 1 / 2^256. -/
def go (p : Point) (L H total : ℤ) : List Event → Option ℤ
  | [] => if valid L H p stop then some (total + cost L H p stop) else none
  | e::es => if valid L H p e.p then
      go e.p (L+e.left) (H-e.right) (total + cost L H p e.p) es
    else none

def run (initial : ℤ) (es : List Event) : Option ℤ := go start 0 initial 0 es

private theorem signed_le {w : ℤ} {p q : Point}
    (pd : 0 < p.den) (qd : 0 < q.den)
    (hw : w ≠ 0 → 0 < p.num ∧ 0 < q.num) :
    (signed w (q.num*p.den) (p.num*q.den) : ℝ) / scale ≤
      w * (rightBound q.val - rightBound p.val) := by
  by_cases hw₀ : w = 0
  · simp [signed,hw₀]
  obtain ⟨hp,hq⟩ := hw hw₀
  have h := signed_lower (mul_pos hq pd) (mul_pos hp qd) w
  have hr : ((q.num*p.den:ℕ):ℝ) / ((p.num*q.den:ℕ):ℝ) = q.val / p.val := by
    unfold Point.val
    push_cast
    field_simp
  have pp : 0 < p.val := by unfold Point.val; positivity
  have qq : 0 < q.val := by unfold Point.val; positivity
  rw [hr, rightBound, Real.log_div qq.ne' pp.ne', sub_div] at h
  simpa [signed,fastLog_eq,hw₀,rightBound,ite_div,neg_div,mul_div_assoc] using h

private lemma score_eq (L H : ℤ) (p : Point) (hd : 0 < p.den) :
    (score L H p : ℝ) = p.den * line L H p.val := by
  unfold score line Point.val
  push_cast
  field_simp

private lemma complement {a b : ℕ} (hd : 0 < b) (h : a ≤ b) :
    rightBound (Point.mk (b-a) b).val = -leftBound (Point.mk a b).val := by
  unfold Point.val rightBound leftBound
  rw [neg_div, neg_neg, Nat.cast_sub h, sub_div, div_self (by positivity)]

theorem cost_lower (P : ProfileInequalities h x) {L H : ℤ} {p q : Point}
    (hc : valid L H p q = true) :
    potential h x L H p.val + (cost L H p q : ℝ) / scale ≤ potential h x L H q.val := by
  rw [valid, decide_eq_true_eq] at hc
  obtain ⟨pd,hp,qd,hq,hlt,hl,hr,hc⟩ := hc
  have hp' : 0 ≤ p.val := by unfold Point.val; positivity
  have hq' : q.val ≤ 1 := (div_le_one (by positivity : 0 < (q.den:ℝ))).mpr (by exact_mod_cast hq)
  have hlt' : p.val < q.val := by
    apply (div_lt_div_iff₀ (by positivity : 0 < (p.den:ℝ)) (by positivity : 0 < (q.den:ℝ))).mpr
    exact_mod_cast hlt
  have hl' : p.val = 0 → (L:ℝ) = 0 := by
    intro hh
    have : (p.num:ℝ) = 0 := (div_eq_iff (by positivity : (p.den:ℝ) ≠ 0)).mp hh |>.trans (zero_mul _)
    exact_mod_cast hl (by exact_mod_cast this)
  have hr' : q.val = 1 → (H:ℝ) = 0 := by
    intro hh
    have : (q.num:ℝ) = q.den := (div_eq_iff (by positivity : (q.den:ℝ) ≠ 0)).mp hh |>.trans (one_mul _)
    exact_mod_cast hr (by exact_mod_cast this)
  unfold cost
  split
  next hpos =>
    rw [Int.cast_zero,zero_div,add_zero]
    apply pos_interval P hp' hlt' hq' hl' hr'
    · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (p.den:ℝ))
      rw [← score_eq L H p pd]
      exact_mod_cast hpos.1
    · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (q.den:ℝ))
      rw [← score_eq L H q qd]
      exact_mod_cast hpos.2
  next hneg =>
    obtain ⟨h₁,h₂⟩ := hc.resolve_left hneg
    have hs := neg_interval P hp' hlt' hq' hl' hr'
      (show line L H p.val ≤ 0 by
        apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < (p.den:ℝ))
        rw [← score_eq L H p pd]
        exact_mod_cast h₁)
      (show line L H q.val ≤ 0 by
        apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < (q.den:ℝ))
        rw [← score_eq L H q qd]
        exact_mod_cast h₂)
    have hleft := signed_le (w := L) (p := p) (q := q) pd qd (by
      intro h
      have hn : 0 < p.num := Nat.pos_of_ne_zero (mt hl h)
      exact ⟨hn,Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt hlt)⟩)
    have hright := signed_le (w := H) (p := ⟨q.den-q.num,q.den⟩)
      (q := ⟨p.den-p.num,p.den⟩) qd pd (by
        intro he
        have hqn : q.num < q.den := lt_of_le_of_ne hq (mt hr he)
        have hpn : p.num < p.den := lt_of_le_of_ne hp (by
          intro hh
          rw [hh,mul_comm] at hlt
          exact hlt.not_ge (Nat.mul_le_mul_right _ hq))
        exact ⟨Nat.sub_pos_of_lt hqn,Nat.sub_pos_of_lt hpn⟩)
    rw [complement pd hp, complement qd hq] at hright
    rw [Int.cast_add,add_div]
    linarith only [hleft,hright,hs]

noncomputable def Event.value (h x : ℝ → ℝ) (e : Event) : ℝ :=
  (e.left + (e.right:ℝ)) * h e.p.val +
    (e.p.val * (e.left + (e.right:ℝ)) - e.left) * x e.p.val

private theorem go_sound (P : ProfileInequalities h x)
    (es : List Event) (p : Point) (L H total z : ℤ)
    (ok : go p L H total es = some z) :
    (z:ℝ)/scale + potential h x L H p.val ≤
      (es.map (Event.value h x)).sum + (total:ℝ)/scale := by
  induction es generalizing p L H total with
  | nil =>
    rw [go] at ok
    split at ok
    next hv =>
      have hs := cost_lower P hv
      have hz : H = 0 := by
        rw [valid,decide_eq_true_eq] at hv
        exact hv.2.2.2.2.2.2.1 rfl
      have hend : potential h x L H stop.val = 0 := by simp [potential,hz,stop,Point.val,P.one]
      rw [hend] at hs
      simp only [Option.some.injEq] at ok
      rw [← ok, Int.cast_add, add_div,List.map_nil,List.sum_nil]
      linarith only [hs]
    next => contradiction
  | cons e es ih =>
    rw [go] at ok
    split at ok
    next hv =>
      have hs := cost_lower P hv
      have hi := ih _ _ _ _ ok
      have he : potential h x L H e.p.val =
          potential h x (L+e.left:ℤ) (H-e.right:ℤ) e.p.val + e.value h x := by
        unfold potential Event.value
        push_cast
        ring
      rw [he] at hs
      rw [Int.cast_add total,add_div] at hi
      rw [List.map_cons,List.sum_cons]
      linarith only [hs,hi]
    next => contradiction

/-- The result of a successful sweep controls the whole profile sum. -/
theorem run_sound (P : ProfileInequalities h x)
    {es : List Event} {initial z : ℤ} (ok : run initial es = some z) :
    (z:ℝ)/scale ≤ (es.map (Event.value h x)).sum := by
  simpa [potential,start,Point.val,P.zero] using go_sound P es start 0 initial 0 z ok

/-- A crossing inserts a point carrying zero coefficients. Its correctness is
checked by the same endpoint sign tests used at every other point. -/
def insertCut (p q : Point) (L H : ℤ) (acc : List Event) : List Event :=
  if score L H p * score L H q < 0 then
    ⟨⟨L.natAbs,(L-H).natAbs⟩,0,0⟩ :: acc
  else acc

def prepare (p : Point) (L H : ℤ) (acc : List Event) : List Event → List Event
  | [] => (insertCut p stop L H acc).reverse
  | e::es => prepare e.p (L+e.left) (H-e.right) (e :: insertCut p e.p L H acc) es

private lemma prepare_sum (p : Point) (L H : ℤ) (acc es : List Event) :
    ((prepare p L H acc es).map (Event.value h x)).sum =
      (es.map (Event.value h x)).sum + (acc.map (Event.value h x)).sum := by
  have hi (p q : Point) (L H : ℤ) (acc : List Event) :
      ((insertCut p q L H acc).map (Event.value h x)).sum =
        (acc.map (Event.value h x)).sum := by
    unfold insertCut
    split <;> simp [Event.value]
  induction es generalizing p L H acc with
  | nil => simp [prepare, List.map_reverse, hi]
  | cons e es ih =>
    rw [prepare,ih,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,hi]
    ring

def evaluate (es : List Event) : Option ℤ :=
  let initial := (es.map Event.right).sum
  run initial (prepare start 0 initial [] es)

theorem evaluate_sound (P : ProfileInequalities h x) {es : List Event} {z : ℤ}
    (ok : evaluate es = some z) :
    (z:ℝ)/scale ≤ (es.map (Event.value h x)).sum := by
  unfold evaluate at ok
  simpa only [prepare_sum,List.map_nil,List.sum_nil,add_zero] using run_sound P ok

structure Input where
  p : ℕ
  a : ℚ
  b : ℚ
  deriving Repr

def rounded (K : ℕ) (a : ℚ) : ℤ := ⌊(K:ℚ) * a + 1/2⌋

def event (D p : ℕ) (a b : ℤ) : Event :=
  ⟨⟨p,D⟩,a*p-b*D,a*((D:ℤ)-p)+b*D⟩

def Input.toEvent (D K : ℕ) (i : Input) : Event :=
  event D i.p (rounded K i.a) (rounded K i.b)

noncomputable def Input.value (D : ℕ) (h x : ℝ → ℝ) (i : Input) : ℝ :=
  (i.a:ℝ) * h (i.p/(D:ℝ)) + (i.b:ℝ) * x (i.p/(D:ℝ))

def check (D K : ℕ) (xs : List Input) : Option ℤ :=
  if 0 < D ∧ D ≤ 10^12 ∧ 0 < K ∧ (xs.all fun i ↦ decide (0 < i.p ∧ i.p < D)) then
    evaluate (xs.map (Input.toEvent D K))
  else none

private lemma rounded_error (K : ℕ) (a : ℚ) :
    |(rounded K a : ℝ) - K * (a:ℝ)| ≤ 1/2 := by
  have h : |(rounded K a : ℚ) - K*a| ≤ 1/2 := by
    unfold rounded
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (K*a+1/2), Int.lt_floor_add_one (K*a+1/2)]
  have hx := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hx
  exact hx

lemma event_value (D p : ℕ) (a b : ℤ) (hd : 0 < D) :
    (event D p a b).value h x =
      D * ((a:ℝ) * h (p/(D:ℝ)) + b * x (p/(D:ℝ))) := by
  simp only [event, Event.value, Point.val]
  push_cast
  field_simp
  ring

private theorem grid {p D : ℕ} (hd : D ≤ 10^12) (hₚ : 0 < p ∧ p < D) :
    InGrid (p / (D:ℝ)) := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hₚ.1.trans hₚ.2
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hₚ.1
  have hu : (p:ℝ) + 1 ≤ D := by exact_mod_cast hₚ.2
  have hv : (D:ℝ) ≤ 10^12 := by exact_mod_cast hd
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hd']
    linarith
  · rw [le_sub_comm, div_le_iff₀ hd']
    linarith

private lemma rounding_bound (P : ProfileInequalities h x) {D K : ℕ}
    (hd : 0 < D) (hu : D ≤ 10^12) (i : Input) (hi : 0 < i.p ∧ i.p < D) :
    (i.toEvent D K).value h x ≤
      D * (K * i.value D h x + 41/2) := by
  obtain ⟨h₁,h₂⟩ := P.grid_bounds (grid hu hi)
  have e₁ := mul_le_mul (rounded_error K i.a) h₁ (abs_nonneg _) (by norm_num)
  have e₂ := mul_le_mul (rounded_error K i.b) h₂ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at e₁ e₂
  rw [Input.toEvent,event_value _ _ _ _ hd,Input.value]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [(le_abs_self _).trans e₁,(le_abs_self _).trans e₂]

private lemma list_rounding_bound (P : ProfileInequalities h x) {D K : ℕ}
    (hd : 0 < D) (hu : D ≤ 10^12) (xs : List Input)
    (hxs : ∀ i ∈ xs, 0 < i.p ∧ i.p < D) :
    ((xs.map (Input.toEvent D K)).map (Event.value h x)).sum ≤
      D * (K * (xs.map (Input.value D h x)).sum + xs.length * (41/2)) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have h₁ := rounding_bound P (K := K) hd hu i (hxs i (by simp))
    have h₂ := ih (fun j hj ↦ hxs _ (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [h₁,h₂]

/-- Checked rounding from exact rational coefficients. The scale used for
the logarithms is independent of the coefficient precision K. -/
theorem check_sound (P : ProfileInequalities h x)
    {D K : ℕ} {xs : List Input} {z : ℤ} (ok : check D K xs = some z) :
    (z:ℝ) / (scale * (D:ℝ) * K) - xs.length * (41 / (2 * (K:ℝ))) ≤
      (xs.map (Input.value D h x)).sum := by
  unfold check at ok
  split at ok
  next hh =>
    obtain ⟨hd,hu,hk,hxs⟩ := hh
    simp only [List.all_eq_true,decide_eq_true_eq] at hxs
    have h := (evaluate_sound P ok).trans (list_rounding_bound P hd hu xs hxs)
    have hs : (0:ℝ) < scale := by unfold scale; positivity
    have hd' : (0:ℝ) < D := by positivity
    have hk' : (0:ℝ) < K := by positivity
    rw [← div_div, ← div_div]
    have hh := (div_le_iff₀ hd').mpr (h.trans_eq (mul_comm _ _))
    have hh' := div_le_div_of_nonneg_right hh hk'.le
    rw [add_div,mul_div_cancel_left₀ _ hk'.ne', mul_div_assoc] at hh'
    apply sub_le_iff_le_add.mpr
    simpa only [div_div] using hh'
  next => contradiction

end Shannon.Sweep

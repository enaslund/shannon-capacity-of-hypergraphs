module

public import Shannon.Antiderivatives

@[expose] public section

/-!
# Mixed interval tests with stopping

A step has one affine budget d+b*x and rescales the remainder by a.
We reflect the middle input about 1/2. Both stopping rules then have
their successful region on the right of an interval.
-/

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral

structure Step (R : Type) where
  d : R
  b : R
  a : R

section
variable {R : Type} [Field R]

def flip (i : Bool) (x : R) : R := if i then 1-x else x
def len (i : Bool) : R := if i then 1 else 2

def Step.start (S : Step R) (i : Bool) :=
  if i then S.a+1-S.d-S.b else S.d

def Step.span (S : Step R) (i : Bool) (f : Jet R) (w : R) : Jet R :=
  let T (l : R) := Jet.shift (Jet.prim f) (S.b/S.a) ((S.start i-l)/S.a)
  fun n x => S.a * (T 0 n x - T w n x)

def Step.sum (S : Step R) (e : R) (i : Bool) (f : Jet R) :=
  if i then S.span i f e + S.span i f (1-e) else S.span i f 1

def data [LinearOrder R] (e : R) (i : Bool) : List (Step R) → (ℕ → R) → Jet R
  | [], w => Jet.above true (if i then 1 else 0) (Jet.flat (w 0))
  | S :: L, w => Jet.stop (len i) (w 0) (S.sum e i (data e i L (fun n => w (n+1))))

def total [LinearOrder R] (e : R) (L : List (Step R)) (w : ℕ → R) :=
  let pay (i) := data e i L w 1 (len i) - data e i L w 1 0
  pay false + pay true

end

def Step.Good (S : Step ℝ) := 0 < S.b ∧ 0 < S.a

lemma Step.span_valid {S : Step ℝ} (hs : S.Good) {F} (hF : Jet.Valid F) (w i) :
    Jet.Valid (S.span i F w) := by
  have h := hF.integral.moved (div_pos hs.1 hs.2).ne'
  exact ((h _).sub (h _)).mul _

lemma valid (e : ℝ) (i) {L : List (Step ℝ)} (h : ∀ S ∈ L, S.Good) (w) :
    Jet.Valid (data e i L w) := by
  induction L generalizing w with
  | nil => exact (Jet.Valid.constant _).over _ _
  | cons S L ih =>
    rw [data]
    have hs := h S (by simp)
    have hf := ih (fun t ht => h t (by simp [ht])) (fun n => w (n+1))
    apply Jet.Valid.stopped
    unfold Step.sum
    split
    · exact (Step.span_valid hs hf _ _).add (Step.span_valid hs hf _ _)
    exact Step.span_valid hs hf _ _

lemma Step.window {S : Step ℝ} (hs : S.Good) {F} (hF : Jet.Valid F) (i : Bool) (w x) :
    S.span i F w 0 x = ∫ t in (0:ℝ)..w, F 0 ((S.start i+S.b*x-t)/S.a) := by
  let z := S.start i+S.b*x
  rw [integral_comp_sub_left (fun t => F 0 (t/S.a)),integral_comp_div _ hs.2.ne',
    smul_eq_mul,(hF 0).2]
  simp only [span,Jet.shift,Jet.prim,pow_zero,div_one,zero_add]
  congr 2 <;> congr 1 <;> ring

lemma Step.window_int {S : Step ℝ} (hs : S.Good) {F} (hF : Jet.Valid F) (u v y) :
    IntervalIntegrable (fun t : ℝ => F 0 ((y-t)/S.a)) volume u v := by
  have h := (hF.moved (neg_ne_zero.mpr (one_div_ne_zero hs.2.ne')) (y/S.a) 0).1 u v
  convert h using 1
  ext t
  simp only [Jet.shift,pow_zero,div_one]
  congr 1
  ring

variable [regime : Policy] {V : Prices} (P : Probe V)

def transform (d b : ℝ) (hb : 0 < b) : Probe V where
  base := P.base
  op := P.op
  pos := P.pos
  sets i := {t | (d+b*t.1,t.2) ∈ P.sets i}
  opens i := (P.opens i).preimage (show Continuous (fun t : ℝ × P.base => (d+b*t.1,t.2))
    by fun_prop)
  sub i t h := P.sub i (d+b*t.1,t.2) h
  mixed := by
    intro x y z _ _ _ h a b' c
    exact P.mixed (by linarith [mul_le_mul_of_nonneg_left h hb.le]) a b' c

lemma transform_earn (d b hb i x) :
    (P.transform d b hb).earn i x = P.earn i (d+b*x) := rfl

def finish : Probe V :=
  ((P.transform 0 (1/5) (by norm_num)).stop).transform 0 5 (by norm_num)

lemma finish_earn {i x} (h : x ∈ Ioo 0 (len i)) :
    P.finish.earn i (flip i x) = P.earn i (flip i x) := by
  have a : stay i (0+5*flip i x) := by
    cases i <;> simp [stay,flip,len,Tests.count] at * <;> constructor <;> linarith
  rw [finish,transform_earn,stayed _ _ a,transform_earn,show 0+(1:ℝ)/5*(0+5*flip i x)=flip i x by ring]

lemma finish_full {i x} (h : len i < x) :
    P.finish.earn i (flip i x) = 1 := by
  have a : win i (0+5*flip i x) := by cases i <;> simp [win,flip,len] at * <;> linarith
  rw [finish,transform_earn,stopped _ _ a]

def terminal (V : Prices) : Probe V where
  base := interval 0
  op := by rw [interval_support]; exact band_open _ _
  pos := (by norm_num : (0:ℝ) < 1/2).trans_le (V.interval_lower le_rfl)
  sets i := {x | (if i then x.1 < 0 else 0 < x.1) ∧ x.2 ∈ (interval 0).support}
  opens i := by
    have hh : IsOpen (interval 0).support := by rw [interval_support]; exact band_open _ _
    cases i
    · exact (isOpen_lt continuous_const continuous_fst).inter (hh.preimage continuous_snd)
    exact (isOpen_lt continuous_fst continuous_const).inter (hh.preimage continuous_snd)
  sub _ _ h := h.2
  mixed := by
    intro x y z _ _ _ h a b c
    have a' : 0 < x := a.1
    have b' : y < 0 := b.1
    have c' : 0 < z := c.1
    linarith

lemma terminal_earn (V : Prices) {i x} (h : (if i then (1:ℝ) else 0) < x) :
    (terminal V).earn i (flip i x) = 1 := by
  have he : (terminal V).part i (flip i x) = (terminal V).base.support := by
    ext t
    refine ⟨fun a => a.2,fun h₁ => ⟨?_,h₁⟩⟩
    cases i <;> simp [flip] at * <;> linarith
  rw [earn,he,V.pay_full,div_self (terminal V).pos.ne']

end
end Shannon.Probe

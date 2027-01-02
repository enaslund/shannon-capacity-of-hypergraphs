module

public import Shannon.Run

@[expose] public section

/-!
# Rational certificates for mixed tests

The computation of a prefix is linear in the payments for stopping
at each depth. For an affine payment, evaluating twice over the
rationals suffices for every possible real price.
-/

namespace Shannon
open MeasureTheory Set

namespace Jet

def Line (u : ℝ) (F : Jet ℝ) (A B : Jet ℚ) :=
  ∀ (n : ℕ) (x : ℚ), F n x = (A n x : ℝ) - B n x * u

namespace Line
variable {u : ℝ} {F G : Jet ℝ} {A B C D : Jet ℚ}

lemma flat (a b : ℚ) (u : ℝ) : Line u (Jet.flat ((a:ℝ)-b*u)) (Jet.flat a) (Jet.flat b) := by
  intro n x
  unfold Jet.flat
  push_cast
  ring

lemma sub (h : Line u F A B) (k : Line u G C D) : Line u (F-G) (A-C) (B-D) := by
  intro n x
  simp only [Pi.sub_apply,h n x,k n x]
  push_cast
  ring

lemma add (h : Line u F A B) (k : Line u G C D) : Line u (F+G) (A+C) (B+D) := by
  intro n x
  simp only [Pi.add_apply,h n x,k n x]
  push_cast
  ring

lemma shift (h : Line u F A B) (a b : ℚ) :
    Line u (Jet.shift F a b) (Jet.shift A a b) (Jet.shift B a b) := by
  intro n x
  unfold Jet.shift
  rw [← Rat.cast_mul,← Rat.cast_add,h n]
  push_cast
  ring

lemma prim (h : Line u F A B) : Line u (Jet.prim F) (Jet.prim A) (Jet.prim B) :=
  fun n => h (n+1)

lemma anchor (h : Line u F A B) (y : ℚ) (n) (x : ℚ) :
    Jet.anchor (y:ℝ) n F x = ↑(Jet.anchor y n A x : ℚ) - ↑(Jet.anchor y n B x : ℚ) * u := by
  induction n generalizing F A B with
  | zero => exact h _ _
  | succ n ih =>
    simp only [Jet.anchor,h 1 y]
    exact ih (h.prim.sub (flat _ _ _))

lemma above (h : Line u F A B) (s) (y : ℚ) :
    Line u (Jet.above s y F) (Jet.above s y A) (Jet.above s y B) := by
  intro n x
  simp only [Jet.above,Rat.cast_lt,Rat.cast_le]
  split_ifs <;> first | exact h.anchor y n x | simp

lemma stop (h : Line u F A B) (L w v : ℚ) :
    Line u (Jet.stop L ((w:ℝ)-v*u) F) (Jet.stop L w A) (Jet.stop L v B) := by
  simpa only [Jet.stop,Rat.cast_zero] using
    ((h.above true 0).sub (h.above false L)).add ((flat w v u).above true L)

end Line
end Jet

namespace Probe
open Jet

def Step.real (S : Step ℚ) : Step ℝ := ⟨S.d,S.b,S.a⟩

lemma Step.real_start (S : Step ℚ) (i) : S.real.start i = S.start i := by
  cases i <;> simp [real,start]

lemma Step.line {u : ℝ} {F A B} (S : Step ℚ) (i) (h : Line u F A B) (w : ℚ) :
    Line u (S.real.span i F w) (S.span i A w) (S.span i B w) := by
  let T (f : Jet ℚ) (l : ℚ) := shift (prim f) (S.b/S.a) ((S.start i-l)/S.a)
  have hb (l : ℚ) : Line u
      (shift (prim F) (S.real.b/S.real.a) ((S.real.start i-l)/S.real.a)) (T A l) (T B l) := by
    rw [real_start]
    simpa [real,T] using h.prim.shift (S.b/S.a) ((S.start i-l)/S.a)
  have hz := hb 0
  rw [Rat.cast_zero] at hz
  intro n x
  simp only [span]
  rw [hz n x,hb w n x]
  simp only [T,real]
  push_cast
  ring

lemma line (e : ℚ) (i : Bool) (L : List (Step ℚ)) (w v : ℕ → ℚ) (u : ℝ) :
    Line u (data e i (L.map Step.real) (fun n => (w n:ℝ)-v n*u)) (data e i L w) (data e i L v) := by
  induction L generalizing w v with
  | nil =>
    cases i
    · simpa [data] using (Line.flat (w 0) (v 0) u).above true 0
    simpa [data] using (Line.flat (w 0) (v 0) u).above true 1
  | cons S L ih =>
    have h := ih (fun n => w (n+1)) (fun n => v (n+1))
    have hs : Line u (S.real.sum e i (data e i (L.map Step.real)
        (fun n => (w (n+1):ℝ)-v (n+1)*u)))
        (S.sum e i (data e i L (fun n => w (n+1))))
        (S.sum e i (data e i L (fun n => v (n+1)))) := by
      cases i
      · simpa [Step.sum] using S.line false h 1
      simpa [Step.sum] using (S.line true h e).add (S.line true h (1-e))
    have hl : ((len i : ℚ):ℝ) = len i := by cases i <;> simp [len]
    simpa only [List.map_cons,data,hl] using hs.stop (len i) (w 0) (v 0)

lemma total_line (e : ℚ) (L : List (Step ℚ)) (w v : ℕ → ℚ) (u : ℝ) :
    total (e:ℝ) (L.map Step.real) (fun n => (w n:ℝ)-v n*u) =
      ↑(total e L w:ℚ) - ↑(total e L v:ℚ)*u := by
  have ha (i) := line e i L w v u 1 (len i)
  have hb (i) := line e i L w v u 1 0
  have hl (i) : ((len i : ℚ):ℝ) = len i := by cases i <;> simp [len]
  simp only [hl] at ha
  simp only [Rat.cast_zero] at hb
  simp only [total,ha,hb]
  push_cast
  ring

end Probe
end Shannon

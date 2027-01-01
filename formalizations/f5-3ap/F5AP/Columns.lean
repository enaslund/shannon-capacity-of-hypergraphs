module

public import F5AP.Differences

/-!
# Integer units for the refined bound

Each three-digit block uses a unit of 10⁻⁴⁴. Round upper costs up and
lower prices down. The extra unit in the denominator of u allows for
a fractional part in the measured value of the eight-point alphabet.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined.Num

def target : ℝ := 3.341473276251713614155991730449

def k : ℕ := 10^44
def p : ℕ := 331758964083990190496102153039834512210000000
def g : ℕ := 705083637603315826634561598206018921991000000
def w : ℕ := 612494686893357107797644019726778068533000000
def u := k*(38*k+p+w)/(g+1-2*k)
def d : ℕ := 3730903159369865542098795182818269447800699356
def e : ℕ := 3704236020820990963673392987091260282795791799

def auxX : ℕ := 53264152848013149348779425139358850923047528
def mainX : ℕ := 51024758318512433926212507256575896695541459

end Shannon.Five.Refined.Num

/-!
## Testing matrices on one column

It is enough to follow a single positive column around the period.
An intermediate output may be decreased before the next matrix acts.
-/

namespace Shannon.Five
open Tensor

namespace Mat

def top (L : Mat) (x y : ℕ) := L.a*x+L.b*y
def bot (L : Mat) (x y : ℕ) := L.c*x+L.f*y

lemma top_mul (L R : Mat) (x y : ℕ) :
    (L.mul R).top x y = L.top (R.top x y) (R.bot x y) := by
  simp only [top,bot,mul]; ring

lemma bot_mul (L R : Mat) (x y : ℕ) :
    (L.mul R).bot x y = L.bot (R.top x y) (R.bot x y) := by
  simp only [top,bot,mul]; ring

variable {T : Graph} {v : Global T} {L R : Mat} {x y a b c d : ℕ}

/-- The two outputs on x,y dominate a,b. -/
abbrev Sends (L : Mat) (x y a b : ℕ) := a ≤ L.top x y ∧ b ≤ L.bot x y

lemma Sends.mul (h : L.Sends a b c d) (g : R.Sends x y a b) : (L.mul R).Sends x y c d := by
  rw [Sends,top_mul,bot_mul]
  exact ⟨h.1.trans (Nat.add_le_add (Nat.mul_le_mul_left _ g.1) (Nat.mul_le_mul_left _ g.2)),
    h.2.trans (Nat.add_le_add (Nat.mul_le_mul_left _ g.1) (Nat.mul_le_mul_left _ g.2))⟩

lemma Sends.weaken (h : L.Sends x y a b) (h₁ : c ≤ a) (h₂ : d ≤ b) : L.Sends x y c d :=
  ⟨h₁.trans h.1,h₂.trans h.2⟩

lemma Sends.impossible (s : L.Sends x y ((L.cost+1)*x) ((L.cost+1)*y))
    (h : Valid v L) (hc : 0 < L.cost) (hx : 0 < x) : False :=
  h.impossible x y hc hx s.1 s.2

end Mat

namespace Refined

/-- A lower layer followed on the right by the upper positions. -/
structure Scheme where
  k : ℕ
  d : ℕ
  e : ℕ
  bill : ℕ → ℕ → Bill
  q : ℕ → ℕ
  upper : ℕ → Mat

namespace Scheme

variable (s : Scheme)

def mat (p u g : ℕ) : Mat :=
  ((s.bill p u).mat s.k p u g s.d s.e (s.q p)).mul (s.upper p)

def gain (x y p u : ℕ) := (s.bill p u).marks s.k p*(s.upper p).top x y
def top (x y g p u : ℕ) := (s.mat p u g).top x y
def bot (x y g p u : ℕ) := (s.mat p u g).bot x y

lemma top_add (x y p u g h : ℕ) :
    s.top x y (g+h) p u = s.top x y g p u+s.gain x y p u*h := by
  simp only [top,mat,Mat.mul,Mat.top,Bill.mat,Bill.left,gain]
  ring

lemma bot_add (x y p u g h : ℕ) :
    s.bot x y (g+h) p u = s.bot x y g p u := rfl

structure Good (s : Scheme) : Prop where
  prices : BillRise s.bill
  lower : Rises (fun p _ => s.q p)
  first : ∀ x y, Rises (fun p _ => (s.upper p).top x y)
  second : ∀ x y, Rises (fun p _ => (s.upper p).bot x y)

variable {s}

lemma Good.gain (h : s.Good) (x y : ℕ) : Rises (s.gain x y) :=
  (h.prices.marks s.k).mul (h.first x y)

lemma Good.top (h : s.Good) (x y g : ℕ) : Rises (s.top x y g) := by
  unfold Scheme.top mat
  simp only [Mat.top_mul]
  exact ((h.prices.left s.k g).mul (h.first x y)).add ((h.prices.pairs s.k).mul (h.second x y))

lemma Good.bot (h : s.Good) (x y g : ℕ) : Rises (s.bot x y g) := by
  unfold Scheme.bot mat
  simp only [Mat.bot_mul]
  exact (((Rises.const (36*s.k*(36*s.k)*(36*s.k))).mul
    h.prices.ordinary.rises).mul (h.first x y)).add (h.lower.mul (h.second x y))

end Scheme
end Refined
end Shannon.Five

/-!
## Trading the eight-point price for the return price

Write the eight-point price as g+h. The eleven-point price can drop
by at most two units per unit of h and one per unit lost on the line.
On the chosen column we test that the gain covers the first loss.
The remaining loss matters only in the auxiliary period.
-/

namespace Shannon.Five.Refined

def diff (f : ℕ → ℕ → ℕ) (p u : ℕ) := f p (u+1)-f p u

def loss (f : ℕ → ℕ → ℕ) (p u : ℕ) := (f (p+1) u-f p u)+diff f p u

lemma Rises.trade {f : ℕ → ℕ → ℕ} (e : Rises f) {p u a b h c : ℕ}
    (hp : a ≤ p) (hu : b ≤ u) (hb : u-b ≤ p-a+2*h) (hc : 2*diff f p u ≤ c) :
    f p u ≤ f a b + c*h + loss f p u*(p-a) := by
  have m := Nat.mul_le_mul_left (diff f p u) hb
  have n := Nat.mul_le_mul_right h hc
  have g := (e hp hu).bound
  unfold loss diff at *
  linarith only [m,n,g]

namespace Scheme

variable {s : Scheme} {x y a b p u g h : ℕ}

abbrev Test (s : Scheme) (x y p u g : ℕ) :=
  2*diff (s.top x y g) p u ≤ s.gain x y (3*s.k) 0 ∧ 2*diff (s.bot x y g) p u ≤ 0

lemma Good.compare (e : s.Good) (t : s.Test x y p u g)
    (ha : 3*s.k ≤ a) (hp : a ≤ p) (hu : b ≤ u) (hb : u-b ≤ p-a+2*h) :
    s.top x y g p u ≤ s.top x y (g+h) a b+loss (s.top x y g) p u*(p-a) ∧
    s.bot x y g p u ≤ s.bot x y (g+h) a b+loss (s.bot x y g) p u*(p-a) := by
  rw [s.top_add,s.bot_add]
  refine ⟨(e.top x y g).trade hp hu hb
    (t.1.trans ((e.gain x y).mono ha (Nat.zero_le b))),?_⟩
  simpa only [zero_mul,add_zero] using (e.bot x y g).trade hp hu hb t.2

lemma Good.send (e : s.Good) (t : s.Test x y p u g)
    (ha : 3*s.k ≤ p) (hu : b ≤ u) (hb : u-b ≤ 2*h) :
    (s.mat p b (g+h)).Sends x y (s.top x y g p u) (s.bot x y g p u) := by
  have m := e.compare t ha le_rfl hu (h := h) (by simpa only [Nat.sub_self,zero_add])
  simp only [Nat.sub_self,mul_zero,add_zero] at m
  exact m

end Scheme
end Shannon.Five.Refined

/-!
## Upper positions and the three schemes

A unit lost on the line saves at least eleven units on the cost
of the restricted triple, since the other two coordinates cost
more than eleven together.
-/

namespace Shannon.Five.Refined.Num
open Tensor

def budget (a : ℕ) := e-11*(p-a)

def upper (a : ℕ) := (seven k a d).mul (star k w d)
def aux : Scheme := ⟨k,d,d*(d*(d*width d 5)),Bill.twelve k,q12 k,fun a => eight k a d (budget a)⟩
def first : Scheme := ⟨k,d,d*(d*(d*width d 4)),Bill.eleven k,q11 k,upper⟩
def last : Scheme := ⟨k,d,d*(d*(d*width d 5)),Bill.twelve k,q12 k,upper⟩

local macro "rise" : tactic => `(tactic|
  repeat' first | exact Rises.const _ | exact Rises.fst | exact Rises.sub _
                | apply Rises.add | apply Rises.mul)

lemma rises₁₂ (t : ℕ) : Rises (fun a _ => q12 t a) := by rise
lemma rises₁₁ (t : ℕ) : Rises (fun a _ => q11 t a) := by rise

lemma eight_rises (t d : ℕ) (f : ℕ → ℕ) (x y : ℕ) :
    Rises (fun a _ => (eight t a d (f a)).top x y) ∧
    Rises (fun a _ => (eight t a d (f a)).bot x y) := by constructor <;> rise

lemma seven_rises (t d : ℕ) (M : Mat) (x y : ℕ) :
    Rises (fun a _ => ((seven t a d).mul M).top x y) ∧
    Rises (fun a _ => ((seven t a d).mul M).bot x y) := by
  simp only [Mat.top_mul,Mat.bot_mul]
  constructor <;> rise

lemma aux_good : aux.Good :=
  ⟨BillRise.twelve k,rises₁₂ k,fun x y => (eight_rises k d budget x y).1,
    fun x y => (eight_rises k d budget x y).2⟩

lemma first_good : first.Good :=
  ⟨BillRise.eleven k,rises₁₁ k,fun x y => (seven_rises k d (star k w d) x y).1,
    fun x y => (seven_rises k d (star k w d) x y).2⟩

lemma last_good : last.Good :=
  ⟨BillRise.twelve k,rises₁₂ k,first_good.first,first_good.second⟩

variable {T : Graph} {v : Global T} {a b h : ℕ} (K : Lines v d k a)
  (hp : 3*k ≤ a) (he : Eleven K b) (hg : h*K.unit ≤ val v (pts Eight.letters))

include K hp he hg

lemma aux_valid (r : val v restricted ≤ budget a*K.unit) :
    Mat.Valid v (aux.mat a b h) :=
  (twelve_valid K hp he hg).mul (eight_valid K hp r)

lemma period_valid (hw : w*K.unit ≤ Seven.bound) :
    Mat.Valid v ((first.mat a b h).mul (last.mat a b h)) := by
  have u := (seven_valid K hp).mul (star_valid K hw)
  exact ((eleven_valid K hp he hg).mul u).mul ((twelve_valid K hp he hg).mul u)

end Shannon.Five.Refined.Num

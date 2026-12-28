module

public import Shannon.AdmOffer
public import Shannon.AdmRegister
public import Shannon.AdmValCost

@[expose] public section

/-!
# Pivots in signed products

Take a signed factor with a free weight vector, then a list of signed factors
of value one. In each auxiliary factor some letters preserve the parity of
the main sign. The others reverse it. Keep one ordinary word for each string
of auxiliary letters and insert additional words at a chosen pivot letter.
The pivot changes the displayed letter to zero and ends the path.

The proof works for lists of arbitrary length, including boundary contacts.
It checks the two local pivot modes and propagates a region invariant over
the list. No enumeration of the full product is needed.
-/

namespace Shannon.Adm.Pivot
open Tensor Region Shannon.Adm.Partition
open AdmVal (Budget)

/-- Mode codes 1 and 2 of the signed pivot schedule. -/
inductive Mode where
  | one
  | two
  deriving DecidableEq

def Mode.source : Mode → Sign
  | .one => 1
  | .two => 2

def Mode.keep : Mode → Sign → Bool
  | .one, i => i == 1
  | .two, i => i != 2

private theorem Mode.ne_zero (m : Mode) : m.source ≠ 0 := by
  cases m <;> decide

/-- A weak reading through the pivot and two continuations of the same
parity has a common nonzero letter in both continuations. -/
theorem Mode.read (m : Mode) : ∀ i j, Ak 2 m.source i j →
    m.keep i = m.keep j → i = j ∧ i ≠ 0 := by
  cases m <;> decide

private theorem cycle : ∀ i j k, Ak 2 i j k → Ak 2 j k i := by decide

/-- The all-zero word has a diagonal link in every signed product. -/
private structure Origin {α : Type} (D : Host α) where
  zero : α
  link : ∀ x y, D.H zero x y → x = y
  rot : ∀ x y z, D.H x y z → D.H y z x

variable {α : Type} {D : Host α} {V : Global adm}

noncomputable section

private def base (w : Sign → ℝ) : Origin (ground Target.signed w) :=
  ⟨0,show ∀ i j : Sign, Ak 2 0 i j → i = j by decide,cycle⟩

private def Origin.extend (o : Origin D) (w : Sign → ℝ) :
    Origin (cross (ground Target.signed w) D) :=
  ⟨(0,o.zero),fun _ _ h => Prod.ext ((base w).link _ _ h.1) (o.link _ _ h.2),
    fun _ _ _ h => ⟨cycle _ _ _ h.1,o.rot _ _ _ h.2⟩⟩

/-- An isolated extra point adds its full weight. -/
private lemma adjoin {P : α → Prop} {t : ℝ} (o : Origin D)
    (h : Can V D P t) (e : α) (he : 0 ≤ D.w e)
    (one : ∀ x y, P x → P y → D.H e x y → False)
    (two : ∀ x, P x → D.H e e x → False) :
    Can V D (fun x => P x ∨ x = e) (t + D.w e) := by
  have g : Can V D (fun x => x = e) (D.w e) := Can.point rfl he rfl
  rcases h with ht|h
  · rw [ht,zero_add]
    exact g.weaken fun _ => Or.inr
  rcases g with hg|g
  · rw [hg,add_zero]
    exact Can.weaken (Or.inr h) fun _ => Or.inl
  refine Or.inr (Region.pair (s := false) h g (fun _ => Or.inl) (fun _ => Or.inr) ?_)
  intro i j k x y z hx hy hz hh
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact ⟨rfl,rfl⟩
  · change z = e at hz
    subst z
    exact (one _ _ hx hy (o.rot _ _ _ (o.rot _ _ _ hh))).elim
  · change y = e at hy
    subst y
    exact (one _ _ hz hx (o.rot _ _ _ hh)).elim
  · change y = e at hy
    change z = e at hz
    subst y z
    exact (two _ hx (o.rot _ _ _ hh)).elim
  · change x = e at hx
    subst x
    exact (one _ _ hy hz hh).elim
  · change x = e at hx
    change z = e at hz
    subst x z
    exact (two _ hy (o.rot _ _ _ (o.rot _ _ _ hh))).elim
  · change x = e at hx
    change y = e at hy
    subst x y
    exact (two _ hz hh).elim
  · exact ⟨rfl,rfl⟩

private def ordinary (m : Mode) (P Q : α → Prop) (x : Sign × α) :=
  if m.keep x.1 then P x.2 else Q x.2

private def regular (m : Mode) (P Q : α → Prop) (i : Sign) (x : Sign × α) :=
  x.1 = i ∧ ordinary m P Q x

private def extra (o : Origin D) (m : Mode) := (m.source,o.zero)

private def full (o : Origin D) (m : Mode) (P Q : α → Prop) (x : Sign × α) :=
  ordinary m P Q x ∨ x = extra o m

private def branch (o : Origin D) (m : Mode) (P Q : α → Prop)
    (i : Sign) (x : Sign × α) :=
  regular m P Q i x ∨ i = 0 ∧ x = extra o m

private structure Separate (o : Origin D) (P Q : α → Prop) : Prop where
  disjoint : ∀ x, P x → Q x → False
  noLeft : ¬ P o.zero
  noRight : ¬ Q o.zero

variable {P Q : α → Prop} {m : Mode} {w : Sign → ℝ}

/-- The pivot occupies branch zero. A crossing with two continuations
needs another branch, shared by both. -/
private lemma one_extra {o : Origin D} (d : Separate o P Q) {i j : Sign} {x y : Sign × α}
    (hx : regular m P Q i x) (hy : regular m P Q j y)
    (h : (cross (ground Target.signed w) D).H (extra o m) x y) :
    i = j ∧ i ≠ 0 := by
  have e : x.2 = y.2 := o.link _ _ h.2
  obtain ⟨rfl,hx⟩ := hx
  obtain ⟨rfl,hy⟩ := hy
  apply m.read _ _ h.1
  unfold ordinary at hx hy
  rw [e] at hx
  split at hx <;> split at hy
  · simp_all only
  · exact (d.disjoint _ hx hy).elim
  · exact (d.disjoint _ hy hx).elim
  · simp_all only

private lemma two_extra {o : Origin D} (d : Separate o P Q) {i : Sign} {x : Sign × α}
    (hx : regular m P Q i x)
    (h : (cross (ground Target.signed w) D).H (extra o m) (extra o m) x) :
    False := by
  have e : o.zero = x.2 := o.link _ _ h.2
  have a := hx.2
  unfold ordinary at a
  rw [← e] at a
  split at a
  · exact d.noLeft a
  · exact d.noRight a

private lemma read_branch {o : Origin D} (d : Separate o P Q) {i j k : Sign} {x y z : Sign × α}
    (hx : branch o m P Q i x) (hy : branch o m P Q j y) (hz : branch o m P Q k z)
    (h : (cross (ground Target.signed w) D).H x y z) : Ak 2 i j k := by
  have h' := (o.extend w).rot _ _ _ h
  have h'' := (o.extend w).rot _ _ _ h'
  rcases hx with hx | ⟨rfl,rfl⟩ <;> rcases hy with hy | ⟨rfl,rfl⟩ <;>
    rcases hz with hz | ⟨rfl,rfl⟩
  · rw [← hx.1,← hy.1,← hz.1]
    exact h.1
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,(one_extra d hx hy h'').1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(one_extra d hz hx h').1.symm⟩)))
  · exact (two_extra d hx h').elim
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,(one_extra d hy hz h).1⟩))
  · exact (two_extra d hy h'').elim
  · exact (two_extra d hz h).elim
  · exact Ak_diag _ _

/-- The four numbers at a single position are the total preserved and
reversed masses, the pivot contribution and the zero-letter weight. -/
structure Step (τ : Type) where
  g : τ
  r : τ
  t : τ
  h : τ

def Step.ofMode (m : Mode) (v f : Tr ℝ) : Step ℝ :=
  match m with
  | .one => ⟨f.b*v.b, f.a*v.a+f.c*v.c, f.a*v.b, v.a⟩
  | .two => ⟨f.a*v.a+f.b*v.b, f.c*v.c, f.a*v.c, v.a⟩

/-- Unit weights and a nonnegative supporting form suffice. The form
need not attain at the chosen weight vector. -/
def Paid (V : Global adm) (s : Step ℝ) :=
  ∃ m v f, unit V (vec v) ∧ N3 f ∧ Lower V f ∧ s = Step.ofMode m v f

private def prices (m : Mode) (w : Sign → ℝ) (a b z : ℝ) (i : Sign) :=
  w i * (if m.keep i then a else b) + if i = 0 then w m.source * z else 0

private def total (s : Step ℝ) (a b z : ℝ) := s.g*a + s.r*b + s.t*z

private lemma price_gate {v f : Tr ℝ} {R : α → Prop} {B : Sign → α → Prop} {a b z : ℝ}
    (nf : N3 f) (lf : Lower V f) (m : Mode)
    (h : ∀ i, Can V D (B i) (prices m (vec v) a b z i))
    (mem : ∀ i x, B i x → R x)
    (test : ∀ i j k x y z, B i x → B j y → B k z → D.H x y z → Ak 2 i j k) :
    Can V D R (total (Step.ofMode m v f) a b z) := by
  let u := prices m (vec v) a b z
  have e : total (Step.ofMode m v f) a b z = f.a*u 0 + f.b*u 1 + f.c*u 2 := by
    cases m <;> simp [u,total,Step.ofMode,prices,vec,Mode.keep,Mode.source] <;> ring
  rw [e]
  have k := Can.gate Target.signed h mem test
  have hn : Nonneg u := fun i => (h i).nonneg
  have eq : ![u 0,u 1,u 2] = u := by funext i; fin_cases i <;> rfl
  refine k.le (add_nonneg (add_nonneg (mul_nonneg nf.1 (hn _)) (mul_nonneg nf.2.1 (hn _)))
    (mul_nonneg nf.2.2 (hn _))) ?_
  have hu := lf.closed nf.1 nf.2.1 nf.2.2 (hn 0) (hn 1) (hn 2)
  rw [A,eq] at hu
  exact hu

private lemma price_regular {a b : ℝ} (hw : Nonneg w)
    (hp : Can V D P a) (hq : Can V D Q b) (m : Mode) (i : Sign) :
    Can V (cross (ground Target.signed w) D) (regular m P Q i)
      (w i * (if m.keep i then a else b)) := by
  have h₁ : Can V (ground Target.signed w) (fun j => j = i) (w i) :=
    Can.point rfl (hw i) rfl
  have h₂ : Can V D (fun x => if m.keep i then P x else Q x)
      (if m.keep i then a else b) := by
    cases hi : m.keep i
    · simpa using hq
    · simpa using hp
  exact cross_can h₁ h₂ (by rintro _ _ rfl h; exact ⟨rfl,h⟩)

private lemma price_ordinary {v f : Tr ℝ} {a b : ℝ} (hw : Nonneg (vec v))
    (nf : N3 f) (lf : Lower V f)
    (hp : Can V D P a) (hq : Can V D Q b) (m : Mode) :
    Can V (cross (ground Target.signed (vec v)) D) (ordinary m P Q)
      (total (Step.ofMode m v f) a b 0) := by
  refine price_gate (B := regular m P Q) nf lf m ?_ (fun _ _ h => h.2) ?_
  · intro i
    simpa [prices] using price_regular hw hp hq m i
  · intro i j k x y z hx hy hz h
    rw [← hx.1,← hy.1,← hz.1]
    exact h.1

private lemma price_full {o : Origin D} {v f : Tr ℝ} {a b : ℝ}
    (d : Separate o P Q) (hn : Nonneg D.w) (hw : Nonneg (vec v))
    (nf : N3 f) (lf : Lower V f)
    (hp : Can V D P a) (hq : Can V D Q b) (m : Mode) :
    Can V (cross (ground Target.signed (vec v)) D) (full o m P Q)
      (total (Step.ofMode m v f) a b (D.w o.zero)) := by
  refine price_gate (B := branch o m P Q) nf lf m ?_ ?_
    (fun _ _ _ _ _ _ => read_branch d)
  · intro i
    by_cases hi : i = 0
    · subst i
      have h := adjoin (o.extend (vec v)) (price_regular hw hp hq m 0) (extra o m)
        (mul_nonneg (hw m.source) (hn _))
        (fun _ _ hx hy h => (one_extra d hx hy h).2 rfl)
        (fun _ hx h => two_extra d hx h)
      exact h.weaken fun _ => Or.imp_right (fun e => ⟨rfl,e⟩)
    · simp only [prices,hi,↓reduceIte,add_zero]
      exact (price_regular hw hp hq m i).weaken fun _ => Or.inl
  · intro i x h
    exact h.imp (fun r => r.2) (fun r => r.2)

/-- A pure ordinary path is still available after a pivot insertion. In
the opposite parity no ordinary path can use the new extra point. -/
private lemma preserve {o : Origin D} {F : α → Prop} (d : Separate o F Q)
    (sub : ∀ x, P x → F x) (w : Sign → ℝ) (m : Mode) :
    Separate (o.extend w) (full o m F Q) (ordinary m Q P) := by
  constructor
  · intro x hx hy
    rcases hx with hx | rfl
    · unfold ordinary at hx hy
      cases he : m.keep x.1 <;> simp [he] at hx hy
      · exact d.disjoint _ (sub _ hy) hx
      · exact d.disjoint _ hx hy
    · unfold ordinary at hy
      split at hy
      · exact d.noRight hy
      · exact d.noLeft (sub _ hy)
  · rintro (h|h)
    · unfold ordinary at h
      split at h
      · exact d.noLeft h
      · exact d.noRight h
    · exact m.ne_zero (congrArg Prod.fst h.symm)
  · intro h
    unfold ordinary at h
    split at h
    · exact d.noRight h
    · exact d.noLeft (sub _ h)

end

/-- The three coefficients of a form and the two products needed to
compose consecutive lists of positions. -/
@[ext] structure Row (τ : Type) where
  center : τ
  even : τ
  odd : τ
  preserved : τ
  background : τ

def Row.form {τ : Type} (r : Row τ) : Tr τ := ⟨r.center,r.even,r.odd⟩

def Row.initial {τ : Type} (nil one : τ) : Row τ := ⟨nil,one,nil,one,one⟩

def Step.row {τ : Type} (s : Step τ) : Row τ := ⟨s.t,s.g,s.r,s.g,s.h⟩

/-- Concatenate two lists. In the singleton case on the right, the
center becomes old center times the new background weight plus the
old prefix times the new pivot contribution. -/
def Row.join {τ : Type} (plus times : τ → τ → τ) (l r : Row τ) : Row τ :=
  ⟨plus (times l.center r.background) (times l.preserved r.center),
   plus (times r.even l.even) (times r.odd l.odd),
   plus (times r.even l.odd) (times r.odd l.even),
   times l.preserved r.preserved, times l.background r.background⟩

/-- Left-to-right evaluation, also used on directed arithmetic terms. -/
def run {τ : Type} (plus times : τ → τ → τ) (nil one : τ) (xs : List (Step τ)) : Row τ :=
  xs.foldl (fun r s => Row.join plus times r s.row) (Row.initial nil one)

noncomputable section

def eval (xs : List (Step ℝ)) : Row ℝ := run (· + ·) (· * ·) 0 1 xs

private def concat (l r : Row ℝ) := Row.join (· + ·) (· * ·) l r

private lemma assoc (a b c : Row ℝ) :
    concat (concat a b) c = concat a (concat b c) := by
  ext <;> simp only [concat,Row.join] <;> ring

private lemma fold (xs : List (Step ℝ)) (l : Row ℝ) :
    xs.foldl (fun r s => concat r s.row) l = concat l (eval xs) := by
  induction xs generalizing l with
  | nil => ext <;> simp [eval,run,Row.initial,concat,Row.join]
  | cons s xs ih =>
    have head : concat (Row.initial 0 1) s.row = s.row := by
      ext <;> simp [concat,Row.initial,Row.join]
    change xs.foldl _ (concat l s.row) =
      concat l (xs.foldl (fun r s => concat r s.row) (concat (Row.initial 0 1) s.row))
    rw [head,ih,ih,assoc]

private lemma eval_cons (s : Step ℝ) (xs) :
    eval (s :: xs) = concat s.row (eval xs) := by
  have head : concat (Row.initial 0 1) s.row = s.row := by
    ext <;> simp [concat,Row.initial,Row.join]
  change xs.foldl (fun r s => concat r s.row) (concat (Row.initial 0 1) s.row) = _
  rw [head,fold]

/-- The host already includes the main signed factor. The three
predicates carry the full selection, the ordinary selection alone
and the ordinary selection with its parity reversed. -/
private structure Witness (V : Global adm) (x y z : ℝ) (r : Row ℝ) where
  carrier : Type
  host : Host carrier
  origin : Origin host
  rich : carrier → Prop
  direct : carrier → Prop
  reverse : carrier → Prop
  budget : Budget V host (A V x y z)
  separate : Separate origin rich reverse
  subset : ∀ t, direct t → rich t
  background : host.w origin.zero = r.background*x
  center : Can V host rich (r.center*x + r.even*y + r.odd*z)
  left : Can V host direct (r.even*y + r.odd*z)
  right : Can V host reverse (r.odd*y + r.even*z)

variable {x y z : ℝ} {r : Row ℝ}

private def start (V : Global adm) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Witness V x y z (Row.initial 0 1) := by
  let v : Sign → ℝ := ![x,y,z]
  have hv : Nonneg v := by intro i; fin_cases i <;> assumption
  have l : Can V (ground Target.signed v) (fun i => i = 1) y := Can.point rfl hy rfl
  have r : Can V (ground Target.signed v) (fun i => i = 2) z := Can.point rfl hz rfl
  refine ⟨Sign,ground Target.signed v,base v,(· = 1),(· = 1),(· = 2),
    Budget.model V _ hv,⟨?_,?_,?_⟩,fun _ h => h,?_,?_,?_,?_⟩
  · exact show ∀ i : Sign, i = 1 → i = 2 → False by decide
  · exact show (0 : Sign) ≠ 1 by decide
  · exact show (0 : Sign) ≠ 2 by decide
  · exact (one_mul x).symm
  · simpa [Row.initial] using l
  · simpa [Row.initial] using l
  · simpa [Row.initial] using r

private def Witness.prepend (b : Witness V x y z r) (m : Mode) (v f : Tr ℝ)
    (hv : unit V (vec v)) (nf : N3 f) (lf : Lower V f) :
    Witness V x y z (concat (Step.ofMode m v f).row r) := by
  have h := Budget.model V Target.signed hv.1
  rw [hv.2] at h
  have cost := h.pair b.budget
  rw [one_mul] at cost
  refine ⟨Sign × b.carrier,_,b.origin.extend (vec v),full b.origin m b.rich b.reverse,
    ordinary m b.direct b.reverse,ordinary m b.reverse b.direct,cost,
    preserve b.separate b.subset _ m,?_,?_,?_,?_,?_⟩
  · intro p hp
    left
    unfold ordinary at hp ⊢
    split at hp <;> rename_i e
    · rw [ite_eq_left e]
      exact b.subset _ hp
    · rw [ite_eq_right e]
      exact hp
  · change v.a * b.host.w b.origin.zero = _
    rw [b.background]
    cases m <;> simp [concat,Row.join,Step.row,Step.ofMode,mul_assoc]
  · have g := price_full b.separate b.budget.nonneg hv.1 nf lf b.center b.right m
    rw [b.background] at g
    convert g using 1
    simp only [concat,Row.join,Step.row,total]
    ring
  · convert price_ordinary hv.1 nf lf b.left b.right m using 1
    simp only [concat,Row.join,Step.row,total]
    ring
  · convert price_ordinary hv.1 nf lf b.right b.left m using 1
    simp only [concat,Row.join,Step.row,total]
    ring

private lemma construct (V : Global adm) (xs : List (Step ℝ)) (h : ∀ s ∈ xs, Paid V s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : Nonempty (Witness V x y z (eval xs)) := by
  induction xs with
  | nil => exact ⟨start V hx hy hz⟩
  | cons s xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    obtain ⟨b⟩ := ih tail
    obtain ⟨m,v,f,hv,nf,lf,rfl⟩ := head
    rw [eval_cons]
    exact ⟨b.prepend m v f hv nf lf⟩

/-- Signed pivot inequality, including zero input coordinates. -/
theorem bound (V : Global adm) (xs : List (Step ℝ)) (h : ∀ s ∈ xs, Paid V s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (eval xs).center*x + (eval xs).even*y + (eval xs).odd*z ≤ A V x y z := by
  obtain ⟨b⟩ := construct V xs h hx hy hz
  exact b.budget.bound b.center

/-- The result is a lower form in the existing signed bank. -/
theorem lower (V : Global adm) (xs : List (Step ℝ)) (h : ∀ s ∈ xs, Paid V s) :
    Lower V (eval xs).form :=
  fun _ _ _ hx hy hz => bound V xs h hx.le hy.le hz.le

end
end Shannon.Adm.Pivot

namespace Shannon.Adm.Pivot
open Tensor Shannon.Adm.Partition
open AdmCircuit (Family Frequency Realized IsContact)

/-! ## Directed arithmetic for packed signed contacts -/

/-- The low nibble selects a mode, the rest is an ordinary contact index. -/
def legal (s : Book) (k : ℕ) : Prop :=
  (k % 16 = 1 ∨ k % 16 = 2) ∧ s.ordinary (s.letter (k / 16))

instance (s : Book) (k : ℕ) : Decidable (legal s k) := by
  unfold legal
  infer_instance

def decode (k : ℕ) : Mode := if k % 16 = 1 then .one else .two

/-- Store each parity mass as a single rational, including at a face
where one of the prescribed frequencies is zero. -/
def terms (m : Mode) (p : Frequency) (v f : Tr Term) : Step Term :=
  match m with
  | .one => ⟨frac p.b p.total,frac (p.a+p.c) p.total,mul f.a v.b,v.a⟩
  | .two => ⟨frac (p.a+p.b) p.total,frac p.c p.total,mul f.a v.c,v.a⟩

def read (s : Book) (k : ℕ) : Step Term :=
  let r := s.letter (k / 16)
  terms (decode k) r.p (point s.hints r) (form s.hints r)

def expression (s : Book) (keys : List ℕ) : Tr Term :=
  (run add mul zero one (keys.map (read s))).form

/-- Unknown modes and nonordinary contacts use the trivial row. -/
def entry (s : Book) (flip : ℕ) (keys : List ℕ) : Entry :=
  if ∀ k ∈ keys, legal s k then .form (choose (expression s keys) flip) else .form axis

noncomputable section

def actual (s : Book) (f : Family) (k : ℕ) : Step ℝ :=
  let p := (s.letter (k / 16)).p
  Step.ofMode (decode k) (triple (f p)) (triple fun i => p.prob i / f p i)

private structure GoodStep (y : ℕ → ℝ) (a : Step Term) (b : Step ℝ) : Prop where
  g : OK y a.g b.g
  r : OK y a.r b.r
  t : OK y a.t b.t
  h : OK y a.h b.h

private structure GoodRow (y : ℕ → ℝ) (a : Row Term) (b : Row ℝ) : Prop where
  center : OK y a.center b.center
  even : OK y a.even b.even
  odd : OK y a.odd b.odd
  preserved : OK y a.preserved b.preserved
  background : OK y a.background b.background

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family}

/-- At a realized contact the diagonal products are exactly the
prescribed frequencies, even on the boundary. -/
private lemma diagonal {p : Frequency} {z : Sign → ℝ}
    (h : Contact (Target.signed.price V) p.prob z) (i : Sign) :
    p.prob i / z i * z i = p.prob i := by
  have hn : 0 ≤ p.prob i := by unfold Frequency.prob; positivity
  rcases hn.eq_or_lt with e|e
  · simp [← e]
  · exact div_mul_cancel₀ _ (e.trans_le (h.le i)).ne'

private lemma terms_ok {p : Frequency} {v g : Tr Term} {z : Sign → ℝ}
    (m : Mode) (ht : 0 < p.total) (hc : Contact (Target.signed.price V) p.prob z)
    (hv : Tracks y v (triple z))
    (hg : Tracks y g (triple fun i => p.prob i / z i)) :
    GoodStep y (terms m p v g)
      (Step.ofMode m (triple z) (triple fun i => p.prob i / z i)) := by
  have e := diagonal hc
  cases m
  · refine ⟨?_,?_,mul_ok hg.1 hv.2.1,hv.1⟩
    · change OK y (frac p.b p.total) (p.prob 1 / z 1 * z 1)
      rw [e]
      exact frac_ok ht
    · change OK y (frac (p.a+p.c) p.total)
        (p.prob 0 / z 0 * z 0 + p.prob 2 / z 2 * z 2)
      rw [e,e]
      simpa [Frequency.prob,Frequency.raw,add_div] using
        (frac_ok (y := y) (m := p.a+p.c) ht)
  · refine ⟨?_,?_,mul_ok hg.1 hv.2.2,hv.1⟩
    · change OK y (frac (p.a+p.b) p.total)
        (p.prob 0 / z 0 * z 0 + p.prob 1 / z 1 * z 1)
      rw [e,e]
      simpa [Frequency.prob,Frequency.raw,add_div] using
        (frac_ok (y := y) (m := p.a+p.b) ht)
    · change OK y (frac p.c p.total) (p.prob 2 / z 2 * z 2)
      rw [e]
      exact frac_ok ht

private lemma read_ok (h : Live V s y f) (k : ℕ) (hk : legal s k) :
    Paid V (actual s f k) ∧ GoodStep y (read s k) (actual s f k) := by
  let p := (s.letter (k / 16)).p
  have ht : 0 < p.total := hk.2.1
  have hp : p.a ≠ 0 := hk.2.2.1
  have hc := h.hf p ht
  simp only [IsContact,hp,↓reduceIte] at hc
  obtain ⟨hv,hg⟩ := h.ordinary_tracks hk.2
  refine ⟨⟨decode k,triple (f p),triple (fun i => p.prob i / f p i),
    ⟨(nn₃ hv).vec,?_⟩,nn₃ hg,contact_lower hc.1,rfl⟩,terms_ok _ ht hc.1 hv hg⟩
  rw [show vec (triple (f p)) = f p by funext j; fin_cases j <;> rfl]
  exact hc.1.unit

private lemma GoodRow.next {a : Row Term} {b : Row ℝ} {u : Step Term} {v : Step ℝ}
    (hy : Box y) (h : GoodRow y a b) (k : GoodStep y u v) :
    GoodRow y (Row.join add mul a u.row) (Row.join (· + ·) (· * ·) b v.row) :=
  ⟨OK.add hy (mul_ok h.center k.h) (mul_ok h.preserved k.t),
   OK.add hy (mul_ok k.g h.even) (mul_ok k.r h.odd),
   OK.add hy (mul_ok k.g h.odd) (mul_ok k.r h.even),
   mul_ok h.preserved k.g,mul_ok h.background k.h⟩

private lemma tracks_fold (h : Live V s y f) (keys : List ℕ) (hk : ∀ k ∈ keys, legal s k)
    {a : Row Term} {b : Row ℝ} (e : GoodRow y a b) :
    GoodRow y
      ((keys.map (read s)).foldl (fun r u => Row.join add mul r u.row) a)
      ((keys.map (actual s f)).foldl (fun r u => Row.join (· + ·) (· * ·) r u.row) b) := by
  induction keys generalizing a b with
  | nil => exact e
  | cons k keys ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp hk
    exact ih r (e.next h.box (read_ok h _ l).2)

/-- The packed-key interpreter computes a valid directed lower form. -/
theorem expression_ok (h : Live V s y f) (keys : List ℕ)
    (hk : ∀ k ∈ keys, legal s k) : Supports V y (expression s keys) := by
  have e : GoodRow y (Row.initial zero one) (Row.initial 0 1) :=
    ⟨zero_ok,one_ok,zero_ok,one_ok,one_ok⟩
  have t := tracks_fold h keys hk e
  refine ⟨(eval (keys.map (actual s f))).form,⟨t.center,t.even,t.odd⟩,lower V _ ?_⟩
  intro u hu
  obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hu
  exact (read_ok h k (hk k hk')).1

/-- A signed pivot instruction can be entered in any table, independently
of previously stored rows and the assignment of other physical slots. -/
theorem entry_ok (h : Live V s y f) (w : World) (flip : ℕ) (keys : List ℕ) :
    Right V y w (entry s flip keys) := by
  unfold entry
  split
  next hk => exact (expression_ok h keys hk).choose _
  next => exact axis_ok

end
end Shannon.Adm.Pivot

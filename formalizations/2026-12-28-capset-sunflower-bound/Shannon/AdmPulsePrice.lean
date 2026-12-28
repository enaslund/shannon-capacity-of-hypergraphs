module

public import Shannon.AdmBlocks

@[expose] public section

/-!
# Pricing finite expansions of the binary steps

A packet lists estimates for the empty class, nonempty even class, odd
class and full even class. One step may use the odd class of a previously
computed product, or the following level in a ten-term expansion.
-/

namespace Shannon.Adm.Partition.Pulse
open Tensor AdmCircuit Linear

def coeff (t j : ℕ) := prod (discount (t+2)) (frac (t^j) (grid^j * j.factorial))

lemma coeff_ok {y : ℕ → ℝ} (t j) : OK y (coeff t j) (weight t j) := by
  have h := frac_ok (y := y) (m := t^j) (mul_pos (pow_pos gp j) (Nat.factorial_pos j))
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,← div_div,← div_pow] at h
  exact (discount_ok _).prod h

abbrev Packet := Four Linear

def PaidAll (V : Global adm) (y : ℕ → ℝ) (w : World) (s : Layout) (x : Packet) :=
  Paid V y w s 0 x.a ∧ Paid V y w s 1 x.b ∧ Paid V y w s 2 x.c ∧ Paid V y w s 3 x.d

def first : Packet := ⟨1,0,0,0⟩

def advance (b : Book) (t j : ℕ) (x z : Packet) : Packet :=
  let u := coeff t j
  ⟨scale u x.a,scale u x.b + z.c,
   scale u x.c + (scale (atInv b.hints 0) z.a + z.b),scale u x.d + z.c⟩

def series (b : Book) (t : ℕ) (x : Packet) : ℕ → ℕ → Packet
  | _,0 => ⟨0,0,0,0⟩
  | j,n+1 => advance b t j x (series b t x (j+1) n)

variable {V : Global adm} {b : Book} {y : ℕ → ℝ} {w : World} {f : Family}
    {x z : Packet} {s : Layout} {t j : ℕ}

lemma first_ok : PaidAll V y w (Layout.plain 0) first := by
  refine ⟨⟨_,Represents.scalar one_ok,fun a _ => IndexedClass.of_plain rfl ?_⟩,
    Paid.zero,Paid.zero,Paid.zero⟩
  simpa [Layout.ordinary,Layout.bits,Layout.plain] using empty_class V (w a)

lemma advance_ok (h : Live V b y f) (m : MatchWorld V b y w)
    (hs : s.tail = none) (hj : j < 10) (hx : PaidAll V y w s x)
    (hz : PaidAll V y w (s.place t (j+1)) z) :
    PaidAll V y w (s.place t j) (advance b t j x z) := by
  obtain ⟨⟨_,a,ha⟩,⟨_,c,hc⟩,⟨_,d,hd⟩,⟨_,e,he⟩⟩ := hx
  obtain ⟨⟨_,r,hr⟩,⟨_,p,hp⟩,⟨_,q,hq⟩,_⟩ := hz
  have hi := h.inv 0
  rw [market] at hi
  have u := coeff_ok (y := y) t j
  have k (i) : Step V (w i) w.spans s t j := ⟨hs,m.valid _,hj,m.placed i _⟩
  exact ⟨⟨_,a.scale u,fun i g => (k i).empty (ha i g)⟩,
    ⟨_,(c.scale u).plus h.box q,fun i g => (k i).even (hc i g) (hq i g)⟩,
    ⟨_,(d.scale u).plus h.box ((r.scale hi).plus h.box p),
      fun i g => (k i).odd (hd i g) (hr i g) (hp i g)⟩,
    ⟨_,(e.scale u).plus h.box q,fun i g => (k i).both (he i g) (hq i g)⟩⟩

lemma series_ok (h : Live V b y f) (m : MatchWorld V b y w)
    (hs : s.tail = none) (hx : PaidAll V y w s x) (t j n) (hj : j+n ≤ 10) :
    PaidAll V y w (s.place t j) (series b t x j n) := by
  induction n generalizing j with
  | zero => exact ⟨Paid.zero,Paid.zero,Paid.zero,Paid.zero⟩
  | succ n ih =>
    rw [series]
    exact advance_ok h m hs (by omega) hx (ih (j+1) (by omega))

def showPart (s : Layout) (x : Packet) : ℕ → Entry
  | 0 => .part s 0 x.a
  | 1 => .part s 1 x.b
  | 2 => .part s 2 x.c
  | _ => .part s 3 x.d

lemma PaidAll.part (h : PaidAll V y w s x) (k) : Right V y w (showPart s x k) := by
  match k with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2.1
  | _+3 => exact h.2.2.2

def readAll (m : Table) (s : Layout) (r : ℕ → ℕ) : Packet :=
  let p i := (m.get (r i)).read s i
  ⟨p 0,p 1,p 2,p 3⟩

lemma read_ok {m : Table} (g : m.Safe V y w) (s : Layout) (r : ℕ → ℕ) :
    PaidAll V y w s (readAll m s r) :=
  ⟨(g.get _).read _ _,(g.get _).read _ _,(g.get _).read _ _,(g.get _).read _ _⟩

def price (b : Book) (m : Table) (r : ℕ → ℕ) (base step : Bool) :=
  let t := r 1 + 65536*r 2
  let j := r 0 / 4
  let k := r 0 % 4
  let s := if base then Layout.plain 0 else (m.get (r 3)).mask
  let x := if base then first else readAll m s fun i => r (if step then 3 else 3+i)
  if s.tail = none ∧ j < 10 then
    let q := s.place t (j+1)
    let p := if step then advance b t j x (readAll m q fun i => if i = 1 then r 5 else r 4)
      else series b t x j (10-j)
    showPart (s.place t j) p k
  else empty

theorem price_ok (h : Live V b y f) (e : MatchWorld V b y w)
    {m : Table} (g : m.Safe V y w) (r : ℕ → ℕ) (base step : Bool) :
    Right V y w (price b m r base step) := by
  let s := if base then Layout.plain 0 else (m.get (r 3)).mask
  let x := if base then first else readAll m s fun i => r (if step then 3 else 3+i)
  have hx : PaidAll V y w s x := by
    unfold x s
    split
    · exact first_ok
    · exact read_ok g _ _
  by_cases hq : s.tail = none ∧ r 0 / 4 < 10
  · simp only [price]
    rw [ite_eq_left hq]
    apply PaidAll.part
    by_cases hs : step = true
    · rw [ite_eq_left hs]
      exact advance_ok h e hq.1 hq.2 hx (read_ok g _ _)
    · rw [ite_eq_right hs]
      exact series_ok h e hq.1 hx _ _ _ (by omega)
  · simp only [price]
    rw [ite_eq_right hq]
    exact empty_ok

end Shannon.Adm.Partition.Pulse

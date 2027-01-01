module

public import F5AP.Order

/-!
# Two passes through the positions of the second mark

D is the list of all ways to place the second mark in a nonempty interval.
V is the ordinary list on that interval. G and J are the tails to use if
the second mark is moved to the left of the interval. In the induction,
the new terms N G go first, then V D, then N J. Thus the early and late
passes visit the positions in opposite directions.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e : ℕ}

structure Pass (R : Room v d) (V D G J : Set R.α) (t g j : ℕ) : Prop where
  terms : Order R D (V ∪ J) t
  early : Order R G J g
  late : R.Pays J j
  tie : Apart G J J
  forward : Apart G D (D ∪ V)
  backward : Apart D J (V ∪ J)

/-- New position, with mark N, ordinary letters U and tails Z and W. -/
structure Column (R : Room v d) (U N Z W : Set R.α) (u n z w : ℕ) : Prop where
  ordinary : R.Pays U u
  mark : R.Pays N n
  early : R.Pays Z z
  late : R.Pays W w
  un : Apart U N N
  nn : Apart N N U
  zn : Apart Z N (N ∪ U)
  nw : Apart N W (N ∪ U ∪ W)

variable {R : Room v d} {S : Room v e}
  {U N Z W : Set R.α} {V D G J : Set S.α} {t g j u n z w : ℕ}

lemma Pass.extend (p : Column R U N Z W u n z w) (h : Pass S V D G J t g j) :
    Pass (R.prod S) (U ×ˢ V) ((N ×ˢ (G ∪ J)) ∪ (U ×ˢ D))
      (Z ×ˢ G) (W ×ˢ J) (n*g+(u*t+n*j)) (z*g) (w*j) := by
  have nnw := p.nw.l.l.flip
  have nwu := p.nw.l.r
  refine ⟨?_, h.early.prepend p.early, p.late.prod h.late, h.tie.snd, ?_, ?_⟩
  · rw [Set.prod_union, Set.union_assoc, Set.union_comm (N ×ˢ J)]
    have ord := (h.early.prepend (Y := N) p.mark).extra
      (p.nn.fst.mix (p.nn.fst.mix nnw.fst) :
        Apart (N ×ˢ G) (N ×ˢ G) ((U ×ˢ D) ∪ ((U ×ˢ V) ∪ (W ×ˢ J))))
    refine Order.cons (ord.shrink (by grind)) (Order.cons ?_ ?_ ?_) ?_
    · apply (h.terms.prepend (Y := Set.univ) p.ordinary).shrink
      rintro x (⟨_,hx⟩ | ⟨_,hx⟩ | ⟨_,hx⟩)
      · exact ⟨trivial,Or.inr hx⟩
      · exact ⟨trivial,Or.inl hx⟩
      · exact ⟨trivial,Or.inr hx⟩
    · exact .one (p.mark.prod h.late) (p.nn.fst.mix nnw.fst)
    · exact p.un.fst.mix (h.backward.l.snd.mix h.backward.r.snd)
    · rw [Set.union_assoc]
      exact (h.forward.l.snd.mix (p.nn.flip.fst.mix
        (h.forward.r.snd.mix nwu.flip.fst))).left
          (p.nn.fst.mix (h.tie.snd.mix (p.nn.fst.mix nnw.fst)))
  · exact (p.zn.l.fst.mix p.zn.r.fst).mix p.zn.r.fst |>.left
      ((p.zn.r.flip.fst.mix h.forward.l.snd).mix h.forward.r.snd)
  · exact (nwu.fst.mix p.nw.r.fst).union (h.backward.l.snd.mix h.backward.r.snd)

end Shannon.Five

/-!
## Interleaving by first mark

A, B and C collect prefixes with zero, one and two marks. Keep the
three continuations arbitrary. This way the unmarked and singly marked
terms may gain a different factor from the doubly marked ones.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e a b c m r h u t : ℕ}
  {R : Room v d} {S : Room v e}

/-- The value of the first output, including its three continuations. -/
def Row (S : Room v e) (A B C : Set S.α) (a b c : ℕ) : Prop :=
  ∀ ⦃k x y z⦄ {P : Room v k} {X Y Z : Set P.α},
    P.Pays X x → P.Pays Y y → P.Pays Z z → Apart Y X X → Apart Z (Y ∪ X) (Y ∪ X) →
    (S.prod P).Pays ((C ×ˢ Z) ∪ ((B ×ˢ Y) ∪ (A ×ˢ X))) (a*x+b*y+c*z)

variable {U M H : Set R.α} {A B C V D : Set S.α}

lemma Row.extend (old : Row S A B C a b c)
    (hv : S.Pays V u) (hd : Order S D V t)
    (vs : Apart V (B ∪ C) (A ∪ (B ∪ C))) (ds : Apart D C (A ∪ (B ∪ C)))
    (hr : R.Pays U r) (hm : R.Pays M m) (hh : R.Pays H h) (mm : Apart M M (U ∪ H)) :
    Row (R.prod S) (U ×ˢ A) ((M ×ˢ V) ∪ (U ×ˢ B)) ((M ×ˢ D) ∪ (H ×ˢ C))
      (r*a) (m*u+r*b) (m*t+h*c) := by
  intro k x y z P X Y Z hx hy hz yxx zyx
  have last := (old (hr.prod hx) (hr.prod hy) (hh.prod hz) yxx.snd
    ((zyx.l.flip.l.snd).split zyx.l.flip.r.snd zyx.r.flip.r.snd)).shuffle
  rw [Set.preimage_union, Set.preimage_union, unshuffle, unshuffle, unshuffle] at last
  have first := (hm.prod ((hd.prod hz).before (hv.prod hy) zyx.l.flip.l.snd)).regroup
  rw [Set.prod_union, Set.preimage_union, ungroup, ungroup] at first
  have hit :
      Apart (((M ×ˢ D) ×ˢ Z) ∪ ((M ×ˢ V) ×ˢ Y))
        (((M ×ˢ D) ×ˢ Z) ∪ ((M ×ˢ V) ×ˢ Y))
        (((H ×ˢ C) ×ˢ Z) ∪ (((U ×ˢ B) ×ˢ Y) ∪ ((U ×ˢ A) ×ˢ X))) := by
    have r₀ : Apart (M ×ˢ D) (M ×ˢ D) (H ×ˢ C) := mm.r.fst
    exact ((r₀.fst.mix (mm.l.fst.fst.mix mm.l.fst.fst)).left
      (mm.r.fst.fst.mix (mm.l.fst.fst.mix mm.l.fst.fst))).union
      ((mm.r.fst.fst.mix (mm.l.fst.fst.mix mm.l.fst.fst)).left
      (mm.r.fst.fst.mix (mm.l.fst.fst.mix mm.l.fst.fst)))
  have vB := vs.r.flip.l.flip
  have vC := vs.r.flip.r.flip
  have grow := first.add last hit
    (((ds.r.r.snd.fst.split (ds.r.l.snd.fst.mix ds.l.snd.fst)
      (zyx.l.flip.l.snd.split zyx.l.flip.r.snd zyx.r.flip.r.snd))).union
      (vC.r.snd.fst.split (vC.l.snd.fst.mix vs.l.flip.r.flip.snd.fst)
        (vB.l.snd.fst.split vs.l.flip.l.flip.snd.fst yxx.snd)))
  rw [Set.union_prod, Set.union_prod, Set.union_assoc, Set.union_assoc,
    Set.union_left_comm ((H ×ˢ C) ×ˢ Z), ← Set.union_assoc ((M ×ˢ D) ×ˢ Z),
    show r*a*x+(m*u+r*b)*y+(m*t+h*c)*z = m*(t*z+u*y)+(a*(r*x)+b*(r*y)+c*(h*z)) by ring]
  exact grow

end Shannon.Five

/-!
## The two rows before the pivot

The letters A, B, C below refer to the three *kinds* of first-row
prefix (zero, one, two marks), independently of the lists at the pivot.
The other row has unmarked prefixes V, L and single marks Q.
-/

namespace Shannon.Five
open Tensor

structure Counts where
  cost : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  v : ℕ
  q : ℕ
  l : ℕ
  t : ℕ
  g : ℕ
  j : ℕ

def Counts.finish (s : Counts) (a b c d e k : ℕ) : Mat :=
  ⟨s.a*a+s.b*e, s.c*d, s.v*c, s.l*b+s.q*c, s.cost*k⟩

def Counts.extend (r m u n l h z w d : ℕ) (s : Counts) : Counts :=
  ⟨d*s.cost, r*s.a, m*s.v+r*s.b, m*s.t+h*s.c, u*s.v, n*s.l+u*s.q, l*s.l,
    n*s.g+(u*s.t+n*s.j), z*s.g, w*s.j⟩

variable {T : Graph} {v : Global T} {s : Counts}

/-- These are all the induction hypotheses. The tests `qc` and `dc`
are identical except for the choice of midpoint. -/
structure Board (v : Global T) (s : Counts) where
  room : Room v s.cost
  A : Set room.α
  B : Set room.α
  C : Set room.α
  V : Set room.α
  Q : Set room.α
  L : Set room.α
  D : Set room.α
  G : Set room.α
  J : Set room.α
  first : Row room A B C s.a s.b s.c
  second : Upper room V Q L s.v s.q s.l
  pass : Pass room V D G J s.t s.g s.j
  vb : Apart V (B ∪ C) (A ∪ (B ∪ C))
  qc : Apart Q C (A ∪ (B ∪ C))
  dc : Apart D C (A ∪ (B ∪ C))
  lc : Apart L C ((B ∪ C) ∪ V)
  ld : Apart L D ((B ∪ C) ∪ (V ∪ D))
  lg : Apart L (G ∪ J) (B ∪ C)

variable {a b c d e f : ℕ}

/-- Attach the pivot and arbitrary old suffixes. Only the single marks
in the first row use E in place of the pivot's transition C. -/
lemma Board.finish (p : Board v s) {R : Room v f} {A B C D E : Set R.α}
    (ha : R.Pays A a) (hd : R.Pays D d) (he : R.Pays E e)
    (hb : Markers R B C b c) (ca : Apart C A A) (ea : Apart E A A) (bd : Apart B D A) :
    Mat.Valid v (s.finish a b c d e f) := by
  intro x y k q
  have grow := (p.first (ha.prod q.left) (he.prod q.left) (hd.prod q.right) ea.fst
    (q.sep.snd.split q.sep.snd q.sep.snd)).regroup
  rw [Set.preimage_union, Set.preimage_union, ungroup, ungroup, ungroup] at grow
  have other := p.second.compose hb q
  refine ⟨(p.room.prod R).prod q.room,
    ((p.C ×ˢ D) ×ˢ q.Y) ∪ (((p.B ×ˢ E) ×ˢ q.X) ∪ ((p.A ×ˢ A) ×ˢ q.X)), _, ?_, other, ?_⟩
  · change ((p.room.prod R).prod q.room).Pays _ ((s.a*a+s.b*e)*x+s.c*d*y)
    rw [show (s.a*a+s.b*e)*x+s.c*d*y = s.a*(a*x)+s.b*(e*x)+s.c*(d*y) by ring]
    exact grow
  · rw [Set.union_prod]
    have hB := p.vb.r.flip.l.flip
    have hC := p.vb.r.flip.r.flip
    exact ((p.lc.l.r.fst.fst.split (p.lc.l.l.fst.fst.mix bd.snd.fst)
      (q.sep.snd.split q.sep.snd q.sep.snd)).union
      (p.qc.r.r.fst.fst.split (p.qc.r.l.fst.fst.mix p.qc.l.fst.fst)
      (q.sep.snd.split q.sep.snd q.sep.snd))).union
        (hC.r.fst.fst.split (hC.l.fst.fst.mix p.vb.l.flip.r.flip.fst.fst)
          (hB.l.fst.fst.split p.vb.l.flip.l.flip.fst.fst ca.snd.fst))

/-- One position to prepend. The hypotheses are tests on three digits only. -/
structure Slot (R : Room v d) (A M U N L H Z W : Set R.α)
    (r m u n l h z w : ℕ) : Prop where
  ordinary : R.Pays A r
  mark : R.Pays M m
  before : R.Pays H h
  second : Upper R U N L u n l
  column : Column R U N Z W u n z w
  mm : Apart M M (A ∪ H)
  um : Apart U M (M ∪ (A ∪ H))
  nm : Apart N M (M ∪ (A ∪ H))
  nh : Apart N H (A ∪ H)
  lm : Apart L M (N ∪ (Z ∪ W))

variable {R : Room v d} {A M U N L H Z W : Set R.α} {r m u n l h z w : ℕ}

lemma Board.cross (p : Board v s) (i : Slot R A M U N L H Z W r m u n l h z w)
    {K Y : Set p.room.α} (hd : Apart Y p.C (p.A ∪ (p.B ∪ p.C))) :
    Apart ((N ×ˢ K) ∪ (U ×ˢ Y)) ((M ×ˢ p.D) ∪ (H ×ˢ p.C))
      ((A ×ˢ p.A) ∪ (((M ×ˢ p.V) ∪ (A ×ˢ p.B)) ∪ ((M ×ˢ p.D) ∪ (H ×ˢ p.C)))) :=
  ((i.nm.r.l.fst.mix ((i.nm.l.fst.mix i.nm.r.l.fst).mix
      (i.nm.l.fst.mix i.nm.r.r.fst))).left
    (i.nh.l.fst.mix ((i.nm.r.r.flip.fst.mix i.nh.l.fst).mix
      (i.nm.r.r.flip.fst.mix i.nh.r.fst)))).union
  ((i.um.r.l.fst.mix ((i.um.l.fst.mix i.um.r.l.fst).mix (i.um.l.fst.mix i.um.r.r.fst))).left
    (hd.l.snd.mix ((i.um.r.r.flip.fst.mix hd.r.l.snd).mix (i.um.r.r.flip.fst.mix hd.r.r.snd))))

def Board.extend (p : Board v s) (i : Slot R A M U N L H Z W r m u n l h z w) :
    Board v (s.extend r m u n l h z w d) where
  room := R.prod p.room
  A := A ×ˢ p.A
  B := (M ×ˢ p.V) ∪ (A ×ˢ p.B)
  C := (M ×ˢ p.D) ∪ (H ×ˢ p.C)
  V := U ×ˢ p.V
  Q := (N ×ˢ p.L) ∪ (U ×ˢ p.Q)
  L := L ×ˢ p.L
  D := (N ×ˢ (p.G ∪ p.J)) ∪ (U ×ˢ p.D)
  G := Z ×ˢ p.G
  J := W ×ˢ p.J
  first := p.first.extend p.second.ordinary (p.pass.terms.shrink Set.subset_union_left)
    p.vb p.dc i.ordinary i.mark i.before i.mm
  second := i.second.prepend p.second
  pass := p.pass.extend i.column
  vb := by
    have b := p.vb.flip.l.flip
    have c := p.vb.flip.r.flip
    exact ((i.um.r.l.fst.mix ((i.um.l.fst.mix i.um.r.l.fst).mix
      (i.um.l.fst.mix i.um.r.r.fst))).left
      (b.l.snd.mix ((i.um.r.l.flip.fst.mix b.r.l.snd).mix
        (i.um.r.l.flip.fst.mix b.r.r.snd)))).left
      ((i.um.r.l.fst.mix ((i.um.l.fst.mix i.um.r.l.fst).mix
        (i.um.l.fst.mix i.um.r.r.fst))).left
      (c.l.snd.mix ((i.um.r.r.flip.fst.mix c.r.l.snd).mix
        (i.um.r.r.flip.fst.mix c.r.r.snd))))
  qc := p.cross i p.qc
  dc := p.cross i p.dc
  lc := ((p.ld.r.l.snd.mix p.ld.l.l.snd).mix
    (p.ld.r.r.snd.mix p.ld.l.r.snd) |>.mix p.ld.r.l.snd).left
      (((p.lc.r.snd.mix p.lc.l.l.snd).mix
      (p.ld.l.r.flip.snd.mix p.lc.l.r.snd)).mix p.lc.r.snd)
  ld := by
    have un := i.second.cross
    exact (((i.lm.l.flip.fst.mix p.lg.l.snd).mix
      (i.lm.l.flip.fst.mix p.lg.r.snd)).mix
      (un.r.fst.mix (un.l.fst.mix un.r.fst))).left
      (((p.ld.r.l.snd.mix p.ld.l.l.snd).mix (p.ld.r.r.snd.mix p.ld.l.r.snd)).mix
        (p.ld.r.l.snd.mix (un.r.flip.fst.mix p.ld.r.r.snd)))
  lg := by
    have g := p.lg.flip.l.flip
    have j := p.lg.flip.r.flip
    exact ((i.lm.r.l.flip.fst.mix g.l.snd).mix (i.lm.r.l.flip.fst.mix g.r.snd)).left
      ((i.lm.r.r.flip.fst.mix j.l.snd).mix (i.lm.r.r.flip.fst.mix j.r.snd))


/-- The rightmost position. G and J form one ordered list, split into
the part to use on the way out and the part to use on the way back. -/
def Board.last {G J : Set R.α} {g j : ℕ}
    (ha : R.Pays A r) (hm : R.Pays M m) (hn : R.Pays N n)
    (h₂ : Upper R U N L u n l) (mm : Apart M M A) (um : Apart U M (M ∪ A))
    (lm : Apart L M N) (nn : Apart N N U)
    (hg : Order R G J g) (hj : R.Pays J j) (tie : Apart G J J)
    (gn : Apart G N (N ∪ U)) (nj : Apart N J (N ∪ U ∪ J))
    (lg : Apart L M (G ∪ J)) :
    Board v ⟨d,r,m,0,u,n,l,n,g,j⟩ where
  room := R
  A := A
  B := M
  C := ∅
  V := U
  Q := N
  L := L
  D := N
  G := G
  J := J
  first := by
    intro k x y z P X Y Z hx hy _ yxx _
    simp only [Set.empty_prod, Set.empty_union, zero_mul, add_zero, add_comm (r*x)]
    exact (hm.prod hy).add (ha.prod hx) mm.fst yxx.snd
  second := h₂
  pass := ⟨.one hn (nn.mix nj.l.l.flip),hg,hj,tie,gn,nj.l.r.mix nj.r⟩
  vb := by simpa only [Set.union_empty, Set.union_comm A] using um
  qc := Apart.void.flip
  dc := Apart.void.flip
  lc := Apart.void.flip
  ld := by
    rw [Set.union_empty]
    exact lm.flip.mix (h₂.cross.r.mix h₂.cross.l)
  lg := by rw [Set.union_empty]; exact lg.flip

theorem Slot.iterate (i : Slot R A M U N L H Z W r m u n l h z w)
    (p : Board v s) (k : ℕ) :
    Nonempty (Board v ((Counts.extend r m u n l h z w d)^[k] s)) := by
  induction k with
  | zero => exact ⟨p⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map fun b => b.extend i

end Shannon.Five

/-!
## The 63-coordinate period

All physical lists are in three dimensions. The eleven ordinary
positions share one proof of the local tests.
-/

namespace Shannon.Five.Full
open Tensor

def A : List ℕ :=
  [35, 70, 78, 20, 96, 101, 63, 4, 13, 14, 83, 47, 111, 88, 90]
def B : List ℕ :=
  [111, 20, 94, 12, 50, 62, 32, 104, 10, 80, 34, 56, 19, 101, 55, 13, 28]
def C : List ℕ :=
  [15, 91, 84, 3, 43, 107, 16, 58, 0, 26, 29, 52, 53, 97, 120, 22, 61, 71, 18, 66, 72, 73,
   75, 81, 95, 2, 21, 25, 40, 67, 112, 124, 33, 39, 118, 24]
def D : List ℕ :=
  [3, 8, 17, 97, 25, 92, 96, 99, 112, 2, 30, 43, 81, 84, 122, 5, 31, 58, 91, 108, 119, 107]
def R : List ℕ :=
  [40, 20, 64, 36, 11, 13, 67, 16, 83, 27, 0, 41, 73, 88, 90, 51, 91, 24, 17, 77, 85, 92,
   52, 75, 28, 30, 98, 37, 19, 39, 10, 100, 101, 103, 111, 121]
def M : List ℕ :=
  [2, 53]
def V : List ℕ :=
  [74, 55, 89, 10, 113, 61, 49, 21, 104, 68, 48, 31, 12, 71, 93, 97, 58, 81, 85, 40, 86,
   14, 42, 3, 66, 114, 73, 116, 117, 62, 90, 44, 7, 118, 120, 123]
def N : List ℕ :=
  [41, 69]
def L : List ℕ :=
  [5, 25, 111, 14, 39, 37, 92, 23, 9, 108, 34, 45, 80, 84, 77, 85, 102, 83, 26, 33, 54, 11,
   35, 64, 13, 15, 31, 74, 22, 70, 72, 87, 95, 98, 123, 124]
def H : List ℕ :=
  [17, 40, 20, 64, 13, 16, 51, 91, 24, 47, 98, 111, 37, 118, 49, 11, 67, 0, 39, 73, 19, 87,
   85, 88, 101, 28, 52, 75, 103, 3, 26, 77]
def Z : List ℕ :=
  [83, 58, 103, 9, 23, 74, 25, 88, 37, 96, 100, 42, 35, 6, 12, 33, 31, 3, 34, 54, 57, 84,
   45, 102, 111, 114, 120, 123, 124]
def W : List ℕ :=
  [88, 100, 111, 6, 37, 54, 1, 31, 46, 76, 80, 3, 52, 103, 25, 33, 35, 55, 86, 23, 30, 63,
   108, 115, 120, 58, 81, 104]
def R₀ : List ℕ :=
  [1, 106, 45, 22, 122, 124, 28, 69, 13, 2, 102, 34, 53, 52, 59, 71, 74, 23, 16, 37, 51,
   38, 61, 14, 63, 20, 82, 86, 87, 89, 97, 100, 105, 103, 111, 121]
def M₀ : List ℕ :=
  [41, 92]
def N₀ : List ℕ :=
  [25, 53]
def L₀ : List ℕ :=
  [12, 32, 118, 16, 41, 44, 99, 0, 11, 110, 27, 36, 87, 86, 84, 92, 101, 33, 35, 56, 18,
   66, 15, 22, 38, 75, 42, 51, 4, 52, 54, 85, 77, 94, 100, 109]
def G₀ : List ℕ :=
  [12, 32, 101, 11, 90, 0, 44, 1, 66, 94, 84, 33, 15, 54, 93, 99, 60, 85, 102, 26, 29, 107,
   3, 27, 20, 75, 49, 110, 118]
def J₀ : List ℕ :=
  [97, 46, 113]

variable {T : Graph} {v : Global T} {k d : ℕ}

def start (d k : ℕ) : Counts :=
  ⟨d,36*k,2*k,0,36*k,2*k,36*k,2*k,29*k,3*k⟩

def main (d k : ℕ) : Counts :=
  (Counts.extend (36*k) (2*k) (36*k) (2*k) (36*k) (32*k) (29*k) (28*k) d)^[11]
    (start d k)

def F (d k : ℕ) : Mat :=
  (main d k).finish (15*k) (17*k) (36*k) (22*k) (36*k) d

def U (d k : ℕ) := Mat.up (36*k) (2*k) (36*k) d

def period (d k : ℕ) := (F d k).mul ((U d k).rep 8)

private lemma valid (K : Scale v full d k) : (period d k).Valid v := by
  have hv := K.list (l := V) (by decide +kernel) (by decide +kernel)
  have hm := K.list (l := M) (by decide +kernel) (by decide +kernel)
  have hr := K.list (l := R) (by decide +kernel) (by decide +kernel)
  have hn := K.list (l := N) (by decide +kernel) (by decide +kernel)
  have hl := K.list (l := L) (by decide +kernel) (by decide +kernel)
  have hh := K.list (l := H) (by decide +kernel) (by decide +kernel)
  have hz := K.list (l := Z) (by decide +kernel) (by decide +kernel)
  have hw := K.list (l := W) (by decide +kernel) (by decide +kernel)
  have top : (U d k).Valid v :=
    (K.upper (l := M) hr hv (by decide +kernel) (by decide +kernel) (by decide +kernel)).step
  have body : Slot K.room (pts R) (pts M) (pts V) (pts N) (pts L) (pts H) (pts Z) (pts W)
      (36*k) (2*k) (36*k) (2*k) (36*k) (32*k) (29*k) (28*k) := by
    refine ⟨hr,hm,hh,K.upper (l := N) hv hl (by decide +kernel) (by decide +kernel)
      (by decide +kernel),⟨hv,hn,hz,hw,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
    all_goals
      simp only [← pts_append]
      exact checked (by decide +kernel)
  have hr₀ := K.list (l := R₀) (by decide +kernel) (by decide +kernel)
  have hm₀ := K.list (l := M₀) (by decide +kernel) (by decide +kernel)
  have hn₀ := K.list (l := N₀) (by decide +kernel) (by decide +kernel)
  have hl₀ := K.list (l := L₀) (by decide +kernel) (by decide +kernel)
  have hj := K.list (l := J₀) (by decide +kernel) (by decide +kernel)
  have hg := K.order (l := G₀) (t := J₀) (by decide +kernel) (by decide +kernel)
  have initial : Nonempty (Board v (start d k)) := by
    refine ⟨Board.last hr₀ hm₀ hn₀ (K.upper (l := N₀) hv hl₀ (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) ?_ ?_ ?_ ?_ hg hj ?_ ?_ ?_ ?_⟩
    all_goals
      simp only [← pts_append]
      exact checked (by decide +kernel)
  obtain ⟨p⟩ := initial
  obtain ⟨b⟩ := body.iterate p 11
  have ha := K.list (l := A) (by decide +kernel) (by decide +kernel)
  have hc := K.list (l := C) (by decide +kernel) (by decide +kernel)
  have hd := K.list (l := D) (by decide +kernel) (by decide +kernel)
  have ca : Apart (pts C) (pts A) (pts A) := checked (by decide +kernel)
  have hb := K.markersOfList (l := B) hc (by decide +kernel) (by decide +kernel)
  have step : (F d k).Valid v := b.finish ha hd hc hb ca ca (checked (by decide +kernel))
  exact step.mul (top.rep 8)

theorem singleton_record : 3.341140289256059186233246475504 < capacity P5 := by
  obtain ⟨T,v,he⟩ := exact_full
  rw [← he]
  by_contra! h
  obtain ⟨K,_⟩ := scale v (s := full) ⟨0,rfl⟩ h
    372978788625584202013309072825303019296482 (10^40) 0
    (by decide +kernel) (by norm_num) (by norm_num)
  exact (valid K).impossible 5205143787004998476557909654471278925308 (10^40)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Shannon.Five.Full

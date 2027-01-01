module

public import F5AP.Closing

/-!
# The final pivot order

A true bit selects the next block over saved words. A false bit
selects an ordinary block. When the two prefixes do not by themselves
exclude a progression, test the remaining blocks at the pivot.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined.Weave
open Tensor

abbrev Listing := List (Bool × List ℕ)

def part (i : Bool) : Listing → List (List ℕ)
  | [] => []
  | (b,l)::t => if i = b then l::part i t else part i t

def verify : Listing → Bool
  | [] => true
  | (b,l)::t =>
    let rest := (part b t).flatten
    let other := (part (!b) t).flatten
    Lines.good l && check l (l++rest) rest &&
      (if b then check l other other else check l (l++rest) other) && verify t

def price (k p : ℕ) (l : List (List ℕ)) := Lines.singles l*k+Lines.lines l*p

lemma price_cons (k p : ℕ) (l : List ℕ) (t : List (List ℕ)) :
    price k p (l::t) = (if l.length = 1 then k else p) + price k p t := by
  by_cases h : l.length = 1 <;> simp [price,Lines.singles,Lines.lines,h] <;> ring

variable {T : Graph} {v : Global T} {d e k p a b : ℕ} (K : Lines v d k p)
    {S : Room v e} {X Y : Set S.α}

lemma pay (hx : S.Pays X a) (hy : S.Pays Y b)
    (xy : Apart X X Y) (yx : Apart Y X X) (t : Listing) (h : verify t = true) :
    (S.prod K.room).Pays
      ((X ×ˢ pts (part true t).flatten) ∪ (Y ×ˢ pts (part false t).flatten))
      (a*price k p (part true t)+b*price k p (part false t)) := by
  induction t with
  | nil =>
    simp only [part,List.flatten_nil,pts_nil,Set.prod_empty,Set.union_empty,price,Lines.lines,
      Lines.singles,List.filter_nil,List.length_nil,zero_mul,zero_add,mul_zero]
    exact Room.empty _
  | cons x t ih =>
    obtain ⟨i,l⟩ := x
    simp only [verify,Bool.and_eq_true] at h
    have f := K.block h.1.1.1
    have s := checked h.1.1.2
    rw [pts_append] at s
    have u := s.flip.l.flip
    have w := s.flip.r.flip
    have r := ih h.2
    cases i
    · have o := checked h.1.2
      rw [pts_append] at o
      have g := (hy.prod f).add r (o.flip.l.flip.snd.mix u.snd)
        (yx.fst.split o.flip.r.snd w.snd)
      simp only [part,Bool.true_eq_false,↓reduceIte,List.flatten_cons,pts_append,
        Set.prod_union,price_cons]
      rw [Set.union_left_comm, mul_add,add_left_comm]
      exact g
    · have o := checked h.1.2
      have g := (hx.prod f).add r (u.snd.mix xy.fst) (w.snd.split xy.fst o.snd)
      simp only [part,Bool.false_eq_true,↓reduceIte,List.flatten_cons,pts_append,
        Set.prod_union,price_cons]
      rw [Set.union_assoc,mul_add,add_assoc]
      exact g

def weave : Listing :=
  [(true,[52]),(true,[53]),(true,[76]),(true,[73]),(true,[124]),(true,[95]),
   (true,[72]),(true,[91]),(false,[20]),(true,[45]),(true,[43]),(true,[33]),
   (true,[39]),(true,[49]),(true,[61]),(true,[66]),(true,[75]),(true,[85]),
   (true,[40]),(true,[119]),(true,[120]),(false,[78]),(false,[96]),(false,[83]),
   (false,[47]),(false,[14]),(true,[11]),(true,[30]),(true,[71]),(true,[94]),
   (true,[102]),(false,[63]),(true,[69]),(true,[3]),(true,[54]),(true,[100]),
   (true,[107]),(true,[114]),(true,[112]),(false,[4]),(false,[35]),
   (true,[36,64,87,110]),(false,[13]),(false,[70]),(false,[88]),(false,[90]),
   (true,[48]),(false,[101]),(false,[111])]

lemma finish (hx : S.Pays X a) (hy : S.Pays Y b) (xy : Apart X X Y) (yx : Apart Y X X) :
    (S.prod K.room).Pays ((X ×ˢ pts zStar.flatten) ∪ (Y ×ˢ pts A))
      (a*(33*k+p)+b*(15*k)) := by
  have m := pay K hx hy xy yx weave (by decide +kernel)
  change (S.prod K.room).Pays ((X ×ˢ pts zStar.flatten) ∪ (Y ×ˢ pts A))
    (a*(33*k+1*p)+b*(15*k+0*p)) at m
  rwa [one_mul,zero_mul,add_zero] at m

end Shannon.Five.Refined.Weave

/-!
## Replacing one or two initial factors at pivot 96

A late second mark can replace H by R in either of the first
two positions preceding the first mark. At pivot 96 the new price
is obtained by ordering the pivot first.
-/

namespace Shannon.Five.Refined
open Tensor Seed

def restD := [3,8,17] ++ (D.drop 4).flatten

def panel (d i j : List ℕ) : Set Head := (pts d ×ˢ pts i) ×ˢ pts j
def whole := panel D.flatten H H
def exceptional := panel [96] R R
def special := panel restD H H ∪ exceptional

def fullPrice (k p h : ℕ) := (19*k+p)*h*h
def specialPrice (k p h : ℕ) := (18*k+p)*(h*h)+k*(36*k*(36*k))

lemma restD_sub : pts restD ⊆ pts D.flatten := pts_sub (by decide +kernel)

variable {T : Graph} {v : Global T} {d e f k p u a b g : ℕ} (K : Lines v d k p)
  {S : Room v e} {P : Room v f} {X Y : Set S.α}

lemma pay96 (hx : S.Pays X a) (hy : S.Pays Y b) :
    (K.room.prod S).Pays ((pts restD ×ˢ X) ∪ (pts [96] ×ˢ Y)) ((18*k+p)*a+k*b) := by
  have h := K.pay (D.drop 4) 15 1 (by decide +kernel)
  rw [one_mul] at h
  have q := K.toScale.front (l := [96]) (t := (D.drop 4).flatten) (by decide +kernel)
  rw [List.length_singleton,one_mul] at q
  have m := (q.prod hy).before (h.prod hx)
  have r := K.toScale.front (l := [3,8,17]) (t := [96]++(D.drop 4).flatten) (by decide +kernel)
  rw [pts_append] at r
  have w := ((r.prod (Y := Set.univ) hx).shrink (by
    rw [Set.union_prod]
    exact Set.union_subset_union (Set.prod_mono Set.Subset.rfl (Set.subset_univ Y))
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ X)))).before m
  rw [restD,pts_append,Set.union_prod,Set.union_assoc,Set.union_comm (pts (D.drop 4).flatten ×ˢ X)]
  convert w using 1
  simp only [List.length_cons,List.length_nil]
  ring

lemma payR : K.room.Pays (pts R) (36*k) := K.toScale.plain R (by decide +kernel)
lemma payM : K.room.Pays (pts M) (2*k) := K.toScale.plain M (by decide)

lemma whole_pay (he : Eleven K u) :
    (room2 K).Pays whole (fullPrice k p (priceH k p u)) :=
  ((D_pay K).prod (he.payH K)).prod (he.payH K)

lemma special_pay (he : Eleven K u) :
    (room2 K).Pays special (specialPrice k p (priceH k p u)) := by
  have h := he.payH K
  have r := payR K
  have f := (pay96 K (h.prod h) (r.prod r)).regroup
  rw [Set.preimage_union,ungroup,ungroup] at f
  exact f

def lastTerms {α : Type} (X Y : Set α) : Ending (Head × α) :=
  ⟨panel A R R ×ˢ X,panel changeList R R ×ˢ X,panel zStar.flatten R R ×ˢ X,
    ∅,whole ×ˢ Y,special ×ˢ Y⟩

lemma lastConditions (he : Eleven K u) (hg : g*K.unit ≤ val v (pts Eight.letters))
    {x y} (q : Pair v x y f) :
    Conditions ((room2 K).prod q.room) (lastTerms q.X q.Y)
      ((29*k+g)*(36*k)*(36*k)*x) (fullPrice k p (priceH k p u)*y)
      (specialPrice k p (priceH k p u)*y) := by
  refine ⟨(((payChange K hg).prod (payR K)).prod (payR K)).prod q.left,
    (whole_pay K he).prod q.right,(special_pay K he).prod q.right,
    (checked (by decide +kernel)).fst.fst.fst,Apart.void,?_⟩
  simp only [Ending.both,Ending.none,Ending.singles,lastTerms,Set.union_empty,← Set.union_prod]
  exact q.sep.snd

end Shannon.Five.Refined

/-!
## Attaching the pivot to marks from position three onward

The closing price is independent of the eight-point price. Only
the single marks still in their old locations use the transition
containing the eight-point alphabet.
-/

namespace Shannon.Five.Refined
open Tensor Seed

variable {α β : Type}

def joint := changeList ++ zStar.flatten

def term (U : Set α) (p : Set Head) (X : Set β) := U ×ˢ (p ×ˢ X)

def later (x : Shape α) (X Y : Set β) :=
  (term x.double.both whole Y ∪ term x.double.high exceptional Y) ∪
  (term x.single (panel joint R R) X ∪ term x.plain (panel A R R) X)

lemma later_sub (x : Shape α) (X Y : Set β) :
    x.total (lastTerms X Y) ⊆ later x X Y := by
  have l : panel restD H H ⊆ whole :=
    Set.prod_mono (Set.prod_mono restD_sub Set.Subset.rfl) Set.Subset.rfl
  have j : panel joint R R = panel changeList R R ∪ panel zStar.flatten R R := by
    simp only [panel,joint,pts_append,Set.union_prod]
  rw [Shape.total,lastTerms,Ending.singles,Parts.attach,later,j]
  simp only [term,special,Set.union_prod,Set.prod_union,Set.prod_empty,Set.union_empty]
  exact Set.union_subset_union
    (Set.union_subset ((Set.prod_mono Set.subset_union_left Set.Subset.rfl).trans
      Set.subset_union_left) (Set.union_subset_union
        (Set.prod_mono Set.subset_union_right (Set.prod_mono l Set.Subset.rfl)) Set.Subset.rfl))
    Set.Subset.rfl

def Size.final (k p : ℕ) (z : Size) := (z.saved*(33*k+p)+z.plain*(15*k))*(36*k)*(36*k)
def Size.marks (k : ℕ) (z : Size) := z.single*(36*k)*(36*k)
def Size.pairs (k p h : ℕ) (z : Size) := z.double.bill (fullPrice k p h) (specialPrice k p h)

variable {T : Graph} {v : Global T} {d e f k p u a b g : ℕ} (K : Lines v d k p)
  {S : Room v e} {t : Path S.α} {x : Shape S.α} {z : Size} (q : Pair v a b f)

lemma closing (s : Savings S x t z) :
    Has (S.prod ((room2 K).prod q.room)) (x.closing (lastTerms q.X q.Y)) (z.final k p*a) := by
  have h := Weave.finish K s.saved s.plain s.ssa s.ass
  have m := (pack_change S K.room K.room).pay (h.prod (payR K))
  have n := (pack_change S (room1 K) K.room).pay (m.prod (payR K))
  have w := (pack_change S (room2 K) q.room).pay (n.prod q.left)
  refine w.has.mono ?_
  intro i
  simp only [pack,Shape.closing,lastTerms,panel,Set.mem_preimage,Set.mem_prod,Set.mem_union]
  grind

lemma payLater (he : Eleven K u) (hg : g*K.unit ≤ val v (pts Eight.letters))
    (s : Interval S x t z) :
    Has (S.prod ((room2 K).prod q.room)) (later x q.X q.Y)
      ((z.final k p+z.marks k*(29*k+g))*a+z.pairs k p (priceH k p u)*b) := by
  have r := s.row (lastConditions K he hg q) (closing K q s.save)
  convert r.mono (later_sub x q.X q.Y) using 1
  simp only [Size.marks,Size.pairs,Count.bill]
  ring

end Shannon.Five.Refined

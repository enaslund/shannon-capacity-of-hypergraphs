module

public import Shannon.RankPower
public import Shannon.WaveFour
public import Shannon.WaveSquare
public import Shannon.WaveQuad

@[expose] public section

/-!
# Order estimates, the ternary square and four-dimensional sections

The physical positions are ternary contacts of unit cost. Auxiliary
ordered positions are normalized by their two supporting weights.
-/

namespace Shannon.Axial
open Tensor Target Tangent

variable (b : Book) (M : Market)

def squareRow (i j k l p q r s : ℕ) :=
  let x := ratio b k
  let y := ratio b l
  let z := TA b i * TB b j + TB b i * TA b j
  let h := TA b i * TA b j
  let u := line b p (z+h*x*y*Y b l) (h*x+h*y*Y b l)
  let v := line b q u (h+h*x*Y b l)
  let w := line b r v (h*Y b l)
  line b s (N 2*w*Y b k) (TB b i*TB b j)

lemma squareRow_ok (i j k l p q r s : ℕ) :
    M.Valid b (squareRow b i j k l p q r s) 1 := by
  have x := M.vratio b k
  have y := M.vratio b l
  have z := ((M.trA b i).mul (M.trB b j)).add ((M.trB b i).mul (M.trA b j))
  have h := (M.trA b i).mul (M.trA b j)
  have u := line_ok b M p (z.add (((h.mul x).mul y).mul (M.y b l)))
    ((h.mul x).add ((h.mul y).mul (M.y b l)))
  have v := line_ok b M q u (h.add ((h.mul x).mul (M.y b l)))
  have w := line_ok b M r v (h.mul (M.y b l))
  apply (line_ok b M s (((M.two b).mul w).mul (M.y b k)) ((M.trB b i).mul (M.trB b j))).mono
  exact (Wave.sunpair (M.t k) (M.t l) (M.tr i).ap (M.tr i).bp (M.tr j).ap (M.tr j).bp).trans_eq
    (by rw [(M.tr i).unit,(M.tr j).unit,mul_one])

/-- With a uniform fourth coordinate the three sections have the same
price. Cancelling that coordinate gives the three-coordinate comparison. -/
def fourth : Option ℕ → Price × Price
  | none => (Price.inverse (ref b) 3,Price.inverse (ref b) 3)
  | some l => (TA b l,TB b l)

private lemma fourth_ok (l : Option ℕ) :
    ∃ x y, M.Valid b (fourth b l).1 x ∧ M.Valid b (fourth b l).2 y ∧ K M.V x x y = 1 := by
  cases l with
  | some i => exact ⟨_,_,M.trA b i,M.trB b i,(M.tr i).unit⟩
  | none =>
    refine ⟨_,_,M.gammaInv b,M.gammaInv b,?_⟩
    have e : K M.V 1 1 1 = capacity C3 :=
      (ternary.eq M.V ⟨0,one_pos⟩).trans (exact_cap M.V)
    simpa only [mul_one,e,inv_mul_cancel₀ (M.gamma b).pos.ne'] using
      Trit.scale M.V (M.gammaInv b).pos.le 1 1 1

/-- The two types of section can use different power lengths. -/
inductive SectionPrice where
  | line (i : ℕ)
  | power (p : Axes.Power)

def sectionValue (p : SectionPrice) (a c : Price) :=
  match p with
  | .line i => triple b i a c
  | .power r => Axes.power b r a a c

lemma sectionValue_ok (p : SectionPrice) {a c : Price} {u v : ℝ}
    (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (sectionValue b p a c) (K M.V u u v) := by
  cases p with
  | line i => exact triple_ok b M i ha hc
  | power r => exact Axes.power_ok b M r ha ha hc

def quadRow (i j k : ℕ) (l : Option ℕ) (p r : SectionPrice) (q s t : ℕ) :=
  let w := TA b i * TA b j * TA b k
  let m := TB b i * TA b j * TA b k
  let n := TA b i * (TB b j * TA b k + TA b j * TB b k)
  let z := TB b i * TB b j * TB b k
  let h := (fourth b l).1
  let f := (fourth b l).2
  let u := line b q (N 2*(w*h+m*h+n*f)) (sectionValue b p (w*(N 2*h+f)) (z*f))
  let v := line b s (N 2*(w*h)+(m+n)*(h+f))
    (sectionValue b r (Price.fixed 3 2*w*(h+f)) (z*h))
  triple b t v u

lemma quadRow_ok (i j k : ℕ) (l : Option ℕ) (p r : SectionPrice) (q s t : ℕ) :
    M.Valid b (quadRow b i j k l p r q s t) 1 := by
  have w := ((M.trA b i).mul (M.trA b j)).mul (M.trA b k)
  have m := ((M.trB b i).mul (M.trA b j)).mul (M.trA b k)
  have n := (M.trA b i).mul (((M.trB b j).mul (M.trA b k)).add ((M.trA b j).mul (M.trB b k)))
  have z := ((M.trB b i).mul (M.trB b j)).mul (M.trB b k)
  obtain ⟨a₀,b₀,h,f,hunit⟩ := fourth_ok b M l
  have u := line_ok b M q
    ((M.two b).mul (((w.mul h).add (m.mul h)).add (n.mul f)))
    (sectionValue_ok b M p (w.mul (((M.two b).mul h).add f)) (z.mul f))
  have a := M.fixed b (by decide : 0 < 3) (by decide : 0 < 2)
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at a
  have v := line_ok b M s (((M.two b).mul (w.mul h)).add ((m.add n).mul (h.add f)))
    (sectionValue_ok b M r ((a.mul w).mul (h.add f)) (z.mul h))
  apply (triple_ok b M t v u).mono
  exact (Wave.Quad.bound M.V (M.tr i).ap (M.tr i).bp (M.tr j).ap (M.tr j).bp
    (M.tr k).ap (M.tr k).bp h.pos f.pos).trans_eq (by
    rw [(M.tr i).unit,(M.tr j).unit,(M.tr k).unit,hunit,one_mul,one_mul,one_mul])

def fourRow (i j k l : ℕ) :=
  let d (u : ℕ) := rest u * ratio b u
  let left := share j * (rest k * d l + d k * Y b l) + rest j * share l * d k + d j * Y b k * Y b l
  let right := share l * share j * d k + rest l * d k * Y b j + d l * Y b j * Y b k
  (d i * Y b j * Y b k * Y b l + share i * left + rest i * right) * Price.inverse (ref b) 1

lemma fourRow_ok (i j k l : ℕ) :
    M.Valid b (fourRow b i j k l) 1 := by
  have d (u : ℕ) := (M.other b u).mul (M.vratio b u)
  have left := (((M.weight b j).mul (((M.other b k).mul (d l)).add ((d k).mul (M.y b l)))).add
    (((M.other b j).mul (M.weight b l)).mul (d k))).add (((d j).mul (M.y b k)).mul (M.y b l))
  have right := ((((M.weight b l).mul (M.weight b j)).mul (d k)).add
    (((M.other b l).mul (d k)).mul (M.y b j))).add (((d l).mul (M.y b j)).mul (M.y b k))
  have z := (((((d i).mul (M.y b j)).mul (M.y b k)).mul (M.y b l)).add
    ((M.weight b i).mul left)).add ((M.other b i).mul right)
  have h := z.mono (Wave.fourorder (M.t i) (M.t j) (M.t k) (M.t l))
  exact (h.mul (M.inverse b 1)).mono (mul_inv_cancel₀ h.pos.ne').le

end Shannon.Axial

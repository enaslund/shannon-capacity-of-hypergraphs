module

public import Shannon.CrownPrice
public import Shannon.ExtraHost
public import Shannon.BasisRows

@[expose] public section

/-!
# Charging the restored tips

Only one output of the first round changes. The remaining rounds and
the final discount use the usual two-axis calculation.
-/

namespace Shannon.Axial.Extra
open Tensor Target Tangent Axes

structure Plan where
  binary : ℕ
  recipe : Crown.Recipe
  leaf : ℕ
  right : ℕ
  outer : ℕ

variable (b : Book)

def charge (u : Plan) (r h m z w : Price) :=
  let x := X b u.binary
  let c := Crown.bill b u.recipe h (z * x) (N 4 * x)
  support b u.leaf (r + c) (m + z * Y b u.binary) + w

def insert (s : State) (r : Round) (u : Plan) (e : Price) : State :=
  let x := ratio b r.x
  let y := ratio b r.y
  let a := support b r.left (x * s.p) (s.qa + x * s.d)
  { step b s r with pa := support b u.outer (y * a) (support b u.right (x * s.qb) e) }

def plain (i : ℕ) (l : Lines) (r : Round) (u : Plan) (rs : List Round) :=
  let v := ratio b i
  let x := ratio b r.x
  let k := N 8 + N 12 * v
  let a := N 32 + N 16 * v + l.term b 0 k (N 4)
  let p := N 40 + N 20 * v + l.term b 1 (N 12 + N 14 * v) (N 6)
  let e := charge b u a (k + k) p (N 4 * x) ((N 4 + N 2 * v) * x)
  finish b (insert b (initial b i l) r u e) rs * (Y b i * b.inverse 3 ^ 6)

def skew (i : ℕ) (l : Lines) (r : Round) (u : Plan) (rs : List Round) :=
  let t := TB b i * IA b i
  let x := ratio b r.x
  let h := N 36 + N 24 * t + N 4 * t ^ 2
  let a := N 32 + N 24 * t + N 8 * t ^ 2 + Basis.termPrice b l 0 h (N 4)
  let m := N 64 + N 16 * t + Basis.termPrice b l 1 (N 44 + N 32 * t + N 4 * t ^ 2) (N 6)
  let e := charge b u a h m (N 4 * x) (N 8 * x)
  finish b (insert b (Basis.initial b i l) r u e) rs * (TA b i ^ 2 * b.inverse 3 ^ 5)

variable (M : Market)

private lemma charge_ok (u : Plan) {r h m z w : Price} {r' a c m' z' w' : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hr : M.Valid b r r') (hh : M.Valid b h (a + c)) (hm : M.Valid b m m')
    (hz : M.Valid b z z') (hw : M.Valid b w w') :
    M.Valid b (charge b u r h m z w) (value (M.t u.binary) r' a c m' z' w') := by
  have x := M.x b u.binary
  have q := Crown.bill_ok b u.recipe M ha hc hh (hz.mul x) ((M.literal b 4).mul x)
  exact ((hr.add q).support (hm.add (hz.mul (M.y b u.binary))) u.leaf).add hw

private lemma insert_ok {cost s h p} (H : Sound b M cost s h p) (r : Round) (u : Plan)
    {e : Price} {a : ℝ} (he : M.Valid b e a)
    (hf : Fit M.V (h / ((M.t r.x).y * (M.t r.y).y))
      (Step.priceWith M.V (M.t r.x).v (M.t r.y).v p a)) :
    Sound b M cost (insert b s r u e) (h / ((M.t r.x).y * (M.t r.y).y))
      (Step.priceWith M.V (M.t r.x).v (M.t r.y).v p a) := by
  have t := Axes.next b M H r
  refine ⟨.finite hf, t.center, t.first, t.extra, ?_, t.second, t.more,
    t.last, t.positive, t.discount⟩
  have x := M.vratio b r.x
  have left := (x.mul H.first).support (H.last.add (x.mul H.center)) r.left
  exact ((M.vratio b r.y).mul left).support ((x.mul H.more).support he u.right) u.outer

theorem plain_ok (i : ℕ) (l : Lines) (r : Round) (u : Plan) (rs : List Round) :
    M.Valid b (plain b i l r u rs) 1 := by
  have num := M.literal b
  have v := M.vratio b i
  have x := M.vratio b r.x
  have k := (num 8).add ((num 12).mul v)
  have a := ((num 32).add ((num 16).mul v)).add (l.term_ok b M 0 k (num 4))
  have p := ((num 40).add ((num 20).mul v)).add
    (l.term_ok b M 1 ((num 12).add ((num 14).mul v)) (num 6))
  have e := charge_ok b M u k.pos k.pos a (k.add k) p ((num 4).mul x)
    (((num 4).add ((M.two b).mul v)).mul x)
  have h := fit (projected (M.t i).v) (Base.initial_priced v.pos M.V)
    (Base.cost M.V (M.t i)) (Base.portions v.pos M.V) (M.t r.x) (M.t r.y)
    (M.t u.binary)
  have g := begin_row b M i l (div_pos (pow_pos (M.gamma b).pos _) (M.t i).yp) (start M.V _)
  exact pay b M i (finish_ok b M rs (insert_ok b M g r u e h))

theorem skew_ok (i : ℕ) (l : Lines) (r : Round) (u : Plan) (rs : List Round) :
    M.Valid b (skew b i l r u rs) 1 := by
  have num := M.literal b
  have t := (M.trB b i).mul (M.ia b i)
  have x := M.vratio b r.x
  have s := t.pow 2
  have k := ((num 36).add ((num 24).mul t)).add ((num 4).mul s)
  have a := (((num 32).add ((num 24).mul t)).add ((num 8).mul s)).add
    (Basis.term_ok b M l 0 k (num 4))
  have p := ((num 64).add ((num 16).mul t)).add
    (Basis.term_ok b M l 1 (((num 44).add ((num 32).mul t)).add ((num 4).mul s)) (num 6))
  let t' := (M.tr i).b * (M.tr i).a⁻¹
  have tp : 0 < t' := t.pos
  have first : 0 < 22 + 8 * t' + 2 * t' ^ 2 := by positivity
  have second : 0 < 14 + 16 * t' + 2 * t' ^ 2 := by positivity
  have e := charge_ok b M u first second a (k.mono (le_of_eq (by unfold t'; ring)))
    p ((num 4).mul x) ((num 8).mul x)
  have c := Basis.cost M.V ((M.tr i).b * (M.tr i).a⁻¹)
  rw [Basis.unit M] at c
  have h := fit (tilted ((M.tr i).b * (M.tr i).a⁻¹)) (Basis.initial_priced M.V t.pos)
    c (Basis.portions M.V t.pos) (M.t r.x) (M.t r.y) (M.t u.binary)
  have q := finish_ok b M rs (insert_ok b M (Basis.init_ok b M i l) r u e h)
  apply (q.mul (((M.trA b i).pow 2).mul ((M.gammaInv b).pow 5))).mono
  have hg := (M.gamma b).pos
  have ha := (M.tr i).ap
  exact le_of_eq (by field_simp)

end Shannon.Axial.Extra

module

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
  trit : ℕ
  inner : ℕ
  leaf : ℕ
  right : ℕ
  outer : ℕ

variable (b : Book)

def charge (l : Lines) (u : Plan) (r h m z w : Price) :=
  let x := X b u.binary
  let a := h * Price.fixed 1 2 + z*(x*TA b u.trit)
  let c := support b u.inner (z*(x*TB b u.trit)) (N 4*(x*TB b u.trit))
  support b u.leaf (r + l.term b 5 a c) (m + z*Y b u.binary) + w

def insert (s : State) (r : Round) (u : Plan) (e : Price) : State :=
  let x := ratio b r.x
  let y := ratio b r.y
  let a := support b r.left (x*s.p) (s.qa+x*s.d)
  { step b s r with pa := support b u.outer (y*a) (support b u.right (x*s.qb) e) }

def plain (i : ℕ) (l : Lines) (r : Round) (u : Plan) (rs : List Round) :=
  let v := ratio b i
  let x := ratio b r.x
  let k := N 8+N 12*v
  let a := N 32+N 16*v+l.term b 0 k (N 4)
  let p := N 40+N 20*v+l.term b 1 (N 12+N 14*v) (N 6)
  let e := charge b l u a (k+k) p (N 4*x) ((N 4+N 2*v)*x)
  finish b (insert b (initial b i l) r u e) rs * (Y b i * Price.inverse (ref b) 3 ^ 6)

def skew (i : ℕ) (l : Lines) (r : Round) (u : Plan) (rs : List Round) :=
  let t := TB b i * IA b i
  let x := ratio b r.x
  let h := N 36+N 24*t+N 4*t^2
  let a := N 32+N 24*t+N 8*t^2+Basis.termPrice b l 0 h (N 4)
  let m := N 64+N 16*t+Basis.termPrice b l 1 (N 44+N 32*t+N 4*t^2) (N 6)
  let e := charge b l u a h m (N 4*x) (N 8*x)
  finish b (insert b (Basis.initial b i l) r u e) rs * (TA b i ^ 2 * Price.inverse (ref b) 3 ^ 5)

variable (M : Market)

private lemma charge_ok (l : Lines) (u : Plan) {r h m z w : Price} {r' h' m' z' w' : ℝ}
    (hr : M.Valid b r r') (hh : M.Valid b h h') (hm : M.Valid b m m')
    (hz : M.Valid b z z') (hw : M.Valid b w w') :
    M.Valid b (charge b l u r h m z w) (value (M.t u.binary) (M.tr u.trit) r' h' m' z' w') := by
  have h₂ := hh.mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 2))
  rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at h₂
  have h₄ : M.Valid b (N 4) 4 := by simpa using M.num b (by decide : 0 < 4)
  have x := M.x b u.binary
  have a := h₂.add (hz.mul (x.mul (M.trA b u.trit)))
  have y := x.mul (M.trB b u.trit)
  have c := (hz.mul y).support (h₄.mul y) u.inner
  exact ((hr.add (l.term_ok b M 5 a c)).support (hm.add (hz.mul (M.y b u.binary))) u.leaf).add hw

private lemma insert_ok {cost s h p} (H : Sound b M cost s h p) (r : Round) (u : Plan)
    {e : Price} {a : ℝ} (he : M.Valid b e a)
    (hf : Fit M.V (h/((M.t r.x).y*(M.t r.y).y))
      (Step.priceWith M.V (M.t r.x).v (M.t r.y).v p a)) :
    Sound b M cost (insert b s r u e) (h/((M.t r.x).y*(M.t r.y).y))
      (Step.priceWith M.V (M.t r.x).v (M.t r.y).v p a) := by
  have t := Axes.next b M H r
  refine ⟨.finite hf,t.center,t.first,t.extra,?_,t.second,t.more,t.last,t.positive,t.discount⟩
  have x := M.vratio b r.x
  have left := (x.mul H.first).support (H.last.add (x.mul H.center)) r.left
  exact ((M.vratio b r.y).mul left).support ((x.mul H.more).support he u.right) u.outer

set_option maxHeartbeats 1500000 in
theorem plain_ok (i : ℕ) (l : Lines) (r : Round) (u : Plan) (rs : List Round) :
    M.Valid b (plain b i l r u rs) 1 := by
  have v := M.vratio b i
  have x := M.vratio b r.x
  have n4 : M.Valid b (N 4) 4 := by simpa using M.num b (by decide : 0 < 4)
  have n6 : M.Valid b (N 6) 6 := by simpa using M.num b (by decide : 0 < 6)
  have n8 : M.Valid b (N 8) 8 := by simpa using M.num b (by decide : 0 < 8)
  have n12 : M.Valid b (N 12) 12 := by simpa using M.num b (by decide : 0 < 12)
  have n14 : M.Valid b (N 14) 14 := by simpa using M.num b (by decide : 0 < 14)
  have n16 : M.Valid b (N 16) 16 := by simpa using M.num b (by decide : 0 < 16)
  have n20 : M.Valid b (N 20) 20 := by simpa using M.num b (by decide : 0 < 20)
  have n32 : M.Valid b (N 32) 32 := by simpa using M.num b (by decide : 0 < 32)
  have n40 : M.Valid b (N 40) 40 := by simpa using M.num b (by decide : 0 < 40)
  have k := n8.add (n12.mul v)
  have a := (n32.add (n16.mul v)).add (l.term_ok b M 0 k n4)
  have p := (n40.add (n20.mul v)).add (l.term_ok b M 1 (n12.add (n14.mul v)) n6)
  have e := charge_ok b M l u a (k.add k) p (n4.mul x) ((n4.add ((M.two b).mul v)).mul x)
  have h := fit (projected (M.t i).v) (Base.initial_priced v.pos M.V false)
    (Base.cost M.V (M.t i)) (Base.portions v.pos M.V) (M.t r.x) (M.t r.y)
    (M.t u.binary) (M.tr u.trit)
  have g := begin_row b M i l (div_pos (pow_pos (M.gamma b).pos _) (M.t i).yp) (start M.V _)
  exact pay b M i (finish_ok b M rs (insert_ok b M g r u e h))

set_option maxHeartbeats 1500000 in
theorem skew_ok (i : ℕ) (l : Lines) (r : Round) (u : Plan) (rs : List Round) :
    M.Valid b (skew b i l r u rs) 1 := by
  have t := (M.trB b i).mul (M.ia b i)
  have x := M.vratio b r.x
  have n4 : M.Valid b (N 4) 4 := by simpa using M.num b (by decide : 0 < 4)
  have n6 : M.Valid b (N 6) 6 := by simpa using M.num b (by decide : 0 < 6)
  have n8 : M.Valid b (N 8) 8 := by simpa using M.num b (by decide : 0 < 8)
  have n16 : M.Valid b (N 16) 16 := by simpa using M.num b (by decide : 0 < 16)
  have n24 : M.Valid b (N 24) 24 := by simpa using M.num b (by decide : 0 < 24)
  have n32 : M.Valid b (N 32) 32 := by simpa using M.num b (by decide : 0 < 32)
  have n36 : M.Valid b (N 36) 36 := by simpa using M.num b (by decide : 0 < 36)
  have n44 : M.Valid b (N 44) 44 := by simpa using M.num b (by decide : 0 < 44)
  have n64 : M.Valid b (N 64) 64 := by simpa using M.num b (by decide : 0 < 64)
  have s := t.pow 2
  have k := (n36.add (n24.mul t)).add (n4.mul s)
  have a := ((n32.add (n24.mul t)).add (n8.mul s)).add (Basis.term_ok b M l 0 k n4)
  have p := (n64.add (n16.mul t)).add
    (Basis.term_ok b M l 1 ((n44.add (n32.mul t)).add (n4.mul s)) n6)
  have e := charge_ok b M l u a k p (n4.mul x) (n8.mul x)
  have c := Basis.cost M.V ((M.tr i).b*(M.tr i).a⁻¹)
  rw [Basis.unit M] at c
  have h := fit (tilted ((M.tr i).b*(M.tr i).a⁻¹)) (Basis.initial_priced M.V t.pos)
    c (Basis.portions M.V t.pos) (M.t r.x) (M.t r.y) (M.t u.binary) (M.tr u.trit)
  rw [show ∀ (v : ℝ), 22+8*v+2*v^2+(14+16*v+2*v^2) = Basis.active v by
    intro v; unfold Basis.active; ring] at h
  have q := finish_ok b M rs (insert_ok b M (Basis.init_ok b M i l) r u e h)
  apply (q.mul (((M.trA b i).pow 2).mul ((M.gammaInv b).pow 5))).mono
  have hg := (M.gamma b).pos
  have ha := (M.tr i).ap
  exact le_of_eq (by field_simp)

end Shannon.Axial.Extra

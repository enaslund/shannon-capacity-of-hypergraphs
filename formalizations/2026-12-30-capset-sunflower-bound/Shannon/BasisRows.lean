module

public import Shannon.BasisPrice
public import Shannon.AxialRows

@[expose] public section

/-!
# Charging the two weighted coordinates

All five initial prices use the same ternary contact. The ordered
positions are then charged by the two-arm recursion in AxialRows.
-/

namespace Shannon.Axial.Basis
open Tensor Target Tangent

variable (b : Book)

def termPrice (l : Axes.Lines) (j : ℕ) (h c : Price) := l.term b j (h * Price.fixed 1 2) c

def initial (i : ℕ) (l : Axes.Lines) : Axes.State :=
  let t := TB b i * IA b i
  let a := N 32+N 24*t+N 8*t^2
  let h := N 36+N 24*t+N 4*t^2
  let z := termPrice b l 0 h (N 4)
  let u := a+h+z
  let w := a+N 2*z
  let p := N 64+N 16*t+termPrice b l 1 (N 44+N 32*t+N 4*t^2) (N 6)
  let q := N 86+N 32*t+N 2*t^2+termPrice b l 2 (N 22+N 16*t+N 2*t^2) (N 2)
  let k := N 15+N 12*t+t^2+termPrice b l 3 (N 11+N 8*t+t^2) (N 1)
  let c := N 56+N 8*t+termPrice b l 4 (N 2*k) (N 8)
  ⟨N 12,support b l.p u p,support b l.plus u c,support b l.pa w p,
    support b l.q u q,support b l.q u q,support b l.qa w q,N 1⟩

def row (i : ℕ) (l : Axes.Lines) (rs : List Axes.Round) :=
  Axes.finish b (initial b i l) rs * (TA b i ^ 2 * Price.inverse (ref b) 3 ^ 5)

variable (M : Market)

lemma term_ok (l : Axes.Lines) (j : ℕ) {a c : Price} {u v : ℝ} (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (termPrice b l j a c) (term M.V u v) := by
  have h := ha.mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 2))
  rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at h
  exact l.term_ok b M j h hc

lemma unit (x : TritContact M.V) :
    K M.V 1 1 (x.b*x.a⁻¹) = x.a⁻¹ := by
  have h := ternary.scale M.V ![x.a,x.a,x.b] (inv_nonneg.mpr x.ap.le)
  rw [show ternary.price M.V ![x.a,x.a,x.b] = 1 from x.unit,mul_one] at h
  rw [K]
  conv_rhs => rw [← h]
  congr 1
  funext i
  fin_cases i <;> simp [x.ap.ne',mul_comm]

set_option maxHeartbeats 1200000 in
lemma init_ok (i : ℕ) (l : Axes.Lines) :
    let t := (M.tr i).b*(M.tr i).a⁻¹
    let cost := (M.tr i).a⁻¹ ^ 2 * capacity C3 ^ 5
    Axes.Sound b M cost (initial b i l) cost (prices M.V t) := by
  have t := (M.trB b i).mul (M.ia b i)
  have h := start M.V t.pos
  rw [unit M] at h
  have hc := mul_pos (pow_pos (inv_pos.mpr (M.tr i).ap) 2) (pow_pos (M.gamma b).pos 5)
  have k : M.Valid b (N 1) (((M.tr i).a⁻¹^2*capacity C3^5)/((M.tr i).a⁻¹^2*capacity C3^5)) := by
    rw [div_self hc.ne']
    exact M.one b
  have n4 : M.Valid b (N 4) 4 := by simpa using M.num b (by decide : 0 < 4)
  have n6 : M.Valid b (N 6) 6 := by simpa using M.num b (by decide : 0 < 6)
  have n8 : M.Valid b (N 8) 8 := by simpa using M.num b (by decide : 0 < 8)
  have n11 : M.Valid b (N 11) 11 := by simpa using M.num b (by decide : 0 < 11)
  have n12 : M.Valid b (N 12) 12 := by simpa using M.num b (by decide : 0 < 12)
  have n15 : M.Valid b (N 15) 15 := by simpa using M.num b (by decide : 0 < 15)
  have n16 : M.Valid b (N 16) 16 := by simpa using M.num b (by decide : 0 < 16)
  have n22 : M.Valid b (N 22) 22 := by simpa using M.num b (by decide : 0 < 22)
  have n24 : M.Valid b (N 24) 24 := by simpa using M.num b (by decide : 0 < 24)
  have n32 : M.Valid b (N 32) 32 := by simpa using M.num b (by decide : 0 < 32)
  have n36 : M.Valid b (N 36) 36 := by simpa using M.num b (by decide : 0 < 36)
  have n44 : M.Valid b (N 44) 44 := by simpa using M.num b (by decide : 0 < 44)
  have n56 : M.Valid b (N 56) 56 := by simpa using M.num b (by decide : 0 < 56)
  have n64 : M.Valid b (N 64) 64 := by simpa using M.num b (by decide : 0 < 64)
  have n86 : M.Valid b (N 86) 86 := by simpa using M.num b (by decide : 0 < 86)
  have g := M.two b
  have s := t.pow 2
  have a := (n32.add (n24.mul t)).add (n8.mul s)
  have u₀ := (n36.add (n24.mul t)).add (n4.mul s)
  have z := term_ok b M l 0 u₀ n4
  have u := (a.add u₀).add z
  have w := a.add (g.mul z)
  have p := (n64.add (n16.mul t)).add
    (term_ok b M l 1 ((n44.add (n32.mul t)).add (n4.mul s)) n6)
  have q := ((n86.add (n32.mul t)).add (g.mul s)).add
    (term_ok b M l 2 ((n22.add (n16.mul t)).add (g.mul s)) g)
  have inner₀ := ((n15.add (n12.mul t)).add s).add
    (term_ok b M l 3 ((n11.add (n8.mul t)).add s) (M.one b))
  have c := (n56.add (n8.mul t)).add (term_ok b M l 4 (g.mul inner₀) n8)
  exact ⟨.finite h,n12,u.support p l.p,u.support c l.plus,w.support p l.pa,
    u.support q l.q,u.support q l.q,w.support q l.qa,hc,k⟩

theorem valid (i : ℕ) (l : Axes.Lines) (rs : List Axes.Round) :
    M.Valid b (row b i l rs) 1 := by
  have h := Axes.finish_ok b M rs (init_ok b M i l)
  apply (h.mul (((M.trA b i).pow 2).mul ((M.gammaInv b).pow 5))).mono
  have hg := (M.gamma b).pos
  have ha := (M.tr i).ap
  exact le_of_eq (by field_simp)

end Shannon.Axial.Basis

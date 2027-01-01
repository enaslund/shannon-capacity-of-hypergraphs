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

def termPrice (l : Axes.Lines) (j : Fin 5) (h c : Price) := l.term b j (h * Price.fixed 1 2) c

def initial (i : ℕ) (l : Axes.Lines) : Axes.State :=
  let t := TB b i * IA b i
  let a := N 32 + N 24 * t + N 8 * t ^ 2
  let h := N 36 + N 24 * t + N 4 * t ^ 2
  let z := termPrice b l 0 h (N 4)
  let u := a + h + z
  let w := a + N 2 * z
  let p := N 64 + N 16 * t + termPrice b l 1 (N 44 + N 32 * t + N 4 * t ^ 2) (N 6)
  let q := N 86 + N 32 * t + N 2 * t ^ 2 + termPrice b l 2 (N 22 + N 16 * t + N 2 * t ^ 2) (N 2)
  let k := N 15 + N 12 * t + t ^ 2 + termPrice b l 3 (N 11 + N 8 * t + t ^ 2) (N 1)
  let c := N 56 + N 8 * t + termPrice b l 4 (N 2 * k) (N 8)
  ⟨N 12, support b l.p u p, support b l.plus u c, support b l.pa w p,
    support b l.q u q, support b l.q u q, support b l.qa w q, N 1⟩

variable (M : Market)

lemma term_ok (l : Axes.Lines) (j : Fin 5) {a c : Price} {u v : ℝ} (ha : M.Valid b a u)
    (hc : M.Valid b c v) :
    M.Valid b (termPrice b l j a c) (term M.V u v) := by
  have h := ha.mul (M.rational b 1 2)
  rw [Nat.cast_one, Nat.cast_ofNat, mul_one_div] at h
  exact l.term_ok b M j h hc

lemma unit (x : TritContact M.V) :
    K M.V 1 1 (x.b * x.a⁻¹) = x.a⁻¹ := by
  have h := ternary.scale M.V ![x.a, x.a, x.b] (inv_nonneg.mpr x.ap.le)
  rw [show ternary.price M.V ![x.a, x.a, x.b] = 1 from x.unit, mul_one] at h
  rw [K]
  conv_rhs => rw [← h]
  congr 1
  funext i
  fin_cases i <;> simp [x.ap.ne', mul_comm]

lemma init_ok (i : ℕ) (l : Axes.Lines) :
    let t := (M.tr i).b * (M.tr i).a⁻¹
    let cost := (M.tr i).a⁻¹ ^ 2 * capacity C3 ^ 5
    Axes.Sound b M cost (initial b i l) cost (prices M.V t) := by
  have num := M.literal b
  have t := (M.trB b i).mul (M.ia b i)
  have h := start M.V t.pos
  rw [unit M] at h
  have hc := mul_pos (pow_pos (inv_pos.mpr (M.tr i).ap) 2) (pow_pos (M.gamma b).pos 5)
  have g := M.two b
  have s := t.pow 2
  have a := ((num 32).add ((num 24).mul t)).add ((num 8).mul s)
  have u₀ := ((num 36).add ((num 24).mul t)).add ((num 4).mul s)
  have z := term_ok b M l 0 u₀ (num 4)
  have u := (a.add u₀).add z
  have w := a.add (g.mul z)
  have p := ((num 64).add ((num 16).mul t)).add
    (term_ok b M l 1 (((num 44).add ((num 32).mul t)).add ((num 4).mul s)) (num 6))
  have q := (((num 86).add ((num 32).mul t)).add (g.mul s)).add
    (term_ok b M l 2 (((num 22).add ((num 16).mul t)).add (g.mul s)) g)
  have inner₀ := (((num 15).add ((num 12).mul t)).add s).add
    (term_ok b M l 3 (((num 11).add ((num 8).mul t)).add s) (M.one b))
  have c := ((num 56).add ((num 8).mul t)).add (term_ok b M l 4 (g.mul inner₀) (num 8))
  exact ⟨.finite h, (num 12), u.support p l.p, u.support c l.plus, w.support p l.pa,
    u.support q l.q, u.support q l.q, w.support q l.qa, hc, M.unitRatio b hc⟩

end Shannon.Axial.Basis

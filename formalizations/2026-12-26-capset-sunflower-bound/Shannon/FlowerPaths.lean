module

public import Shannon.FlowerRoutePrice
public import Shannon.FlowerTerminal

@[expose] public section

/-!
# The two starting alphabets for a route

A signed input uses its two arms directly. In a shell input, the full
set goes on the first arm. A shell can also use the special one-position
splits from `shell_start`, with or without the moved center.
-/

namespace Shannon.Flower.Wide
open Tensor Target Schedule

namespace Route
variable (f : Route) (b : Book)

def onShell (x y z : Quote) := f.price b ⟨x,b.sun (f.gate 0) y z,z,some y⟩
def onSigned (x y z : Quote) := f.price b ⟨x,y,z,none⟩

variable {b} (M : Panel b) {x y z : Quote} {a c d : ℝ}

lemma signed_ok (hx : M.L x a) (hy : M.L y c) (hz : M.L z d)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    M.L (f.onSigned b x y z) (A M.V a c d) := by
  have h : f.Basis M (basic a c d) ⟨x,y,z,none⟩ 0 := by
    refine ⟨?_,rfl,hx,?_,by simp⟩
    · intro k
      fin_cases k <;> assumption
    intro s
    simp only [Valid,Seed.initial,bits_empty]
    cases s
    · exact ⟨_,Base.empty_role (B := basic a c d) 1 hc ∅ none,hy⟩
    · exact ⟨_,Base.empty_role (B := basic a c d) 2 hd ∅ none,hz⟩
  exact h.price

lemma shell_ok (hx : M.L x a) (hy : M.L y c) (hz : M.L z d)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    M.L (f.onShell b x y z) (shellCost M.V a c d) := by
  have k := shell_start M.V (f.weight M) (f.positive M) ha hc hd
  have h : f.Basis M (marked a c d) ⟨x,b.sun (f.gate 0) y z,z,some y⟩ 0 := by
    refine ⟨?_,rfl,hx,?_,?_⟩
    · intro j
      fin_cases j <;> assumption
    · intro s
      simp only [Valid,Seed.initial,bits_empty]
      cases s
      · have init := M.sun (f.gate 0) hy hz
        rw [ordered_value M.V _ _ hd] at init
        exact ⟨_,(k 0).1,init⟩
      · exact ⟨_,Base.empty_role (B := marked a c d) 3 hd ∅ none,hz⟩
    · rintro e he j i
      obtain rfl := Option.some.inj he
      have t := f.paid M j
      have l := M.plus hy (t.mul hz)
      have g := M.sun i l (M.plus hz (t.mul hx))
      have r := M.sun i l hz
      rw [ordered_value M.V _ _ (add_pos hd (mul_pos (f.positive M j) ha)),add_comm d] at g
      rw [ordered_value M.V _ _ hd] at r
      exact ⟨⟨_,(k j).2.1,g⟩,⟨_,(k j).2.2,r⟩⟩
  exact h.price

end Route

inductive Path where
  | odd (f : Route)
  | crane (double : Bool) (i j tape : ℕ) (f : Route) (last : End)

def Path.price (b : Book) : Path → Quote
  | .odd f => f.onShell b 6 1 10 * b.inv 0
  | .crane double i j tape f last =>
    let v := b.ratio i
    let u := f.onShell b 5 v (5*(1+v))
    last.quote b (b.layout double i (if double then j else 0) (gates tape) u)

namespace Panel
variable {b : Book} (M : Panel b)

lemma path (q : Path) : M.L (q.price b) 1 := by
  cases q with
  | odd f =>
    have h := f.shell_ok M M.six M.one M.ten (by norm_num) zero_lt_one (by norm_num)
    exact ((h.mono M.g.hP).mul M.pInv).mono
      (mul_inv_cancel₀ (zero_lt_one.trans_le M.g.pP).ne').le
  | crane double i j tape f last =>
    have v := M.ratio i
    have u := f.shell_ok M M.five v (M.five.mul (M.plus M.one v)) (by norm_num)
      (M.t i).vp (mul_pos (by norm_num) (add_pos zero_lt_one (M.t i).vp))
    cases double
    · exact (M.crane i (gates tape) u).quote last
    · exact (M.crane2 i j (gates tape) u).quote last

end Panel
end Shannon.Flower.Wide

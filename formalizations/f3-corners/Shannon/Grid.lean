module

public import Shannon.Tiles

@[expose] public section

/-!
# Disjointness of the first labels

Use integer barycentric coordinates on the open triangles. The six
offsets move the coordinates by a bounded amount. They also keep
each digit far enough from an endpoint to absorb any incoming carry.
-/

namespace Shannon.TernaryCorner.Tiles
open Finset
variable {N : ℕ}

abbrev Grid (N : ℕ) := Σ i : Fin N, Fin (i.val+1)

def size (N : ℕ) := 18 * (N+12)
theorem size_pos (N) : 0 < size N := by unfold size; omega

def bary (x : Grid N) : J → ℤ :=
  ![(N : ℤ)-x.1.val-1, (x.1.val : ℤ)-x.2.val, (x.2.val : ℤ)+1]

theorem bary_nn (x : Grid N) (i) : 0 ≤ bary x i := by
  fin_cases i <;> simp [bary] <;> omega

theorem bary_sum (x : Grid N) : bary x 0 + bary x 1 + bary x 2 = N := by
  simp [bary]
  ring

def weights (p : Patch) (x : Grid N) (c : Fin 6) (i : J) := 6 * bary x i + offset p c i

theorem weights_lower (p) (x : Grid N) (c i) : 12 ≤ weights p x c i :=
  by unfold weights; linarith [(offpos p c i).1,bary_nn x i]

theorem weights_sum (p) (x : Grid N) (c) :
    weights p x c 0 + weights p x c 1 + weights p x c 2 = 6*((N : ℤ)+12) := by
  unfold weights
  linarith [bary_sum x,offsum p c]

private theorem weights_injective (p) {x y : Grid N} {c d}
    (h : weights p x c = weights p y d) : x = y ∧ c = d := by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  unfold weights at h1 h2
  obtain rfl := offinj p c d (by omega) (by omega)
  rcases x with ⟨i,k⟩
  rcases y with ⟨j,l⟩
  simp [bary] at h1 h2
  obtain rfl : i = j := Fin.ext (by omega)
  obtain rfl : k = l := Fin.ext (by omega)
  exact ⟨rfl,rfl⟩

def position (t : Tile) (x : Grid N) (c : Fin 6) (j : J) :=
  dot (axis t j) (bary x) + dot (axis t j) (offset t.1 c) / 6

theorem scaled (t) (x : Grid N) (c j) :
    6 * position t x c j = dot (axis t j) (weights t.1 x c) := by
  unfold position
  have h := divides t c j
  rw [mul_add,show 6 * (dot (axis t j) (offset t.1 c) / 6) =
      dot (axis t j) (offset t.1 c) by omega]
  unfold dot weights
  ring

theorem position_zero (t) (x : Grid N) (c) :
    position t x c 0 + position t x c 1 + position t x c 2 = 0 := by
  have h : 6 * (position t x c 0 + position t x c 1 + position t x c 2) = 0 := by
    rw [mul_add, mul_add, scaled, scaled, scaled]
    simp only [dot]
    linear_combination weights t.1 x c 0 * zero_axes t 0 + weights t.1 x c 1 * zero_axes t 1 +
      weights t.1 x c 2 * zero_axes t 2
  omega

private theorem project (p) (x : Grid N) (c) (a : J → ℤ) :
    bot a * (6*((N : ℤ)+12)) + 12 * (top a - bot a) ≤ dot a (weights p x c) ∧
    dot a (weights p x c) ≤ top a * (6*((N : ℤ)+12)) - 12 * (top a - bot a) := by
  let w := weights p x c
  have b (i) : bot a ≤ a i ∧ a i ≤ top a := by
    fin_cases i <;> simp [bot, top]
  have lo (i) := mul_nonneg (sub_nonneg.mpr (b i).1) (sub_nonneg.mpr (weights_lower p x c i))
  have hi (i) := mul_nonneg (sub_nonneg.mpr (b i).2) (sub_nonneg.mpr (weights_lower p x c i))
  have z : top a + 2 * bot a ≤ a 0 + a 1 + a 2 ∧
      a 0 + a 1 + a 2 ≤ bot a + 2 * top a := by unfold bot top; omega
  rw [← weights_sum p x c]
  simp only [dot]
  constructor
  · linarith only [lo 0,lo 1,lo 2,z.1]
  · linarith only [hi 0,hi 1,hi 2,z.2]

theorem position_range (t) (x : Grid N) (c j) :
    if isNeg t j then -↑(size N) + 4 ≤ position t x c j ∧ position t x c j ≤ -4
    else 4 ≤ position t x c j ∧ position t x c j ≤ ↑(size N) - 4 := by
  have u := project t.1 x c (axis t j)
  rw [← scaled] at u
  have l : -12 ≤ bot (axis t j) ∧ top (axis t j) ≤ 12 :=
    by have := small t j 0; have := small t j 1; have := small t j 2; unfold bot top; omega
  have w : bot (axis t j) < top (axis t j) := varying t (j,false)
  have z := signs t j
  simp only [size,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  split at z <;> simp only [*,ite_true] <;> constructor <;>
    nlinarith [Nat.cast_nonneg (α := ℤ) N]

private theorem diameter (t) (x : Grid N) (c i j) :
    position t x c i - position t x c j < ↑(size N) := by
  let a (k) := axis t i k - axis t j k
  have hi : top a ≤ 18 := by
    have := width t i j 0; have := width t i j 1; have := width t i j 2
    unfold top a; omega
  have lo : bot a < 18 := by
    obtain ⟨k,h⟩ := inside t i j
    fin_cases k <;> simp [bot,a] at * <;> omega
  have u := (project t.1 x c a).2
  have eq : dot a (weights t.1 x c) = 6 * position t x c i - 6 * position t x c j := by
    rw [scaled,scaled]
    unfold dot a
    ring
  rw [eq] at u
  simp only [size,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  nlinarith [Nat.cast_nonneg (α := ℤ) N]

private theorem tile_eq {t u : Tile} {x y : Grid N} {c d}
    (h : position t x c = position u y d) : t = u := by
  by_contra w
  obtain ⟨k,hk⟩ := separate_faces t u w
  have l := project t.1 x c (form t k)
  have r := project u.1 y d (form u k)
  have e : dot (form t k) (weights t.1 x c) = dot (form u k) (weights u.1 y d) := by
    by_cases b : k.2 = true
    · have f (t : Tile) (x : Grid N) (c) : dot (form t k) (weights t.1 x c) =
          6 * position t x c k.1 - 6 * position t x c (k.1+1) := by
        rw [scaled,scaled]
        simp only [form,b,ite_true,dot]
        ring
      rw [f,f,h]
    · have f (v) : form v k = axis v k.1 := funext fun i => by simp [form,b]
      rw [f,f]
      rw [← scaled,← scaled,h]
  have a := varying t k
  have b := varying u k
  rcases hk with y|y <;> nlinarith [Nat.cast_nonneg (α := ℤ) N]

private theorem independent (t : Tile) (v w : J → ℤ)
    (h : v 0 + v 1 + v 2 = w 0 + w 1 + w 2)
    (e : ∀ j, dot (axis t j) v = dot (axis t j) w) : v = w := by
  have eq (j) : (axis t j 0 - axis t j 2) * (v 0 - w 0) +
      (axis t j 1 - axis t j 2) * (v 1 - w 1) = 0 := by
    have zj := e j
    unfold dot at zj
    linear_combination zj - axis t j 2 * h
  have a : v 0 = w 0 := by
    apply mul_left_cancel₀ (nonsingular t)
    simp only [det]
    linear_combination (axis t 1 1 - axis t 1 2) * eq 0 -
      (axis t 0 1 - axis t 0 2) * eq 1
  have b : v 1 = w 1 := by
    apply mul_left_cancel₀ (nonsingular t)
    simp only [det]
    linear_combination (axis t 0 0 - axis t 0 2) * eq 1 -
      (axis t 1 0 - axis t 1 2) * eq 0
  funext i
  fin_cases i
  · exact a
  · exact b
  · change v 2 = w 2
    omega

/-- A zero-sum triple of diameter strictly less than L has a unique lift
with those two properties. -/
theorem unique_lift {L : ℤ} {a b : J → ℤ}
    (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0)
    (da : ∀ i j, a i - a j < L) (db : ∀ i j, b i - b j < L)
    (e : ∀ i, L ∣ a i - b i) : a = b := by
  have lim (i) (u : b i < a i) : L ≤ a i - b i := Int.le_of_dvd (by omega) (e i)
  have lim' (i) (u : a i < b i) : L ≤ b i - a i :=
    Int.le_of_dvd (by omega) (by simpa using dvd_neg.mpr (e i))
  have bound (i) : a i ≤ b i := by
    by_contra! g
    have all (j) : b j ≤ a j := by
      by_contra! r
      linarith [lim i g,lim' j r,da i j,db j i]
    have h0 := all 0; have h1 := all 1; have h2 := all 2
    fin_cases i <;> simp at g <;> omega
  have h0 := bound 0; have h1 := bound 1; have h2 := bound 2
  funext i
  fin_cases i <;> simp <;> omega

theorem recover {t u : Tile} {x y : Grid N} {c d}
    (h : ∀ j, (size N : ℤ) ∣ position t x c j - position u y d j) :
    t = u ∧ x = y ∧ c = d := by
  have e := unique_lift (position_zero t x c) (position_zero u y d)
    (diameter t x c) (diameter u y d) h
  obtain rfl := tile_eq e
  refine ⟨rfl,weights_injective t.1 (independent t _ _ ?_ ?_)⟩
  · rw [weights_sum,weights_sum]
  · intro j
    rw [← scaled,← scaled,e]

end Shannon.TernaryCorner.Tiles

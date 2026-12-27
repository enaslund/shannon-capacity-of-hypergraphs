module

public import Shannon.SignedOrders
public import Shannon.SignedSeed

@[expose] public section

/-!
# Closing the marked pair

Read the two reserved positions by the paired rule, then apply one
last signed step and retain the first arm. Divide by the host price
by multiplying by the corresponding y coordinates.
-/

namespace Shannon.Axial.Chains
open Tensor Target Tangent Schedule

structure Plan where
  low : List ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  seed : Seed
  first : ℕ × ℕ

def Plan.index (f : Plan) : ℕ → ℕ
  | 0 => f.x
  | 1 => f.y
  | j+2 => f.low[j]?.getD 0

structure Last where
  x : ℕ
  p : ℕ
  y : ℕ
  q : ℕ
  z : ℕ

variable (b : Book) (f : Plan)

def Plan.job : Job :=
  let g := Seed.first b f.seed
  let h := Seed.second b f.seed
  let x := Seed.center b f.seed
  let v := fun j => ratio b (f.index j)
  ⟨grid,f.low.length,v,x,
    ⟨g,h,support b f.first.1 (v 0 * h) g,support b f.first.2 (v 1 * h) g⟩,
    fun j l => support b l (v j * h) (g + v j * x)⟩

def finish (a : Arms) (l : Last) :=
  let x := ratio b f.x
  let y := ratio b f.y
  let z := ratio b f.z
  let d := Seed.center b f.seed
  let p := support b l.p (y*support b l.x (x*a.g) (a.h+x*d)) (y*d+a.r)
  let q := support b l.q (x*a.t) (x*d+support b l.y (y*a.g) a.h)
  support b l.z (z*p) (z*d+q)

def discount : ℕ → Price
  | 0 => N 1
  | n+1 => discount n * Y b (f.index (n+2))

def row (program : List ℕ) (l : Last) :=
  let w := run b (f.job b) program
  if w.mask = 2^f.low.length-1 then
    Seed.close b f.seed (finish b f w.arms l * discount b f f.low.length *
      Y b f.x * Y b f.y * Y b f.z)
  else N 1

noncomputable section

variable (M : Market)

structure Source where
  z : ℝ
  u : ℝ
  w : ℝ
  center : M.Valid b (Seed.center b f.seed) z
  first : M.Valid b (Seed.first b f.seed) u
  second : M.Valid b (Seed.second b f.seed) w

namespace Source

variable {b f M} (D : Source b f M)

def weight (M : Market) (f : Plan) (i : ℕ) := (M.t (f.index i)).v

lemma positive (M : Market) (f : Plan) (i : ℕ) : 0 < weight M f i := (M.t _).vp

lemma base_pos (i) : 0 < (basic D.z D.u D.w).w i := by
  fin_cases i
  · exact D.center.pos
  · exact D.first.pos
  · exact D.second.pos

def input : Input (Fin 3) b (f.job b) M.toPanel where
  base := basic D.z D.u D.w
  weight := weight M f
  z := D.z
  center := D.center
  factor i := M.vratio b (f.index i)
  center_arm J := Base.empty_role 0 (D.base_pos 0) J none

theorem starts : D.input.Starts := by
  have hg : D.input.Earn ∅ none 1 (Seed.first b f.seed) :=
    ⟨_,Base.empty_role (B := D.input.base) 1 (D.base_pos 1) _ _,D.first⟩
  have hh : D.input.Earn ∅ none 2 (Seed.second b f.seed) :=
    ⟨_,Base.empty_role (B := D.input.base) 2 (D.base_pos 2) _ _,D.second⟩
  refine ⟨⟨hg,hh,?_,?_⟩,?_⟩
  · exact hh.append (by decide) (hg.marked (j := 0) (by simp)) (by simp) f.first.1
  · exact hh.append (by decide) (hg.marked (j := 1) (by simp)) (by simp) f.first.2
  · intro j l
    exact hh.sum (by decide) hg (j := j) (by simp) rfl l

variable {D} {J : Finset ℕ} {a : Arms}

private lemma retain {z q p v : ℝ} {V : Global cap}
    (hz : 0 < z) (hq : 0 < q) (hp : 0 < p) (hv : 0 < v) :
    S V (v*p) (v*z+q) ≤ Binary.s V v * A V z q p := by
  have h := signed_step V hz hq hp hv
  rw [congrFun (section_one V) v] at h
  exact le_trans (signed.lower V ![z,S V (v*p) (v*z+q),S V (v*q) p] 1) h

private theorem last_pair (h : D.input.Good J a) (hx : 0 ∉ J) (hy : 1 ∉ J) (l : Last) :
    M.Valid b (finish b f a l) (Binary.s M.V (M.t f.z).v *
      ((∏ j ∈ insert 0 (insert 1 J), Binary.s M.V (weight M f j)) * A M.V D.z D.u D.w)) := by
  obtain ⟨r,hr,vr⟩ := h.r
  obtain ⟨s,hs,vs⟩ := h.g.sum (by decide) (h.h.marked hx) hx rfl l.x
  obtain ⟨t,ht,vt⟩ := h.t
  obtain ⟨u,hu,vu⟩ := h.g.append (by decide) h.h hy l.y
  have hp := Base.paired_price (positive M f) D.base_pos 0 rfl
    (by decide : (0:ℕ) ≠ 1) hx hy hr hs ht hu
  have x := M.vratio b f.x
  have y := M.vratio b f.y
  have z := M.vratio b f.z
  have p := (y.mul vs).support ((y.mul D.center).add vr) l.p
  have q := (x.mul vt).support ((x.mul D.center).add vu) l.q
  rw [ordered_value _ _ _ ((y.mul D.center).add vr).pos] at p
  rw [ordered_value _ _ _ ((x.mul D.center).add vu).pos] at q
  apply ((z.mul p).support ((z.mul D.center).add q) l.z).mono
  exact (retain D.center.pos q.pos p.pos z.pos).trans (mul_le_mul_of_nonneg_left hp
    (by rw [(M.t f.z).bill]; exact (one_div_pos.mpr (M.t f.z).yp).le))

def costLow (M : Market) (f : Plan) (n : ℕ) :=
  ∏ j ∈ Finset.range n, Binary.s M.V (weight M f (j+2))

lemma cost_pos (M : Market) (f : Plan) (n : ℕ) : 0 < costLow M f n := by
  apply Finset.prod_pos
  intro i _
  unfold weight
  rw [Contact.bill]
  exact one_div_pos.mpr (M.t _).yp

private lemma cost_valid (M : Market) (b : Book) (f : Plan) (n : ℕ) :
    M.Valid b (Chains.discount b f n) (costLow M f n)⁻¹ := by
  induction n with
  | zero => simpa [costLow,Chains.discount] using M.one b
  | succ n ih =>
    rw [costLow,Finset.prod_range_succ,mul_inv,weight,Contact.bill,one_div,inv_inv]
    exact ih.mul (M.y b _)

theorem finish_valid (D : Source b f M) (program : List ℕ) (l : Last)
    (he : (run b (f.job b) program).mask = 2^f.low.length-1) :
    M.Valid b (finish b f (run b (f.job b) program).arms l)
      (Binary.s M.V (M.t f.z).v *
        ((Binary.s M.V (M.t f.x).v * (Binary.s M.V (M.t f.y).v *
          costLow M f f.low.length)) * A M.V D.z D.u D.w)) := by
  have h := D.starts.program_ok program
  change D.input.Good (lowSet f.low.length (run b (f.job b) program).mask) _ at h
  rw [he] at h
  have hx := fresh (by decide : 0 < 2) f.low.length (2^f.low.length-1)
  have hy := fresh (by decide : 1 < 2) f.low.length (2^f.low.length-1)
  have w := last_pair h hx hy l
  rw [Finset.prod_insert (by simp [hx]),Finset.prod_insert hy,full,
    Finset.prod_image (by intro i _ j _ e; exact Nat.add_right_cancel e)] at w
  exact w

end Source

theorem valid (M : Market) (program : List ℕ) (l : Last) :
    M.Valid b (row b f program l) 1 := by
  simp only [row]
  split
  next he =>
    obtain ⟨z,u,v,hz,hu,hv,h⟩ := Seed.valid b M f.seed
    let D : Source b f M := ⟨z,u,v,hz,hu,hv⟩
    have w := D.finish_valid program l he
    simp only [Contact.bill] at w
    have hx := (M.t f.x).yp
    have hy := (M.t f.y).yp
    have hz := (M.t f.z).yp
    have hc := Source.cost_pos M f f.low.length
    have g := w.mul (Source.cost_valid M b f f.low.length)
    apply h
    apply (((g.mul (M.y b f.x)).mul (M.y b f.y)).mul (M.y b f.z)).mono
    change _ ≤ A M.V D.z D.u D.w
    exact le_of_eq (by field_simp)
  next => exact M.one b

end
end Shannon.Axial.Chains

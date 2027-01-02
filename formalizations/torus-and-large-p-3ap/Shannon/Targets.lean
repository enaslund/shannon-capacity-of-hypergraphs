module

public import Shannon.Batches

@[expose] public section

/-!
# Comparing the revenue with a linear spline

The price is affine between consecutive knots. Restrict each
quadratic lower bound to those pieces before deducting its error.
-/

namespace Shannon
open Set

lemma exists_blend {a b t : ℝ} (h : t ∈ Icc a b) :
    ∃ u ∈ Icc (0:ℝ) 1, t = blend u a b := by
  rcases h.1.eq_or_lt with e|e
  · exact ⟨0,by simp,by simp [e]⟩
  have hb := e.trans_le h.2
  refine ⟨(t-a)/(b-a),⟨div_nonneg (by linarith) (by linarith),?_⟩,?_⟩
  · rw [div_le_one (by linarith)]; linarith [h.2]
  have he := blend_dist (x := a) (y := b) ((t-a)/(b-a))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hb.ne')] at he
  linarith

namespace Spline
variable (f : Spline) {i : ℕ} {x y v : ℝ}

lemma on_piece (hi : i < f.n) (hx : f.index x ∈ Icc (i:ℝ) (i+1)) :
    f.val x = blend (f.index x-i) (f.v i) (f.v (i+1)) := by
  have he : x = blend (f.index x-i) (knot f.n i) (knot f.n (i+1)) :=
    f.index_mono.injective (by rw [f.idx_part,add_sub_cancel])
  exact (congrArg f.val he).trans
    (f.piece hi ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩)

lemma on_interval (hi : i < f.n) (hx : f.index x ∈ Icc (i:ℝ) (i+1))
    (hy : f.index y ∈ Icc (i:ℝ) (i+1)) (hv : v ∈ Icc (0:ℝ) 1) :
    f.val (blend v x y) = blend v (f.val x) (f.val y) := by
  rw [f.on_piece hi (show f.index (blend v x y) ∈ Icc (i:ℝ) (i+1) from by
    rw [idx_blend]; exact blend_mem hv hx hy),f.on_piece hi hx,f.on_piece hi hy,idx_blend]
  unfold blend; ring

end Spline

namespace Row.Book
variable (B : Book) (X : Edge) (P : Curve)

def index (x : Exact) := Exact.natural B.T.n*(x+1/2)
def inside (i : ℕ) (x : Exact) :=
  Exact.le (Exact.natural i) (B.index x) && Exact.le (B.index x) (Exact.natural i+1)
def target (x : Exact) := B.p.c*B.p.t*(B.T.atValue x+B.δ)

def portion (i : ℕ) (J : Edge) :=
  let Q := P.restrict J
  let l := X.sample J.l
  let r := X.sample J.r
  let d := max 0 Q.err/4
  decide (i < B.T.n) && B.inside i l && B.inside i r &&
    Exact.le (B.target l+d) Q.values.l && Exact.le (B.target r+d) Q.values.r

/-- Bring a spline knot into unit coordinates, clipping to the input interval. -/
def atKnot (i : ℕ) :=
  min 1 (max 0 ((Exact.natural i-B.index X.l)/(B.index X.r-B.index X.l)))

def pieces (i : ℕ) (u : Exact) : ℕ → Bool
  | 0 => B.portion X P i ⟨u,1⟩
  | k+1 =>
    let w := B.atKnot X (i+1)
    B.portion X P i ⟨u,w⟩ && pieces (i+1) w k

def compare :=
  let i := B.T.slot X.l
  let k := B.T.slot X.r
  B.pieces X P i 0 (k-i)

noncomputable section
variable {B X P} {v : ℝ}

lemma in_piece {i x} (h : B.inside i x) :
    B.T.spline.index x.real ∈ Icc (i:ℝ) (i+1) := by
  simpa [inside,index,Spline.index,Table.spline] using h

lemma Sound.real_target (b : B.Sound) (x) :
    (B.target x).real =
      B.p.c.real * B.p.t.real * (B.T.spline.val x.real+B.δ.real) := by
  simp [target,b.table.toValid.atValue]

lemma Sound.portion (b : B.Sound) {i : ℕ} {J : Edge}
    (hc : B.portion X P i J) (hv : v ∈ Icc J.l.real J.r.real) :
    B.p.c.real*B.p.t.real*(B.T.spline.val (X.eval v)+B.δ.real) ≤ P.eval v := by
  simp only [Book.portion,Bool.and_eq_true,decide_eq_true_eq,Exact.le_iff,Exact.real_add,
    Exact.real_max,Exact.real_div,Exact.real_lit,b.real_target] at hc
  obtain ⟨⟨⟨⟨hi,hl⟩,hr⟩,a⟩,c⟩ := hc
  obtain ⟨t,ht,rfl⟩ := exists_blend hv
  change _ * (B.T.spline.val (X.eval (J.eval t))+_) ≤ P.eval (J.eval t)
  have hh := B.T.spline.on_interval hi (in_piece hl) (in_piece hr) ht
  rw [← X.eval_restrict,Edge.eval,Edge.restrict,hh,← P.eval_restrict]
  have hp := mul_le_mul_of_nonneg_left (le_max_right 0 (P.restrict J).err.real) (weight_pos ht)
  have he := mul_le_mul_of_nonneg_right (weight_le t)
    (le_max_left 0 (P.restrict J).err.real)
  have hk := blend_le ht a c
  unfold Curve.eval Edge.eval
  simp only [blend,Nat.cast_zero,Nat.cast_ofNat] at hk ⊢
  linarith only [hk,hp,he]

lemma Sound.pieces (b : B.Sound) {i k u} (h : B.pieces X P i u k)
    (hv : v ∈ Icc u.real 1) :
    B.p.c.real*B.p.t.real*(B.T.spline.val (X.eval v)+B.δ.real) ≤ P.eval v := by
  induction k generalizing i u with
  | zero =>
    rw [Book.pieces] at h
    exact b.portion h ⟨hv.1,by simpa using hv.2⟩
  | succ k ih =>
    simp only [Book.pieces,Bool.and_eq_true] at h
    rcases le_total v (B.atKnot X (i+1)).real with a|a
    · exact b.portion h.1 ⟨hv.1,a⟩
    exact ih h.2 ⟨a,hv.2⟩

theorem Sound.compare (b : B.Sound) (h : B.compare X P) (hv : v ∈ Icc (0:ℝ) 1) :
    B.p.c.real*B.p.t.real*(B.T.spline.val (X.eval v)+B.δ.real) ≤ P.eval v :=
  b.pieces h ⟨by simpa using hv.1,hv.2⟩

end
end Row.Book
end Shannon

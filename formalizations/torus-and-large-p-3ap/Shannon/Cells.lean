module

public import Shannon.Levels

@[expose] public section

/-! # Checking the outer limits of a divided column -/

namespace Shannon.Row
open Set Filter Topology Alphabet Shannon.Tree

structure Cell where
  l : Edge
  r : Edge
  T : Tracks

namespace Cell
variable (K : Cell) (R : Ramp) (p : Params)

def low := R.lo+K.l
def high := R.lo+K.r
def outer :=
  let C := K.T.canvas
  let z := (K.low R).tile (K.high R)
  let y := (R.after p K.l).tile (R.after p K.r)
  (0:Edge).le K.l && K.l.le K.r && K.r.le R.W &&
    C.r.le z && z.le C.r && C.last.le y && y.le C.last

def inner :=
  let C := K.T.canvas
  (0:Face).le C.τ && C.τ.le (Face.const (3*p.D)) && Exact.lt p.C 2 &&
  (R.levels p K.l K.r).below (C.h-C.τ) && R.span p K.l K.r (C.h₀-C.τ) &&
  C.h₀.lt 2 && (!C.shared || (C.l₁.le 0 && (0:Face).le C.l₁))

def verify (A : Register) (paired : Bool) :=
  K.outer R A.p && K.inner R A.p && K.T.verify A paired

noncomputable section
variable {K R p} {v u : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Ioo (0:ℝ) 1) (hr : K.l.eval v < K.r.eval v)
    (hp : p.Proper)

lemma position (h : K.outer R p) (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    K.T.canvas.r.eval v u = ((K.low R).tile (K.high R)).eval v u := by
  simp only [outer,Bool.and_eq_true] at h
  exact le_antisymm (Face.mono hv hu h.1.1.1.2) (Face.mono hv hu h.1.1.2)

include hv hu hr

lemma locate (h : K.outer R p) :
    let w := (K.l.tile K.r).eval v u
    let S := R.atRow v
    w ∈ Ioo 0 S.W ∧ K.T.canvas.r.eval v u = S.a+1+w ∧
      K.T.canvas.last.eval v u = S.last hp.law w := by
  have hk := Ioo_subset_Icc_self hu
  rw [position h hv hk]
  simp only [outer,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,_⟩,hb⟩,_⟩,_⟩,he⟩,hf⟩ := h
  have hs := le_antisymm (Face.mono hv hk he) (Face.mono hv hk hf)
  have hi := blend_open hu hr
  have hj := Edge.mono hv ha
  simp at hj
  refine ⟨⟨by simpa using hj.trans_lt hi.1,
    by simpa [Ramp.atRow] using hi.2.trans_le (Edge.mono hv hb)⟩,?_,?_⟩
  · simp [low,high,Ramp.lo,Ramp.atRow,blend]
    ring
  rw [hs]
  simp [Ramp.after,Ramp.atRow,Shape.last,Params.eval_length _ hp,Law.L,Law.b,Law.A,blend]
  ring

lemma board (d : (R.atRow v).Fits hp.law) (h : K.outer R p) (g : K.inner R p) :
    let w := (K.l.tile K.r).eval v u
    let S := R.atRow v
    let m := R.m.real
    (K.T.canvas.board v u).Fits hp.law (S.V hp.law m w) (S.ask hp.law m w) ∧
      ContinuousAt (S.ask hp.law m) w := by
  have hk := Ioo_subset_Icc_self hu
  have hw := (locate hv hu hr hp h).1
  simp only [inner,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Exact.lt_iff] at g
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,i⟩,j⟩ := g
  have ha := Face.mono hv hk a
  have hb := Face.mono hv hk b
  have he := Levels.lower hv hk e
  have hf := Ramp.cover hp hv hu hr f
  have hi := Face.strict hv hk i
  have hc : hp.law.C < 2 := by simpa [Law.C,Params.Proper.law] using c
  have hc' : hp.law.E < 3/4 := by unfold Law.C at hc; linarith
  simp only [Face.eval_const,Face.eval_sub,Face.eval_lit,Exact.real_mul,Exact.real_lit,
    Nat.cast_zero,Nat.cast_ofNat,Ramp.level_eq _ _ _ hp] at ha hb he hi hf
  refine ⟨⟨⟨ha,hb⟩,?_,?_,?_,hi,?_,?_,?_⟩,hf.2⟩
  · simp only [Canvas.board]; linarith
  · unfold height; exact sub_le_iff_le_add.mp he
  · unfold height; exact le_sub_iff_add_le.mp hf.1
  · linarith only [ha,hc,hi,hf.1]
  · exact (min_le_left _ _).trans_lt ((hp.law.L_mono (add_le_add le_rfl hw.2.le)).trans_lt d.start)
  intro ht
  change K.T.canvas.shared = true at ht
  have hh := j.resolve_left (by rw [ht]; decide)
  exact le_antisymm (by simpa [Canvas.board] using Face.mono hv hk hh.1)
    (by simpa [Canvas.board] using Face.mono hv hk hh.2)

variable [regime : Policy] {A : Register} (D : Stage A)

theorem payable {paired : Bool} (mode : paired = false → regime.split)
    (d : (R.atRow v).Fits D.law) (h : K.verify R A paired) :
    D.Payable d R.m.real (((K.low R).tile (K.high R)).eval v u)
      (D.a/(2*A.p.c.real)*(K.T.run A paired).due v u D.s) := by
  simp only [verify,Bool.and_eq_true] at h
  have hk := Ioo_subset_Icc_self hu
  obtain ⟨ha,hb⟩ := board hv hu hr D.ok.params d h.1.1 h.1.2
  obtain ⟨hw,hy,hz⟩ := locate hv hu hr D.ok.params h.1.1
  have ht := K.T.earn D mode hv hk ha h.2
  rw [hz,hy] at ht
  rw [← position h.1.1 hv hk,hy]
  let S := R.atRow v
  let w := (K.l.tile K.r).eval v u
  have hh : S.a+1+w-(d.frame R.m.real).a-1=w := by change S.a+1+w-S.a-1=w; ring
  have hc : S.a+1+w ∈ Ioo (d.frame R.m.real).a ((d.frame R.m.real).a+(d.frame R.m.real).J) := by
    change S.a+1+w ∈ Ioo S.a (S.a+S.J)
    change w ∈ Ioo 0 S.W at hw
    constructor <;> linarith [hw.1,hw.2,show 1+S.W ≤ S.J from d.division]
  have hf := Frame.divided (H := D.H) (F := D.F) D.V (d.good R.m.real) hc (by rw [hh]; exact hw)
    (S.continuous_V D.law R.m.real).continuousAt (by rw [hh]; exact hb)
    (S.continuous_last D.law).continuousAt
  rw [hh] at hf
  exact ⟨_,ht,hf⟩

end
end Cell
end Shannon.Row

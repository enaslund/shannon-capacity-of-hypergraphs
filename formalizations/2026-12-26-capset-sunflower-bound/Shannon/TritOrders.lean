module

public import Shannon.SignedRows
public import Shannon.TritArms

@[expose] public section

/-!
# Signed schedules with a ternary first position

The two ordinary prices and the mark at position one are independent
of the mark at zero. We keep the original schedule for these entries
and a parallel list for the new mark. Each update of the latter uses a
lower estimate for the ternary price on the two preceding arms.
-/

namespace Shannon.Axial.Chains.Trit
open Tensor Target Tangent Schedule

abbrev Gate := ℕ → Price → Price → Price

structure Table where
  states : List State
  marks : List Price

variable (b : Book) (f : Plan) (gate : Gate)

def first (i : ℕ) (a : Arms) := support b i (N 2 * a.h) a.g

def previous (w : Table) (c : Pick) :=
  w.marks[c.back]?.getD (first b f.first.1 (f.job b).origin)

def update (w : Table) (s : State) (code : ℕ) :=
  let c := pick (code/256-1)
  let a := read (f.job b) w.states c
  if 256 ≤ code ∧ Fits f.low.length s.mask a c then
    let v := ratio b (f.index (c.bit+2))
    support b c.line (v * gate (code%256) a.arms.g a.arms.h)
      (previous b f w c + v * (f.job b).center)
  else first b (code%256) s.arms

def step (w : Table) (code : ℕ) : Table :=
  let s := entry b (f.job b) w.states (pick code) (pick (code >>> 20)) 0 (code >>> 68)
  let p := update b f gate w s ((code >>> 40) % 2^28)
  ⟨s :: w.states, p :: w.marks⟩

def run (program : List ℕ) : State :=
  let w := program.foldl (step b f gate) (⟨[],[]⟩ : Table)
  let s := read (f.job b) w.states (pick 0)
  ⟨s.mask, { s.arms with r := previous b f w (pick 0) }⟩

def finish (a : Arms) (l : Last) :=
  let y := ratio b f.y
  let z := ratio b f.z
  let d := Seed.center b f.seed
  let p := support b l.p (y*support b l.x (N 2*a.g) (a.h+N 2*d)) (y*d+a.r)
  let q := support b l.q (N 2*a.t) (N 2*d+support b l.y (y*a.g) a.h)
  support b l.z (z*p) (z*d+q)

def row (program : List ℕ) (l : Last) :=
  let w := run b f gate program
  if w.mask = 2^f.low.length-1 then
    Seed.close b f.seed (finish b f w.arms l * discount b f f.low.length *
      Price.inverse (ref b) 3 * Y b f.y * Y b f.z)
  else N 1

noncomputable section

variable {b f gate} {M : Market}

/-- The reserved argument of the gate is the contact chosen by the
schedule. Its output may use any certified estimate of the ternary price. -/
def Sound (M : Market) (b : Book) (gate : Gate) :=
  ∀ i a c x y, M.Valid b a x → M.Valid b c y → M.Valid b (gate i a c) (K M.V x x y)

variable (D : Source b f M)

def Mark (J : Finset ℕ) (a : Price) :=
  ∃ r, Schedule.Trit.Arm D.input.base D.input.weight M.V J (some 0) 1 r ∧ M.Valid b a r

private lemma start_ok {s : State} (h : D.input.Correct s) (i : ℕ) :
    Mark D (lowSet f.low.length s.mask) (first b i s.arms) := by
  obtain ⟨g,hg,vg⟩ := h.g
  obtain ⟨a,ha,va⟩ := h.h
  have price := ((M.two b).mul va).support vg i
  rw [ordered_value _ _ _ vg.pos] at price
  exact ⟨_,Schedule.Trit.start (fresh (by decide : 0 < 2) _ _) ha hg,price⟩

structure Correct (w : Table) : Prop where
  ordinary : ∀ s ∈ w.states, D.input.Correct s
  marked : ∀ c, Mark D (lowSet f.low.length (read (f.job b) w.states c).mask)
    (previous b f w c)

private lemma update_ok (good : Sound M b gate) {w : Table} (hw : Correct D w)
    {s : State} (hs : D.input.Correct s) (code : ℕ) :
    Mark D (lowSet f.low.length s.mask) (update b f gate w s code) := by
  unfold update
  dsimp only
  split
  next hc =>
    let c := pick (code/256-1)
    have h := D.starts.read_ok hw.ordinary c
    obtain ⟨hn,eq⟩ := hc.2.correct
    rw [eq]
    obtain ⟨g,hg,vg⟩ := h.g
    obtain ⟨a,ha,va⟩ := h.h
    obtain ⟨r,hr,vr⟩ := hw.marked c
    have k := Schedule.Trit.ternary_step (fresh (by decide : 0 < 2) _ _) hg ha
    have v := D.input.factor (c.bit+2)
    have z := Schedule.Trit.center (B := D.input.base) (v := D.input.weight) (V := M.V)
      (z := 0) rfl D.center.pos
    have price := (v.mul (good (code%256) _ _ _ _ vg va)).support
      (vr.add (v.mul D.center)) c.line
    rw [ordered_value _ _ _ (vr.add (v.mul D.center)).pos, add_comm r] at price
    exact ⟨_,Schedule.Trit.next (by omega) hn v.pos k hr (z _ _),price⟩
  next => exact start_ok D hs _

private lemma execute (good : Sound M b gate) (program : List ℕ) :
    Correct D (program.foldl (step b f gate) ⟨[],[]⟩) := by
  have go (w : Table) (hw : Correct D w) : Correct D (program.foldl (step b f gate) w) := by
    induction program generalizing w with
    | nil => exact hw
    | cons n p ih =>
      have s := D.starts.entry_ok hw.ordinary (pick n) (pick (n >>> 20)) 0 (n >>> 68)
      apply ih
      constructor
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact s
        · exact hw.ordinary _ ht
      · rintro ⟨_|k,u,i⟩
        · exact update_ok D good hw s _
        · exact hw.marked ⟨k,u,i⟩
  apply go
  exact ⟨by simp,fun _ => start_ok D D.starts.first_ok _⟩

private lemma last_pair {J : Finset ℕ} {a : Arms} {m : Price}
    (h : D.input.Good J a) (hm : Mark D J m) (hx : 0 ∉ J) (hy : 1 ∉ J) (l : Last) :
    M.Valid b (finish b f {a with r := m} l) (Binary.s M.V (M.t f.z).v *
      ((capacity C3 * ∏ j ∈ insert 1 J, Binary.s M.V (D.input.weight j)) *
        A M.V D.z D.u D.w)) := by
  obtain ⟨r,hr,vr⟩ := hm
  obtain ⟨g,hg,vg⟩ := h.g
  obtain ⟨a,ha,va⟩ := h.h
  obtain ⟨t,ht,vt⟩ := h.t
  obtain ⟨u,hu,vu⟩ := h.g.append (by decide) h.h hy l.y
  have hs := Schedule.Trit.start_sum hx hg ha (D.input.center_arm J)
  have hp := Schedule.Trit.paired_price (Source.positive M f) D.base_pos 0 rfl hx hy hr hs ht hu
  have x := M.two b
  have y := M.vratio b f.y
  have z := M.vratio b f.z
  have vs := (x.mul vg).support (va.add (x.mul D.center)) l.x
  rw [ordered_value _ _ _ (va.add (x.mul D.center)).pos, add_comm a] at vs
  have p := (y.mul vs).support ((y.mul D.center).add vr) l.p
  have q := (x.mul vt).support ((x.mul D.center).add vu) l.q
  rw [ordered_value _ _ _ ((y.mul D.center).add vr).pos] at p
  rw [ordered_value _ _ _ ((x.mul D.center).add vu).pos] at q
  apply ((z.mul p).support ((z.mul D.center).add q) l.z).mono
  exact (Source.retain D.center.pos q.pos p.pos z.pos).trans (mul_le_mul_of_nonneg_left hp
    (by rw [(M.t f.z).bill]; exact (one_div_pos.mpr (M.t f.z).yp).le))

private theorem finish_valid (good : Sound M b gate) (program : List ℕ) (l : Last)
    (he : (run b f gate program).mask = 2^f.low.length-1) :
    M.Valid b (finish b f (run b f gate program).arms l)
      (Binary.s M.V (M.t f.z).v *
        ((capacity C3 * (Binary.s M.V (M.t f.y).v *
          Source.costLow M f f.low.length)) * A M.V D.z D.u D.w)) := by
  let w := program.foldl (step b f gate) (⟨[],[]⟩ : Table)
  let s := read (f.job b) w.states (pick 0)
  have hw := execute D good program
  have h : D.input.Good (lowSet f.low.length s.mask) s.arms := D.starts.read_ok hw.ordinary _
  have hm : Mark D (lowSet f.low.length s.mask) (previous b f w (pick 0)) := hw.marked _
  have hx := fresh (by decide : 0 < 2) f.low.length s.mask
  have hy := fresh (by decide : 1 < 2) f.low.length s.mask
  have p := last_pair D h hm hx hy l
  change s.mask = _ at he
  rw [Finset.prod_insert hy,he,full,Finset.prod_image
    (by intro i _ j _ e; exact Nat.add_right_cancel e)] at p
  exact p

theorem valid (b : Book) (f : Plan) (gate : Gate) (M : Market)
    (good : ∀ i a c x y, M.Valid b a x → M.Valid b c y →
      M.Valid b (gate i a c) (K M.V x x y)) (program : List ℕ) (l : Last) :
    M.Valid b (row b f gate program l) 1 := by
  simp only [row]
  split
  next he =>
    obtain ⟨z,u,v,hz,hu,hv,h⟩ := Seed.valid b M f.seed
    let D : Source b f M := ⟨z,u,v,hz,hu,hv⟩
    have w := finish_valid D (gate := gate) good program l he
    simp only [Contact.bill] at w
    have hx := (M.gamma b).pos
    have hy := (M.t f.y).yp
    have hz := (M.t f.z).yp
    have hc := Source.cost_pos M f f.low.length
    have g := w.mul (Source.cost_valid M b f f.low.length)
    apply h
    apply (((g.mul (M.gammaInv b)).mul (M.y b f.y)).mul (M.y b f.z)).mono
    change _ ≤ A M.V D.z D.u D.w
    exact le_of_eq (by field_simp)
  next => exact M.one b

end
end Shannon.Axial.Chains.Trit

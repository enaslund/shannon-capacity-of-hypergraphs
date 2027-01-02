module

public import Shannon.ArcPrice

@[expose] public section

/-!
# Auxiliary planes with reserves

The first and right letters form a plane. Near its upper edge the
left subtree is reserved for another test. Taking D = 0 simply
disables this reservation.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

structure Reserve where
  p : Shape
  B : ℝ
  D : ℝ
  α : ℝ
  κ : ℝ
  bp : 0 ≤ B
  dp : 0 ≤ D
  ds : 3*D < 2
  ap : 0 ≤ α
  kp : 0 ≤ κ

namespace Reserve
variable (e : Reserve) (H : Family) (x q : ℝ)

def Y := 2/3+e.D+e.B*x
def fee := e.α/e.D*(e.Y x-q)-e.α+e.κ*x
def needed := {X : Tree | 3*e.D < e.Y x-q ∨ X ∈ room H (e.fee x q)}
def eligible (a b : ℝ) : Set Tree :=
  {X | ∃ t ∈ Ioo a b, head X = angle t ∧ head (branch true X) ∈ e.p.slice t}

def plane : Set Tree :=
  {X | ∃ t ∈ Ioo (e.p.start (e.Y x)) (min (e.Y x) e.p.top), head X = angle t ∧
    head (branch true X) ∈ e.p.slice t ∧ branch false X ∈ e.needed H x t}

def tests : Family := fun u => {X | ∃ x ≤ u, X ∈ e.plane H x}

lemma grows : Monotone (e.tests H) := by
  rintro x y h X ⟨z,hz,hk⟩
  exact ⟨z,hz.trans h,hk⟩

variable {e H x q}
lemma fee_sum {y z r s} (h : x+y+z ≤ 0) (hu : q+r+s = 2) :
    e.fee x q+e.fee y r+e.fee z s ≤ 0 := by
  have ha := mul_nonpos_of_nonneg_of_nonpos e.bp h
  have hb := mul_nonpos_of_nonneg_of_nonpos e.kp h
  have hc : (e.Y x-q)+(e.Y y-r)+(e.Y z-s) ≤ 3*e.D := by
    unfold Y
    linarith
  have hd := mul_le_mul_of_nonneg_left hc (div_nonneg e.ap e.dp)
  have he : e.α/e.D*e.D ≤ e.α := by
    rcases e.dp.eq_or_lt with h|h
    · simpa [← h] using e.ap
    exact (div_mul_cancel₀ _ h.ne').le
  unfold fee
  linarith

lemma safe (e : Reserve) (hh : Safe H) : Safe (e.tests H) := by
  rintro _ _ _ X Y Z ⟨x,hx,q,hq,a,b,c⟩ ⟨y,hy,r,hr,d,i,f⟩ ⟨z,hz,s,hs,g,j,k⟩ hl he
  have h := (add_le_add (add_le_add hx hy) hz).trans hl
  have eq : angle (q+r+s) = 0 := by
    rw [map_add,map_add,← a,← d,← g,←map_add,←map_add,he,map_zero]
  by_cases hn : q+r+s < 2
  · obtain ⟨l,hl,h₁,h₁'⟩ := e.p.digit hq b
    obtain ⟨m,hm,h₂,h₂'⟩ := e.p.digit hr i
    obtain ⟨n,hk,h₃,h₃'⟩ := e.p.digit hs j
    apply hl.zero_of_lt hm hk (by rwa [h₁,h₂,h₃])
    rw [h₁',h₂',h₃',← a,← d,← g]
    exact congrArg ((head).prod (head.comp (branch true))) he |>.trans (map_zero _)
  have hu : q+r+s = 2 := by
    apply angle_wrap (by linarith) _ eq
    have ha := mul_nonpos_of_nonneg_of_nonpos e.bp h
    have b₁ := (lt_min_iff.mp hq.2).1
    have b₂ := (lt_min_iff.mp hr.2).1
    have b₃ := (lt_min_iff.mp hs.2).1
    unfold Reserve.Y at *
    linarith [e.ds]
  have act {u v w t m n : ℝ} {T : Tree}
      (a : T ∈ e.needed H u t) (b : m < e.Y v) (c : n < e.Y w)
      (h : u+v+w ≤ 0) (he : t+m+n=2) : T ∈ room H (e.fee u t) := by
    apply Or.resolve_left a
    have hd := mul_nonpos_of_nonneg_of_nonpos e.bp h
    unfold Reserve.Y at *
    linarith
  apply safe_room hh (act c (lt_min_iff.mp hr.2).1 (lt_min_iff.mp hs.2).1 h hu)
    (act f (lt_min_iff.mp hq.2).1 (lt_min_iff.mp hs.2).1 (by linarith) (by linarith))
    (act k (lt_min_iff.mp hq.2).1 (lt_min_iff.mp hr.2).1 (by linarith) (by linarith))
    (fee_sum h hu)
  rw [← map_add,← map_add,he,map_zero]

variable (e H)

lemma joint_open :
    IsOpen {w : (ℝ × ℝ) × Tree | w.2 ∈ e.needed H w.1.1 w.1.2} := by
  have hc : Continuous (fun w : (ℝ × ℝ) × Tree => e.Y w.1.1-w.1.2) := by unfold Y; fun_prop
  have hd : Continuous (fun w : (ℝ × ℝ) × Tree => (e.fee w.1.1 w.1.2,w.2)) := by
    unfold fee Y; fun_prop
  exact (isOpen_lt continuous_const hc).union (isOpen_interior.preimage hd)

lemma open_needed (x q) : IsOpen (e.needed H x q) :=
  (e.joint_open H).preimage
    (show Continuous (fun X : Tree => ((x,q),X)) by fun_prop)

lemma plane_open : IsOpen {w : ℝ × Tree | w.2 ∈ e.plane H w.1} := by
  let U := {t : ℝ × ℝ × Fork |
    t.2.1 ∈ Ioo (e.p.start (e.Y t.1)) (min (e.Y t.1) e.p.top) ∧
    head t.2.2.2 ∈ e.p.slice t.2.1 ∧ t.2.2.1 ∈ e.needed H t.1 t.2.1}
  have ho : IsOpen U := by
    have ha : Continuous (fun t : ℝ × ℝ × Fork => e.p.start (e.Y t.1)) := by
      unfold Shape.start Y; fun_prop
    have hb : Continuous (fun t : ℝ × ℝ × Fork => min (e.Y t.1) e.p.top) := by
      unfold Y; fun_prop
    exact ((isOpen_lt ha continuous_snd.fst).inter (isOpen_lt continuous_snd.fst hb)).inter
      ((e.p.slice_open.preimage (continuous_snd.fst.prodMk
        (head_cont.comp continuous_snd.snd.snd))).inter ((e.joint_open H).preimage
          (show Continuous (fun t : ℝ × ℝ × Fork => ((t.1,t.2.1),t.2.2.1)) by fun_prop)))
  have h := ((IsOpenMap.id (X := ℝ)).prodMap
    (angle_open.prodMap (IsOpenMap.id (X := Fork)))) U ho
  convert h.preimage (continuous_fst.prodMk (unpack_cont.comp continuous_snd)) using 1
  ext ⟨u,X⟩
  constructor
  · rintro ⟨t,ht,he,hh⟩
    exact ⟨(u,t,branch false X,branch true X),⟨ht,hh⟩,Prod.ext rfl (Prod.ext he.symm rfl)⟩
  · rintro ⟨⟨v,t,A,Z⟩,hv,h⟩
    obtain ⟨rfl,he⟩ : v = u ∧ (angle t,A,Z) = unpack X := Prod.mk.inj h
    obtain ⟨headEq,rfl,rfl⟩ : angle t = head X ∧ A = branch false X ∧ Z = branch true X := by
      simpa only [unpack,Prod.mk.injEq] using he
    exact ⟨t,hv.1,headEq.symm,hv.2⟩

lemma sub_room (x) : e.plane H x ⊆ room (e.tests H) x := by
  apply preimage_mono (f := Prod.mk x) (interior_maximal _ (e.plane_open H))
  exact fun w hw => ⟨w.1,le_rfl,hw⟩

lemma compare {u} {E : Set Tree} (h : E ⊆ e.eligible (e.p.start u) (min u e.p.top)) :
    ∀ X Y Z, inside E X Y Z → 2*rep (e.p.start u) (head Y) ≤
      rep (e.p.start u) (head X) + rep (e.p.start u) (head Z) ∧
      (rep (e.p.start u) (head X)=rep (e.p.start u) (head Y) → head X=head Y) := by
  rintro X Y Z ⟨hx,hy,hz,he⟩
  have get {X : Tree} (a : X ∈ E) :
      ∃ d, e.p.Wide u d ∧ rep (e.p.start u) (head X) = d.q ∧
        e.p.point d = (head X,head (branch true X)) := by
    obtain ⟨t,ht,he,hr⟩ := h a
    obtain ⟨d,hd,hq,hp⟩ := e.p.digit ht hr
    have hu : t < e.p.start u+2 := hq ▸ hd.bounds.2.1
    exact ⟨d,hd,by rw [he,rep_angle ⟨ht.1,hu⟩,hq],by rwa [he]⟩
  obtain ⟨i,hi,h₁,h₁'⟩ := get hx
  obtain ⟨j,hj,h₂,h₂'⟩ := get hy
  obtain ⟨k,hk,h₃,h₃'⟩ := get hz
  refine ⟨?_,fun e => by simpa only [angle_rep] using congrArg angle e⟩
  rw [h₁,h₂,h₃]
  apply hi.first hj hk
  rw [h₁',h₂',h₃']
  exact congrArg (head.prod (head.comp (branch true))) he

end Reserve
end
end Shannon.Row

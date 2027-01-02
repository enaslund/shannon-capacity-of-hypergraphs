module

public import Shannon.Divided

@[expose] public section

/-!
# An earlier middle within a column

When the second measurement has negative second difference, reduction
modulo four puts the endpoints on opposite lifts. Only three short
ranges then need a common zero-sum test. This includes the version
that uses a separate auxiliary test in place of a continuation.
-/

namespace Shannon.Row
noncomputable section
open Shannon.Tree Set

structure Rule where
  l₀ : ℝ
  l₁ : ℝ
  u : ℝ
  d₀ : ℝ
  d₁ : ℝ
  slope : ℝ
  left : ℝ → Tree → Tree
  right : ℝ → Tree → Tree
  mid : ℝ → Tree → Tree
  cancel : ∀ a b c X Y Z, a+b = twice c → X+Y = Z+Z →
    left a X + right b Y + mid c Z = 0

namespace Rule
variable (R : Rule)

def lower (j : ℝ) := if j=0 then R.l₀ else R.l₁
def M₀ (z : ℝ) := R.d₀ + R.slope*z
def M₁ (z : ℝ) := R.d₁ + R.slope*z
def M (z : ℝ) := -(R.d₀+R.d₁)-R.slope*twice z

structure Requires (F : Family) (j z : ℝ) (X : Tree) : Prop where
  lo : R.lower j < z
  hi : twice z < R.u
  atZero : j=0 → z+R.l₁ < R.u → R.left z X ∈ F (R.M₀ z)
  atOne : j=1 → z+R.l₀ < R.u → R.right z X ∈ F (R.M₁ z)
  atMid : R.l₀+R.l₁ < twice z → R.mid z X ∈ F (R.M z)

variable {R} {F : Family} {a b c i : ℝ} {X Y Z : Tree}

lemma forbid (hf : Safe F) (ha : R.Requires F 0 a X)
    (hb : R.Requires F 1 b Y) (hc : R.Requires F i c Z)
    (hm : a+b = twice c) (he : X+Y=Z+Z) : False := by
  have hl : R.l₀ < a := by simpa [lower] using ha.lo
  have hr : R.l₁ < b := by simpa [lower] using hb.lo
  refine hf (ha.atZero rfl (by linarith [hc.hi])) (hb.atOne rfl (by linarith [hc.hi]))
    (hc.atMid (by linarith)) ?_ (R.cancel _ _ _ _ _ _ hm he)
  unfold M₀ M₁ M
  rw [←hm]
  exact (by ring : R.d₀ + R.slope*a + (R.d₁ + R.slope*b)
    + (-(R.d₀+R.d₁)-R.slope*(a+b)) = 0).le

end Rule

namespace Law
variable (p : Law)

/-- A signed continuation on the third coordinate. -/
def signed (r τ l₀ l₁ u d₀ d₁ m : ℝ) : Rule where
  l₀ := l₀
  l₁ := l₁
  u := u
  d₀ := d₀
  d₁ := d₁
  slope := m
  left z X := p.resume r (p.Q r τ z) X
  right z X := p.resume (r-2) (p.Q r τ z - p.Δ) X
  mid z X := p.resume (flip r) (p.R r τ z) ((-2:ℤ) • X)
  cancel a b c X Y Z hc he := by
    have hq : p.k*r+p.Q r τ a + (p.k*(r-2)+(p.Q r τ b-p.Δ))
        + (p.k*flip r+p.R r τ c) = 0 := by
      unfold R Q flip
      unfold twice at hc
      linear_combination hc/2
    have hu : X+Y+(-2:ℤ) • Z = 0 := by rw [he,neg_smul,two_zsmul,add_neg_cancel]
    simp only [resume_eq]
    rw [show ∀ r s t : Tree, branch true X+r+(branch true Y+s)+
      (branch true ((-2:ℤ) • Z)+t) =
      (branch true X+branch true Y+branch true ((-2:ℤ) • Z))+(r+s+t)
      from fun _ _ _ => by abel,
      ← map_add,← map_add,hu,← map_add,← map_add,hq,map_zero,map_zero,add_zero]

/-- Use the attached group instead, leaving the primary continuation
available for the other two demands. -/
def shared (l u a b m : ℝ) : Rule where
  l₀ := l
  l₁ := 0
  u := u
  d₀ := a
  d₁ := b
  slope := m
  left _ X := -branch false X
  right _ X := -branch false X
  mid _ X := (2:ℕ) • branch false X
  cancel _ _ _ X Y Z _ he := by
    rw [←neg_add,←map_add,he,map_add,two_smul,neg_add_cancel]

variable {p} {r τ a b c i j k : ℝ} {X Y Z : Tree}

omit p in
lemma indices (ai : i=0 ∨ i=1) (bj : j=0 ∨ j=1) (ck : k=0 ∨ k=1)
    (aa : 0 < a) (bb : 0 < b) (cc : c < 2) (hlt : a+b < 2*c)
    (h : angle (a/2+i+(b/2+j)) = angle (c/2+k+(c/2+k))) :
    a+b=twice c ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) := by
  obtain ⟨l,hl⟩ := angle_zero (x := a/2+i+(b/2+j)-
    (c/2+k+(c/2+k))) (by rw [map_sub,h,sub_self])
  have hd : 2*c-a-b = 2*(i+j-2*k-2*l) := by linarith
  have hb' : c*2-a-b < 4 := by linarith
  have e (n : ℤ) (h : i+j-2*k-2*l = (n:ℝ)) : n = 1 := by
    have hn : (0:ℝ)<n := by linarith
    have hn' : (n:ℝ)<2 := by linarith
    have : (0:ℤ)<n := by exact_mod_cast hn
    have : n<2 := by exact_mod_cast hn'
    omega
  have conv (x : ℝ) (h : x=0 ∨ x=1) : ∃ u : ℤ, (u=0 ∨ u=1) ∧ x=u := by
    rcases h with rfl|rfl
    · exact ⟨0,.inl rfl,(Int.cast_zero).symm⟩
    · exact ⟨1,.inr rfl,(Int.cast_one).symm⟩
  obtain ⟨i,hi,rfl⟩ := conv _ ai
  obtain ⟨j,hj,rfl⟩ := conv _ bj
  obtain ⟨k,_,rfl⟩ := conv _ ck
  have h' := e (i+j-2*k-2*l) (by push_cast; rfl)
  have hn : (i:ℝ)+j-2*k-2*l = 1 := by exact_mod_cast h'
  exact ⟨by unfold twice; linarith,by
    exact_mod_cast (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega)⟩

lemma different (ha : p.shows r τ i a X)
    (hb : p.shows r τ j b Y) (hc : p.shows r τ k c Z)
    (ai : i=0 ∨ i=1) (bj : j=0 ∨ j=1) (ck : k=0 ∨ k=1)
    (aa : 0 < a) (bb : 0 < b) (cc : c < 2)
    (he : X+Y=Z+Z) (hlt : a+b < 2*c) :
    a+b=twice c ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) := by
  have hm : p.move r X+p.move r Y=p.move r Z+p.move r Z := by
    unfold move
    rw [add_add_add_comm,he,add_add_add_comm]
  have h := congrArg head hm
  rw [map_add,map_add,ha,hb,hc,←map_add,←map_add] at h
  apply indices ai bj ck aa bb cc hlt
  unfold Q at h
  rw [show a/2+i+(b/2+j) = (p.E-13/12+p.B*r-2*p.D+(a-τ)/2+i+
      (p.E-13/12+p.B*r-2*p.D+(b-τ)/2+j))-2*(p.E-13/12+p.B*r-2*p.D-τ/2) by ring,
      show c/2+k+(c/2+k) = (p.E-13/12+p.B*r-2*p.D+(c-τ)/2+k+
      (p.E-13/12+p.B*r-2*p.D+(c-τ)/2+k))-2*(p.E-13/12+p.B*r-2*p.D-τ/2) by ring,
      map_sub,map_sub,h]

def zRead (p : Law) (r τ : ℝ) (s : UnitAddCircle) : ℝ :=
  rep 0 ((2:ℕ) • (s + angle (p.lam*r) - angle (p.Q r τ 0)))

@[fun_prop] lemma read_meas (p : Law) (r τ) : Measurable (p.zRead r τ) := by
  unfold zRead
  fun_prop

lemma shows.read (ha : p.shows r τ i a X) (hi : i=0 ∨ i=1)
    (h : a ∈ Ioo 0 2) : p.zRead r τ (head X) = a := by
  unfold shows move at ha
  rw [map_add,shear_head] at ha
  unfold zRead
  rw [ha,←map_sub,←map_nsmul,nsmul_eq_mul]
  push_cast
  have he : 2*(p.Q r τ a+i-p.Q r τ 0) = a+2*i := by unfold Q; ring
  rw [he,map_add,show angle (2*i)=0 by
    rcases hi with rfl|rfl <;> simp [angle_two],add_zero]
  exact rep_angle (by simpa using h)

lemma shows.double (ha : p.shows r τ i a X) (hb : p.shows r τ j a Y)
    (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) :
    (2:ℕ) • head X = (2:ℕ) • head Y := by
  unfold shows move at ha hb
  rw [map_add,shear_head] at ha hb
  have e (v : ℝ) (hv : v=0 ∨ v=1) : (2:ℕ) • angle v = 0 := by
    rcases hv with rfl|rfl
    · simp
    · rw [←map_nsmul,nsmul_eq_mul]; norm_num [angle_two]
  apply add_right_cancel (b := (2:ℕ) • angle (p.lam*r))
  rw [←smul_add,←smul_add,ha,hb,map_add,map_add,smul_add,smul_add,e _ hi,e _ hj]

def column (p : Law) (W : Rule) (F : Family) (r τ : ℝ) : Set Tree :=
  {X | ∃ i a, (i=0 ∨ i=1) ∧ a ∈ Ioo 0 2 ∧ p.shows r τ i a X ∧ W.Requires F i a X}

theorem compare {W : Rule} {F : Family} (hf : Safe F)
    (h : inside (p.column W F r τ) X Y Z) :
    2*p.zRead r τ (head Y) ≤ p.zRead r τ (head X) + p.zRead r τ (head Z) ∧
    (p.zRead r τ (head X) = p.zRead r τ (head Y) →
      (2:ℕ) • head X = (2:ℕ) • head Y) := by
  obtain ⟨⟨i,a,ai,ha,hx,wx⟩,⟨k,c,ck,hc,hy,wy⟩,⟨j,b,bj,hb,hz,wz⟩,he⟩ := h
  rw [hx.read ai ha,hy.read ck hc,hz.read bj hb]
  constructor
  · by_contra! h
    obtain ⟨h₁,h₂⟩ := different hx hz hy ai bj ck ha.1 hb.1 hc.2 he h
    rcases h₂ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Rule.forbid hf wx wz wy h₁ he
    · exact Rule.forbid hf wz wx wy (by rwa [add_comm]) (by rwa [add_comm])
  · rintro rfl
    exact hx.double hy ai ck

end Law
end
end Shannon.Row

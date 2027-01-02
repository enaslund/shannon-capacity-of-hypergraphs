module

public import Shannon.Locks

@[expose] public section

namespace Shannon.Row
noncomputable section
open Set Filter Topology Shannon.Tree MeasureTheory Alphabet

namespace Rule

structure Regular (W : Rule) : Prop where
  left : Continuous (fun p : ℝ × Tree => W.left p.1 p.2)
  right : Continuous (fun p : ℝ × Tree => W.right p.1 p.2)
  mid : Continuous (fun p : ℝ × Tree => W.mid p.1 p.2)

structure Strict (R : Rule) (F : Family) (j z : ℝ) (X : Tree) : Prop where
  lo : R.lower j < z
  hi : twice z < R.u
  atZero : j=0 → z+R.l₁ ≤ R.u → R.left z X ∈ room F (R.M₀ z)
  atOne : j=1 → z+R.l₀ ≤ R.u → R.right z X ∈ room F (R.M₁ z)
  atMid : R.l₀+R.l₁ ≤ twice z → R.mid z X ∈ room F (R.M z)

lemma Strict.near {R : Rule} (hr : R.Regular) {F : Family} {j z : ℝ} {X : Tree}
    (a : R.Strict F j z X) {ι : Type} {l : Filter ι} {f : ι → ℝ} {g : ι → Tree}
    (hf : Tendsto f l (𝓝 z)) (hg : Tendsto g l (𝓝 X)) :
    ∀ᶠ i in l, R.Requires F j (f i) (g i) := by
  have ht := hf.prodMk_nhds hg
  have hd : Tendsto (fun i => twice (f i)) l (𝓝 (twice z)) :=
    (show Continuous twice by unfold twice; fun_prop).continuousAt.tendsto.comp hf
  have h₀ : ∀ᶠ i in l, j=0 → f i+R.l₁ < R.u → R.left (f i) (g i) ∈ F (R.M₀ (f i)) := by
    by_cases h : j=0 ∧ z+R.l₁ ≤ R.u
    · exact (room_near (a.atZero h.1 h.2)
        ((show Continuous R.M₀ by unfold M₀; fun_prop).continuousAt.tendsto.comp hf)
        (hr.left.continuousAt.tendsto.comp ht)).mono fun _ e _ _ => e
    by_cases b : j=0
    · exact ((hf.add_const _).eventually (lt_mem_nhds (lt_of_not_ge fun k => h ⟨b,k⟩))).mono
        fun _ e _ k => (e.not_gt k).elim
    exact Eventually.of_forall fun _ e => (b e).elim
  have h₁ : ∀ᶠ i in l, j=1 → f i+R.l₀ < R.u → R.right (f i) (g i) ∈ F (R.M₁ (f i)) := by
    by_cases h : j=1 ∧ z+R.l₀ ≤ R.u
    · exact (room_near (a.atOne h.1 h.2)
        ((show Continuous R.M₁ by unfold M₁; fun_prop).continuousAt.tendsto.comp hf)
        (hr.right.continuousAt.tendsto.comp ht)).mono fun _ e _ _ => e
    by_cases b : j=1
    · exact ((hf.add_const _).eventually (lt_mem_nhds (lt_of_not_ge fun k => h ⟨b,k⟩))).mono
        fun _ e _ k => (e.not_gt k).elim
    exact Eventually.of_forall fun _ e => (b e).elim
  have hm : ∀ᶠ i in l, R.l₀+R.l₁ < twice (f i) → R.mid (f i) (g i) ∈ F (R.M (f i)) := by
    by_cases h : R.l₀+R.l₁ ≤ twice z
    · exact (room_near (a.atMid h)
        ((show Continuous R.M by unfold M twice; fun_prop).continuousAt.tendsto.comp hf)
        (hr.mid.continuousAt.tendsto.comp ht)).mono fun _ e _ => e
    exact (hd.eventually (gt_mem_nhds (lt_of_not_ge h))).mono fun _ e k => (e.not_gt k).elim
  filter_upwards [hf.eventually (lt_mem_nhds a.lo),hd.eventually (gt_mem_nhds a.hi),h₀,h₁,hm]
    with i u v m n r
  exact ⟨u,v,m,n,r⟩

end Rule

namespace Law
variable (p : Law)

lemma signed_regular (r τ a b u i j m) : (p.signed r τ a b u i j m).Regular := by
  constructor <;> simp only [signed,resume_eq,Q,R] <;> fun_prop

lemma shared_regular (a u i j m) : (shared a u i j m).Regular := by
  constructor <;> simp only [shared] <;> fun_prop

def origin (r τ) := p.Q r τ 0 - p.lam*r

def screen (H F : Family) (r v w l : ℝ) :=
  {U | p.lock H F (flip r) (2*v) l (p.move (flip r) ((-2:ℤ) • U)) ∧
    p.lock H F r w (-1) (p.move r U)}

lemma screen_open {H F : Family} {ι : Type} [TopologicalSpace ι] {r v w l : ι → ℝ}
    {X : ι → Tree} (hr : Continuous r) (hv : Continuous v) (hw : Continuous w)
    (hl : Continuous l) (hx : Continuous X) :
    IsOpen {i | X i ∈ p.screen H F (r i) (v i) (w i) (l i)} := by
  refine IsOpen.inter (lock_open ?_ ?_ hl ?_) (lock_open hr hw continuous_const ?_) <;>
    first | fun_prop | (simp only [flip,move]; fun_prop)

lemma shows_at (r τ i z : ℝ) (X : Fork) :
    p.shows r τ i z (put (angle (p.origin r τ+z/2+i)) X.1 X.2) := by
  rw [shows,move,map_add,head_put,shear_head,←map_add]
  apply congrArg angle
  unfold origin Q
  ring

lemma read_at (r τ i t : ℝ) (hi : i=0 ∨ i=1)
    (ht : t ∈ Ioo (p.origin r τ) (p.origin r τ+1)) :
    p.zRead r τ (angle (t+i)) = 2*(t-p.origin r τ) := by
  have hh := (p.shows_at r τ i (2*(t-p.origin r τ)) (0,0)).read hi
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [head_put,show p.origin r τ+2*(t-p.origin r τ)/2=t by ring] at hh
  exact hh

variable {p} {W : Rule} {H F : Family} {r τ j z v w l : ℝ} {X : Fork}

lemma column_near (hw : W.Regular) (hj : j=0 ∨ j=1) (hz : z ∈ Ioo 0 2)
    (a : W.Strict F j z (put (angle (p.origin r τ+z/2+j)) X.1 X.2)) :
    X ∈ atLetter (p.column W F r τ) (p.origin r τ+z/2+j) := by
  let u := p.origin r τ+z/2+j
  let f (w : ℝ × Fork) := 2*(w.1-p.origin r τ-j)
  let g (w : ℝ × Fork) := put (angle w.1) w.2.1 w.2.2
  have hf : Tendsto f (𝓝 (u,X)) (𝓝 z) := by
    have h := (show Continuous f by unfold f; fun_prop).tendsto (u,X)
    rwa [show f (u,X)=z by unfold f u; dsimp; ring] at h
  have hg : Continuous g :=
    join_cont.comp (angle_cont.prodMap (continuous_id (X := Fork)))
  apply atLetter_mem
  filter_upwards [hf.eventually (isOpen_Ioo.eventually_mem hz),a.near hw hf (hg.tendsto (u,X))]
    with y hy h
  refine ⟨j,f y,hj,hy,?_,h⟩
  have he := p.shows_at r τ j (f y) y.2
  rwa [show p.origin r τ+f y/2+j = y.1 by unfold f; ring] at he

def trial (p : Law) (W : Rule) (H F G : Family) (r τ v w l : ℝ) :=
  p.screen H F r v w l ∩ p.column W G r τ

def scope (p : Law) (W : Rule) (H F G : Family) (r τ v w l j z : ℝ) :=
  atLetter (p.trial W H F G r τ v w l) (p.origin r τ+z/2+j)

lemma scope_open (G : Family) : IsOpen (p.scope W H F G r τ v w l j z) :=
  atLetter_open _ _

lemma scope_mem {G : Family} (hw : W.Regular) (hj : j=0 ∨ j=1) (hz : z ∈ Ioo 0 2)
    (a : W.Strict G j z (put (angle (p.origin r τ+z/2+j)) X.1 X.2))
    (b : put (angle (p.origin r τ+z/2+j)) X.1 X.2 ∈ p.screen H F r v w l) :
    X ∈ p.scope W H F G r τ v w l j z := by
  have ho : IsOpen (p.screen H F r v w l) :=
    p.screen_open continuous_const continuous_const continuous_const continuous_const continuous_id
  unfold scope trial atLetter
  rw [interior_inter,ho.interior_eq]
  exact ⟨b,column_near hw hj hz a⟩

variable [regime : Policy] (V : Prices)

def account (p : Law) (W : Rule) (H F G : Family) (r τ v w l : ℝ) :=
  Tree.double V (p.trial W H F G r τ v w l) (p.origin r τ)

lemma account_pay {G : Family} (hg : Safe G) :
    (account V p W H F G r τ v w l).pay 0 2 ≤ 4 * V.val full *
      quote V (p.screen H F r v w l) := by
  have hr : 0 < V.val full := Box.letter.pos V
  apply le_trans (double_price V _ (p.zRead r τ) (p.read_meas r τ) ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (quote_mono V inter_subset_left) (by positivity)
  · rintro x y z ⟨a,b,c,e⟩
    exact compare (W := W) hg ⟨a.2,b.2,c.2,e⟩
  · intro t ht
    exact ⟨by simpa using p.read_at r τ 0 t (.inl rfl) ht,p.read_at r τ 1 t (.inr rfl) ht⟩

lemma account_eq (G : Family) :
    account V p W H F G r τ v w l z = pair.paired V
      (p.scope W H F G r τ v w l 0 z) (p.scope W H F G r τ v w l 1 z) := by
  unfold scope
  rw [add_zero]
  rfl

end Law
end
end Shannon.Row

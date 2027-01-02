module

public import Shannon.Offers

@[expose] public section

/-!
# Restricting the next representative

A price for a shortened interval is needed when its parent is near an
end of its row. The restriction is made on the actual letter. On a
short row the continuation is necessarily an ordinary one.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

variable {ι : Type} {l : Filter ι} {X : Tree} {x y r s : ℝ}

lemma band_near {a b : ℝ} {u : UnitAddCircle} (h : u ∈ band a b)
    {f g : ι → ℝ} {k : ι → UnitAddCircle} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) (hk : Tendsto k l (𝓝 u)) :
    ∀ᶠ i in l, k i ∈ band (f i) (g i) := by
  obtain ⟨t,⟨ha,hb⟩,rfl⟩ := h
  obtain ⟨a',ha',ha''⟩ := exists_between ha
  obtain ⟨b',hb',hb''⟩ := exists_between hb
  filter_upwards [hf.eventually (gt_mem_nhds ha'),hg.eventually (lt_mem_nhds hb''),
    hk.eventually ((band_open a' b').eventually_mem ⟨_,⟨ha'',hb'⟩,rfl⟩)]
      with j u v ⟨q,⟨c,d⟩,e⟩
  exact ⟨q,⟨lt_trans u c,lt_trans d v⟩,e⟩

lemma room_stays {F : Family} (h : X ∈ room F x) {f : ι → ℝ} {g : ι → Tree}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 X)) :
    ∀ᶠ i in l, g i ∈ room F (f i) :=
  (hf.prodMk_nhds hg).eventually (isOpen_interior.eventually_mem h)

namespace Law
variable (p : Law) (H F : Family)

def cut (x v : ℝ) := room F x ∩ head ⁻¹' band (p.b x-v) (p.b x)

lemma cut_open (x v : ℝ) : IsOpen (p.cut F x v) :=
  (room_open _ _).inter ((band_open _ _).preimage head_cont)

variable {p H F} {v : ℝ}
lemma cut_near (h : X ∈ p.cut F x v) {f g : ι → ℝ} {k : ι → Tree}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 v)) (hk : Tendsto k l (𝓝 X)) :
    ∀ᶠ i in l, k i ∈ p.cut F (f i) (g i) := by
  exact (room_stays h.1 hf hk).and (band_near h.2 ((p.b_near hf).sub hg)
    (p.b_near hf) (head_cont.continuousAt.tendsto.comp hk))

lemma charge_mono (h : p.charge H x r X) (hm : Monotone H) (hx : x ≤ y) :
    p.charge H y r X := by
  intro e
  have hl := p.b_mono hx
  apply hm _ (h (by linarith))
  unfold fee
  linarith [mul_le_mul_of_nonneg_left (show p.b x - r ≤ p.b y - r by linarith) p.mu_nonneg,
    mul_le_mul_of_nonneg_left hx p.kpos]

theorem cut_stop (hm : Monotone H) (hf : F = p.step p H H F)
    (h : X ∈ p.cut F x v) (hx : p.L x < 2) (hv : v < 2) :
    p.Stop H F x v (p.L x-1) X := by
  have mem := room_sub _ _ h.1
  rw [hf] at mem
  obtain ⟨u,hu,r,hr⟩ := mem
  obtain ⟨s,⟨hs,hs'⟩,eq⟩ := h.2
  have ha := (p.A_anti hu).trans_lt hr.range.1
  have hb := hr.range.2.trans_le (p.b_mono hu)
  have he := hr.atHead.symm.trans eq.symm
  unfold L at hx
  have he' : r = s := angle_inj (by linarith) (by linarith) he
  subst s
  refine ⟨r,hr.atHead,⟨by linarith,by linarith⟩,charge_mono hr.test hm hu,?_⟩
  intro d
  rcases hr.use with a|a
  · exact a.1
  unfold L at d
  linarith [p.A_anti hu,a.1]

theorem cut_leg (hm : Monotone H) (hf : F = p.step p H H F)
    (h : X ∈ p.cut F x v) (hx : p.L x ≤ 1) (hv : v < 2) :
    p.Leg H F x v X :=
  (cut_stop hm hf h (by linarith) hv).leg (by linarith)

variable [regime : Policy] (V : Prices)

def price (p : Law) (F : Family) (x v : ℝ) := budget.gain V (p.cut F x v)

lemma price_le (p : Law) (F : Family) (x v) : p.price V F x v ≤ cash V F x :=
  budget.mono V (p.cut_open F _ _) (room_open _ _) inter_subset_left

lemma price_of_full (p : Law) (H F : Family) (x v) (hf : F = p.step p H H F)
    (h : p.L x ≤ v) : p.price V F x v = cash V F x := by
  refine le_antisymm (p.price_le V F x v) (budget.mono V (room_open F x)
    (p.cut_open F x v) fun X hx => ⟨hx,?_⟩)
  have mem := room_sub _ _ hx
  rw [hf] at mem
  obtain ⟨u,hu,r,hr⟩ := mem
  unfold L at h
  exact ⟨r,⟨by linarith [hr.range.1,p.A_anti hu],hr.range.2.trans_le (p.b_mono hu)⟩,hr.atHead.symm⟩

end Law
end
end Shannon.Row

module

public import Shannon.Planes

@[expose] public section

/-!
# Area of a truncated plane
-/

namespace Shannon.Shape
noncomputable section
open Set MeasureTheory intervalIntegral

variable (p : Shape)

def low (q : ℝ) :=
  band (-(p.a*q/2)) (min 1 (p.width q)-p.a*q/2)

def lift0 (q : ℝ) :=
  band ((p.ell (p.ht q)-p.ht q+p.a-p.a*q)/2) ((p.U (p.ht q)-p.ht q+p.a-p.a*q)/2)

def lift1 (q : ℝ) :=
  band ((2-p.ht q+p.a-p.a*q)/2) ((min (p.U (p.ht q)) p.M+2-p.ht q+p.a-p.a*q)/2)

def high (q : ℝ) := p.lift0 q ∪ p.lift1 q

lemma region_eq (y : ℝ) : p.region y =
    layer (p.start y) (p.start y+1) p.low ∪ layer (p.A+1) (min y p.top) p.high := by
  ext x
  constructor
  · rintro ⟨d,h,rfl⟩
    rcases h with ⟨hq,hs,hs',hw,-⟩ | ⟨hq,hz,hz',hl⟩
    · exact .inl ⟨d.q,hq,rfl,_,⟨by linarith,sub_lt_sub_right (lt_min hs' hw) _⟩,rfl⟩
    · refine .inr ⟨d.q,hq,rfl,?_⟩
      rcases hl with ⟨hl,he⟩ | ⟨hl,he⟩
      · exact .inl ⟨d.s-p.a*d.q/2,⟨by linarith,by linarith⟩,rfl⟩
      · have h := lt_min hz' hl
        exact .inr ⟨d.s-p.a*d.q/2,⟨by linarith,by linarith⟩,rfl⟩
  · rintro (⟨q,hq,he,r,⟨ha,hb⟩,hr⟩|⟨q,hq,he,⟨r,⟨ha,hb⟩,hr⟩|⟨r,⟨ha,hb⟩,hr⟩⟩)
    · have hs : r+p.a*q/2 < min 1 (p.width q) := by linarith
      refine ⟨⟨q,r+p.a*q/2,r+p.a*q/2⟩,
        .inl ⟨hq,by dsimp; linarith,(lt_min_iff.mp hs).1,(lt_min_iff.mp hs).2,rfl⟩,
        Prod.ext he ?_⟩
      simpa only [point,add_sub_cancel_right] using hr
    · have hl : 0 ≤ p.ell (p.ht q) := le_max_left _ _
      let z := 2*r+p.a*q+p.ht q-p.a
      refine ⟨⟨q,r+p.a*q/2,z⟩, .inr ⟨hq,?_,?_,.inl ⟨?_,?_⟩⟩,Prod.ext he ?_⟩
      all_goals first | (dsimp [z]; linarith) | simpa only [point,add_sub_cancel_right] using hr
    · let z := 2*r+p.a*q+p.ht q-p.a-2
      have hz : z < min (p.U (p.ht q)) p.M := by dsimp [z]; linarith
      refine ⟨⟨q,r+p.a*q/2,z⟩, .inr ⟨hq,?_,(lt_min_iff.mp hz).1,
        .inr ⟨(lt_min_iff.mp hz).2,?_⟩⟩,Prod.ext he ?_⟩
      all_goals first | (dsimp [z]; linarith) | simpa only [point,add_sub_cancel_right] using hr

lemma open_band_family {B : Type} [TopologicalSpace B] {l u : B → ℝ}
    (hl : Continuous l) (hu : Continuous u) :
    IsOpen {x : B × UnitAddCircle | x.2 ∈ band (l x.1) (u x.1)} := by
  have h : IsOpen {x : B × ℝ | l x.1 < x.2 ∧ x.2 < u x.1} :=
    (isOpen_lt (hl.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (hu.comp continuous_fst))
  convert (IsOpenMap.id.prodMap angle_open) _ h using 1
  ext ⟨x,y⟩
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨(x,r),hr,Prod.ext rfl he⟩
  · rintro ⟨⟨z,r⟩,hr,he⟩
    obtain ⟨rfl,rfl⟩ : z = x ∧ angle r = y := Prod.mk.inj he
    exact ⟨r,hr,rfl⟩

lemma low_open : IsOpen {x : ℝ × UnitAddCircle | x.2 ∈ p.low x.1} := by
  unfold low width
  exact open_band_family (l := fun q => -(p.a*q/2)) (u := fun q => min 1 (2/3+p.b*q)-p.a*q/2)
    (by fun_prop) (by fun_prop)

lemma high_open : IsOpen {x : ℝ × UnitAddCircle | x.2 ∈ p.high x.1} := by
  simp only [high,mem_union,ofPred_or]
  apply IsOpen.union
  · exact open_band_family
      (l := fun q => (p.ell (p.ht q)-p.ht q+p.a-p.a*q)/2)
      (u := fun q => (p.U (p.ht q)-p.ht q+p.a-p.a*q)/2)
      (by unfold ell ht; fun_prop) (by unfold U ell ht; fun_prop)
  · exact open_band_family
      (l := fun q => (2-p.ht q+p.a-p.a*q)/2)
      (u := fun q => (min (p.U (p.ht q)) p.M+2-p.ht q+p.a-p.a*q)/2)
      (by unfold ht; fun_prop) (by unfold U ell ht; fun_prop)

lemma param_layer {B : Type} [TopologicalSpace B] {l u : B → ℝ} {S : ℝ → Set UnitAddCircle}
    (h : IsOpen {x : ℝ × UnitAddCircle | x.2 ∈ S x.1}) (hl : Continuous l) (hu : Continuous u) :
    IsOpen {x : B × Pair | x.2 ∈ layer (l x.1) (u x.1) S} := by
  have ho : IsOpen {x : B × ℝ × UnitAddCircle |
      (l x.1 < x.2.1 ∧ x.2.1 < u x.1) ∧ x.2.2 ∈ S x.2.1} :=
    ((isOpen_lt (hl.comp continuous_fst) (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_fst.comp continuous_snd) (hu.comp continuous_fst))).inter
      (h.preimage continuous_snd)
  convert (IsOpenMap.id.prodMap (angle_open.prodMap IsOpenMap.id)) _ ho using 1
  ext ⟨y,a,b⟩
  constructor
  · rintro ⟨r,hr,he,hb⟩
    exact ⟨(y,r,b),⟨hr,hb⟩,Prod.ext rfl (Prod.ext he rfl)⟩
  · rintro ⟨⟨x,r,t⟩,⟨hr,ht⟩,he⟩
    obtain ⟨rfl,eq⟩ : x = y ∧ (angle r,t) = (a,b) := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨r,hr,rfl,ht⟩

lemma open_region : IsOpen {z : ℝ × Pair | z.2 ∈ p.region z.1} := by
  simp only [region_eq,mem_union,ofPred_or]
  exact (param_layer (l := p.start) (u := fun y => p.start y+1) p.low_open
    (by unfold start; fun_prop) (by unfold start; fun_prop)).union
    (param_layer (l := fun _ => p.A+1) (u := fun y => min y p.top) p.high_open
      continuous_const (by fun_prop))

lemma measurable_region (y : ℝ) : MeasurableSet (p.region y) :=
  (p.open_region.preimage (continuous_const (y := y) |>.prodMk continuous_id)).measurableSet

def ramp (z : ℝ) := max 0 z - max 0 (z-1)

def peak (h : ℝ) :=
  2*max 0 h - max 0 (h-p.a) - max 0 (h-(2-p.a)) - max 0 (h-(4*p.b-2-p.a))/2

lemma low_volume (q : ℝ) : volume.real (p.low q) = ramp (p.width q) / 2 := by
  unfold low ramp
  rw [band_volume (by linarith [min_le_left 1 (p.width q)]),
    show min 1 (p.width q)-p.a*q/2 - -(p.a*q/2) = min 1 (p.width q) by ring]
  grind

lemma ht_lt {q : ℝ} (hq : p.A+1 < q) : p.ht q < 2 := by
  unfold ht
  linarith only [p.base,p.hL, mul_lt_mul_of_pos_left hq p.bpos]

lemma ht_pos {q : ℝ} (hq : q < p.top) : 0 < p.ht q := by
  unfold ht
  linarith only [p.endpt,mul_lt_mul_of_pos_left hq p.bpos]

lemma peak_eq {h : ℝ} (h₁ : 0 < h) (h₂ : h < 2) :
    max 0 ((p.U h-p.ell h)/2) + max 0 (min (p.U h) p.M/2) = p.peak h/2 := by
  have ha := p.ha
  have ha' := p.ha'
  have hb := p.hb
  unfold peak U ell M
  grind

lemma high_volume (q : ℝ) (hq : q ∈ Ioo (p.A+1) p.top) :
    volume.real (p.high q) = p.peak (p.ht q) / 4 := by
  have hh := p.ht_lt hq.1
  have hu : p.U (p.ht q) < 2 := (min_le_left _ _).trans_lt hh
  have hx : min (p.U (p.ht q)) p.M < 2 := (min_le_left _ _).trans_lt hu
  have hl : 0 ≤ p.ell (p.ht q) := le_max_left _ _
  have hd : Disjoint (p.lift0 q) (p.lift1 q) := by
    apply disjoint_left.mpr
    rintro x ⟨r,⟨hr,hr'⟩,rfl⟩ ⟨s,⟨hs,hs'⟩,he⟩
    obtain rfl := angle_inj (by linarith) (by linarith) he
    linarith
  unfold high
  rw [measureReal_union hd (band_open _ _).measurableSet]
  unfold lift0 lift1
  rw [band_volume (by linarith), band_volume (by linarith)]
  convert congrArg (· / 2) (p.peak_eq (p.ht_pos hq.2) hh) using 1
  · rw [add_div]
    congr 3 <;> ring
  · ring

lemma first_range : p.A+1 < p.top ∧ p.top < p.A+2 := by
  constructor <;> apply lt_of_mul_lt_mul_left _ p.bpos.le <;>
    linarith only [p.hL,p.hL',p.base,p.endpt,p.hb]

lemma area_layers (y : ℝ) :
    volume.real (p.region y) = (∫ q in p.start y..p.start y+1, ramp (p.width q)) / 4 +
      (∫ q in Set.Ioo (p.A+1) (min y p.top), p.peak (p.ht q)) / 8 := by
  have hs : p.start y ≤ p.A := min_le_left _ _
  have hu : min y p.top ≤ p.A+2 := (min_le_right _ _).trans p.first_range.2.le
  have h₁ := (layer_open (l := p.start y) (u := p.start y+1) (S := p.low)
    ((isOpen_Ioo.preimage continuous_fst).inter p.low_open)).measurableSet
  have h₂ := (layer_open (l := p.A+1) (u := min y p.top) (S := p.high)
    ((isOpen_Ioo.preimage continuous_fst).inter p.high_open)).measurableSet
  have hd : Disjoint (layer (p.start y) (p.start y+1) p.low)
      (layer (p.A+1) (min y p.top) p.high) := by
    apply disjoint_left.mpr
    rintro _ ⟨q,⟨hq,hq'⟩,he,-⟩ ⟨r,⟨hr,hr'⟩,hf,-⟩
    have he' : p.start y = p.A := min_eq_left (by linarith [(lt_min_iff.mp hr').1])
    have := angle_inj (by linarith) (by linarith) (he.trans hf.symm)
    linarith
  rw [p.region_eq,measureReal_union hd h₂,layer_volume h₁ (by linarith),
    layer_volume h₂ (by linarith), integral_of_le (by linarith),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo (g := fun q => p.peak (p.ht q)/4)
      (fun q h => p.high_volume q ⟨h.1,(lt_min_iff.mp h.2).2⟩)]
  simp_rw [p.low_volume]
  rw [MeasureTheory.integral_div,MeasureTheory.integral_div]
  ring

end
end Shannon.Shape


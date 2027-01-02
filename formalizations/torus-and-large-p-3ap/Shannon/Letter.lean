module

public import Shannon.Probes

@[expose] public section

namespace Shannon.Probe
noncomputable section
open Tests Set MeasureTheory Alphabet
open scoped Classical

variable [regime : Policy] {V : Prices} (P : Probe V) {e r s t : ℝ}

def stay (b : Bool) (x : ℝ) := 0 < x ∧ x < count b

def win (b : Bool) (x : ℝ) := if b then x < 0 else 10 < x

def stop : Probe V where
  base := P.base
  op := P.op
  pos := P.pos
  sets b := {x | (stay b x.1 ∧ x ∈ P.sets b) ∨ (win b x.1 ∧ x.2 ∈ P.base.support)}
  opens b := by
    have h : IsOpen {x : ℝ × P.base | win b x.1} := by
      cases b
      · exact isOpen_lt continuous_const continuous_fst
      exact isOpen_lt continuous_fst continuous_const
    exact ((isOpen_Ioo.preimage continuous_fst).inter (P.opens b)).union
      (h.inter (P.op.preimage continuous_snd))
  sub b x h := Or.elim h (fun h => P.sub b x h.2) (fun h => h.2)
  mixed := by
    intro s u t x y z he hx hy hz
    simp only [win,stay,count,ite_true,Bool.false_eq_true,ite_false,mem_ofPred_eq] at hx hy hz
    exact P.mixed he (by grind) (by grind) (by grind)

lemma stopped (b : Bool) {s} (h : win b s) : P.stop.earn b s = 1 := by
  have e : P.stop.part b s = P.base.support := by
    ext x
    exact ⟨fun h => P.stop.sub b _ h,fun hx => Or.inr ⟨h,hx⟩⟩
  unfold earn
  rw [e]
  exact (congrArg (· / V.val P.base) (V.pay_full P.base)).trans (div_self P.pos.ne')

lemma stayed (b : Bool) {s} (h : stay b s) : P.stop.earn b s = P.earn b s := by
  have e : P.stop.part b s = P.part b s := by
    have w : ¬ win b s := by cases b <;> simp [win,stay,count] at * <;> linarith
    ext x
    exact ⟨fun h => Or.elim h And.right (fun h => (w h.1).elim),fun hx => Or.inl ⟨h,hx⟩⟩
  unfold earn
  rw [e]; rfl

def advance : Probe V where
  base := P.base
  op := P.op
  pos := P.pos
  sets b := {x | (x.1 + drift x.1,x.2) ∈ P.sets b}
  opens b := (P.opens b).preimage (show Continuous (fun x : ℝ × P.base =>
    (x.1 + drift x.1,x.2)) by unfold drift; fun_prop)
  sub b x h := P.sub b (x.1 + drift x.1,x.2) h
  mixed := by
    intro x y z _ _ _ h hx hy hz
    exact P.mixed (by unfold drift; linarith) hx hy hz

def legal (e : ℝ) (b : Bool) (r : ℝ) :=
  if b then r ∈ Ioo (-e) 0 ∨ r ∈ Ioo e 1 else r ∈ Ioo 0 1

omit regime in
lemma range (he : 0 < e) {b : Bool} (h : legal e b r) : r ∈ Ioo (-e) 1 := by
  cases b <;> simp only [legal,ite_true,Bool.false_eq_true,ite_false,mem_Ioo] at * <;> grind

omit regime in
lemma vrange (hp : 0 < e) (he : e ≤ 0.4) {b : Bool} (h : legal e b r) : v b r ∈ Ioo 0 1 := by
  cases b <;> simp [v,legal] at *
  · exact h
  split <;> rcases h with h|h <;> constructor <;> linarith

omit regime in
lemma double_v (b r) : angle (v b r) + angle (v b r) = angle r + angle r := by
  rw [← map_add,← map_add]
  unfold v
  split
  · rw [show r+1+(r+1) = r+r+2 by ring,map_add,angle_two,add_zero]
  rfl

omit regime in
lemma middle (he : 0 < e) (hs : e ≤ 0.4) {b : Bool}
    (hr : legal e b r) (ht : legal e b t) (hy : legal e b s)
    (h : angle r + angle t = angle s + angle s) :
    2 * (if b then v b s else -v b s) ≤
      (if b then v b r else -v b r) + (if b then v b t else -v b t) := by
  obtain ⟨r₀,r₁⟩ := vrange he hs hr
  obtain ⟨s₀,s₁⟩ := vrange he hs hy
  obtain ⟨t₀,t₁⟩ := vrange he hs ht
  have e : angle (r+t) = angle (v b s + v b s) := by rw [map_add,map_add,double_v,h]
  cases b
  · simp only [v,Bool.false_eq_true,false_and,ite_false] at *
    linarith [angle_inj (by linarith) (by linarith) e]
  simp only [ite_true]
  by_cases hh : r < 0 ↔ t < 0
  · have h' : angle (v true r + v true t) = angle (r+t) := by
      simp only [v,true_and,hh]
      split
      · rw [show r+1+(t+1) = r+t+2 by ring,map_add,angle_two,add_zero]
      rfl
    linarith [angle_inj (by linarith) (by linarith) (h'.trans e)]
  have h' : v true r + v true t = r+t+1 ∧ 1 ≤ v true r + v true t := by
    simp [legal] at hr ht
    simp only [v,true_and]
    split <;> split <;> grind
  have h₀ := angle_inj (by linarith) (by linarith) e
  linarith

structure Reading where
  f : ℝ → ℝ
  cont : Continuous f
  mid : ∀ a b c, a+c=b+b → f b ≤ (f a+f c)/2

attribute [fun_prop] Reading.cont

def peaked (e : ℝ) : Reading where
  f := score e
  cont := by unfold score; fun_prop
  mid a b c h := by
    unfold score
    refine max_le (by positivity) ?_
    apply le_trans _ (div_le_div_of_nonneg_right
      (add_le_add (le_max_right _ _) (le_max_right _ _)) (by norm_num))
    apply le_of_eq
    linear_combination -(1/e)*h

def straight : Reading where
  f := id
  cont := continuous_id
  mid _ _ _ h := by simp; linarith

def remain (R : Reading) (b : Bool) (s r : ℝ) := s-R.f (v b r)

variable (R : Reading)

omit regime in
lemma cross (he : 0 < e) (hs : e ≤ 0.4)
    (hr : legal e false r) (hy : legal e true s) (ht : legal e false t)
    (h : angle r + angle t = angle s + angle s) {x y z : ℝ} (hl : x+z ≤ 2*y) :
    remain R false x r + remain R false z t ≤ 2 * remain R true y s := by
  obtain ⟨r₀,r₁⟩ := vrange he hs hr
  obtain ⟨s₀,s₁⟩ := vrange he hs hy
  obtain ⟨t₀,t₁⟩ := vrange he hs ht
  have h' : angle (v false r + v false t) = angle (v true s + v true s) := by
    rw [map_add,map_add,double_v]
    simpa [v] using h
  have eq := angle_inj (by linarith) (by linarith) h'
  have hq := R.mid _ _ _ eq
  unfold remain
  linarith

omit regime in
lemma open_legal (e b) : IsOpen {r | legal e b r} := by
  cases b
  · exact isOpen_Ioo
  exact isOpen_Ioo.union isOpen_Ioo

def row (e : ℝ) (b : Bool) : Set (ℝ × UnitAddCircle × P.base) :=
  {x | ∃ r, legal e b r ∧ angle r = x.2.1 ∧ (remain R b x.1 r,x.2.2) ∈ P.sets b}

lemma open_row (he : 0 < e) (b) : IsOpen (P.row R e b) := by
  let g : (ℝ × ℝ × P.base) → ℝ × UnitAddCircle × P.base := Prod.map id (Prod.map angle id)
  have hg : IsOpenMap g := IsOpenMap.id.prodMap (angle_open.prodMap IsOpenMap.id)
  let T : Set (ℝ × ℝ × P.base) := {x | legal e b x.2.1 ∧ (remain R b x.1 x.2.1,x.2.2) ∈ P.sets b}
  have E : P.row R e b = g '' T := by
    ext ⟨s,x,y⟩
    constructor
    · rintro ⟨r,h,rfl,h'⟩
      exact ⟨(s,r,y),⟨h,h'⟩,rfl⟩
    rintro ⟨⟨s,r,t⟩,⟨h,h'⟩,hg'⟩
    rw [← hg']
    exact ⟨r,h,rfl,h'⟩
  rw [E]
  apply hg
  have h (a : ℝ) : IsOpen {x : ℝ × ℝ × P.base |
      (x.1 - R.f (x.2.1+a),x.2.2) ∈ P.sets b} :=
    (P.opens b).preimage (show Continuous (fun x : ℝ × ℝ × P.base =>
      (x.1 - R.f (x.2.1+a),x.2.2)) by have := R.cont; fun_prop)
  have ht (l u : ℝ) : IsOpen {x : ℝ × ℝ × P.base | x.2.1 ∈ Ioo l u} :=
    isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
  cases b
  · simpa [T,legal,remain,v,← ofPred_and] using (ht 0 1).inter (h 0)
  convert ((ht (-e) 0).inter (h 1)).union ((ht e 1).inter (h 0)) using 1
  ext x
  simp [T,legal,remain,v]
  split <;> grind

def read (he : 0 < e) (hs : e ≤ 0.4) : Probe V where
  base := interval e ⊗ₐ P.base
  op := (show IsOpen (interval e).support by rw [interval_support]; exact band_open _ _).prod P.op
  pos := by
    rw [V.prod]
    exact mul_pos ((by norm_num : (0:ℝ) < 1/2).trans_le (V.interval_lower he.le)) P.pos
  sets := P.row R e
  opens := P.open_row R he
  sub b x h := by
    obtain ⟨r,hr,hx,h⟩ := h
    exact ⟨by rw [interval_support]; exact ⟨_,range he hr,hx⟩,P.sub _ _ h⟩
  mixed := by
    intro s u t x y z h hx hy hz eq
    obtain ⟨a,ha,ha',hx⟩ := hx
    obtain ⟨b,hb,hb',hy⟩ := hy
    obtain ⟨c,hc,hc',hz⟩ := hz
    have ht : angle a + angle c = angle b + angle b := by
      rw [ha',hb',hc']
      exact congrArg Prod.fst eq
    exact P.mixed (cross R he hs ha hb hc ht h) hx hy hz (congrArg Prod.snd eq)

end
end Shannon.Probe

module

public import Shannon.AxialStep
public import Shannon.AxialWords
public import Shannon.Contacts
public import Shannon.FiniteTree

@[expose] public section

/-!
# Initial supports for the two directions

Isolate the heavy sites incident to each set of tips. Six marked tips
go to the first arm and two to the second. The extended first arm
uses an additional split within each of its heavy colors. To test a
forbidden reading, transfer its total translation to a single copy of
the center.
-/

noncomputable section
namespace Shannon.Axial.Base
open Tensor Target FiniteTree
open scoped NNReal
open Ternary (digit)
open Words (leaves bit crossing)

abbrev Site := ℕ × Ternary.Word
abbrev Letter := Fin 2 × (Fin 6 → Trit)

def graph (v : ℝ) := Signed.product (Binary.sun v) (Seven.power 6)

private def point (w : Ternary.Word) (i : Fin 6) : Trit := digit w i.castSucc
private def read (s : Site) : Letter := (bit s.1, point s.2)

private def tagged := leaves.map fun r => (r.1,r.2.map (Prod.mk r.1))

private def Listed (l : ℕ) (x : Ternary.Word) : Prop := ∃ xs, (l,xs) ∈ leaves ∧ x ∈ xs

private lemma untag {i : ℕ} {l : List Site} {w : Site}
    (h : (i,l) ∈ tagged) (hw : w ∈ l) : w.1 = i ∧ Listed i w.2 := by
  obtain ⟨⟨j,xs⟩,hm,e⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact ⟨rfl,xs,hm,hx⟩

private lemma checked {i j k : ℕ} {x y z : Ternary.Word}
    (hx : Listed i x) (hy : Listed j y) (hz : Listed k z)
    (hb : S2 (bit i) (bit j) (bit k)) (h : ∀ t, C3 (point x t) (point y t) (point z t)) :
    crossing i j k = true ∨ (i = j ∧ j = k ∧ x = y ∧ y = z) := by
  obtain ⟨xs,hi,hx⟩ := hx
  obtain ⟨ys,hj,hy⟩ := hy
  obtain ⟨zs,hk,hz⟩ := hz
  have ha := WordCheck.check Words.wellformed Words.all_pairs i j k xs ys zs hi hj hk
    x y z hx hy hz (by
      intro t
      refine Fin.lastCases ?_ h t
      simpa only [show Fin.last 6 = 6 from rfl,Words.last_zero _ hi _ hx,
        Words.last_zero _ hj _ hy,Words.last_zero _ hk _ hz] using C3_diag (0 : Trit))
  rwa [Words.checked i j k hb] at ha

variable {v : ℝ}

private def frame (hv : 0 < v) : Frame Site where
  host := graph v
  letter := read
  leaves := tagged
  cost i := if bit i = 0 then v else 1
  weight := by
    intro i l hl w hw
    change (((Binary.sun v).val.mass (bit w.1) * (1:ℝ≥0) : ℝ≥0) : ℝ) = _
    rw [(untag hl hw).1,mul_one]
    simp only [Binary.sun,Weighted.sun]
    split_ifs <;> simp [Real.coe_toNNReal _ hv.le]
  pos := by intros; split <;> positivity
  distinct := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (Words.distinct s hs).map (fun x y h => congrArg Prod.snd h)
  crossing := crossing
  proper := Words.proper
  check := by
    intro i j k xs ys zs hi hj hk x y z hx hy hz h
    obtain ⟨rfl,hx'⟩ := untag hi hx
    obtain ⟨rfl,hy'⟩ := untag hj hy
    obtain ⟨rfl,hz'⟩ := untag hk hz
    rcases checked hx' hy' hz' h.1 h.2 with e|⟨h₁,h₂,h₃,h₄⟩
    · exact Or.inl e
    · exact Or.inr ⟨h₁,h₂,Prod.ext h₁ h₃,Prod.ext h₂ h₄⟩

private def offset : Fin 5 → Shift := ![0,(1,0),(2,0),(0,1),(0,2)]

private def ordinary (j : ℕ) (extra : Bool) : List ℕ :=
  [j,j+1,j+20,j+21,j+22,j+23] ++ (if extra then [j+24] else []) ++
    [j+10,j+11,j+12,j+13,j+14]

private def marked (j : ℕ) := [j,j+1,j+10,j+11,j+12,j+13,j+14]

private def nested := [1200,1201,1210,1211,1220,1221,1222,1223,1224,
    1212,1213,1230,1231,1232,1233,1234,1214,1215]

private def labels (i : Role) (a : Fin 5) : List ℕ :=
  ![[2*a.val,2*a.val+1],
    ordinary 1000 false ++ marked 1100,
    ordinary 1000 false ++ nested,
    ordinary 1000 true ++ marked 1100,
    ordinary 2000 false ++ marked 2100,
    ordinary 2000 true ++ marked 2100] i

private def move (a : Shift) (x : Fin 6 → Trit) (k : Fin 6) :=
  x k + (if k = 0 then a.1 else if k = 1 then a.2 else 0)

private lemma relocate {a b c d e f : Shift} {x y z : Fin 6 → Trit}
    (h : ∀ k, C3 (move a x k) (move b y k) (move c z k)) (he : d+e+f = a+b+c) :
    ∀ k, C3 (move d x k) (move e y k) (move f z k) := by
  have h₁ : d.1+e.1+f.1 = a.1+b.1+c.1 := congrArg Prod.fst he
  have h₂ : d.2+e.2+f.2 = a.2+b.2+c.2 := congrArg Prod.snd he
  intro k
  specialize h k
  simp only [move,C3] at h ⊢
  split_ifs at h ⊢
  · convert h using 1
    calc
      _ = x k + y k + z k + (d.1+e.1+f.1) := by abel
      _ = _ := by rw [h₁]; abel
  · convert h using 1
    calc
      _ = x k + y k + z k + (d.2+e.2+f.2) := by abel
      _ = _ := by rw [h₂]; abel
  · exact h

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private def member (i : Role) (a : Shift) (x : Letter) :=
  ∃ l ∈ labels i 0, ∃ w, Listed l w ∧ x = (bit l, move a (point w))

private lemma center : ∀ r ∈ leaves, r.1 ∈ labels 0 0 → ∀ w ∈ r.2,
    point w 0 = 0 ∧ ∀ a : Fin 5, ∃ s ∈ leaves, s.1 ∈ labels 0 a ∧ bit s.1 = bit r.1 ∧
      ∃ u ∈ s.2, ∀ k, point u k = move (offset a) (point w) k := by decide +kernel

private lemma locate {i : Role} {d : Fin 5} {w : Ternary.Word} {l : ℕ}
    (hl : l ∈ labels i 0) (hx : Listed l w) (hd : i = 0 ∨ d = 0) :
    ∃ m ∈ labels i d, ∃ u, Listed m u ∧ bit m = bit l ∧ point u = move (offset d) (point w) := by
  rcases hd with rfl|rfl
  · obtain ⟨xs,hx,hw⟩ := hx
    obtain ⟨⟨m,ys⟩,hm,he,eb,u,hu,eq⟩ := (center (l,xs) hx hl w hw).2 d
    exact ⟨m,he,u,⟨ys,hm,hu⟩,eb,funext eq⟩
  · exact ⟨l,hl,w,hx,rfl,by funext k; simp [move,offset]⟩

private theorem exclusions : ∀ i j k d, allow i j k d = false → ¬(i=0 ∧ j=0 ∧ k=0) →
    ∃ a b c : Fin 5, (i=0 ∨ a=0) ∧ (j=0 ∨ b=0) ∧ (k=0 ∨ c=0) ∧
      offset a + offset b + offset c = d ∧
      ∀ x ∈ labels i a, ∀ y ∈ labels j b, ∀ z ∈ labels k c,
        crossing x y z = false ∧ ¬(x=y ∧ y=z) := by
  simp only [Prod.forall]
  decide +kernel

private def initial (v : ℝ) : Supports (graph v) where
  part := member
  test := by
    rintro i j k a b c _ _ _ ⟨l,hl,x,hx,rfl⟩ ⟨m,hm,y,hy,rfl⟩ ⟨n,hn,z,hz,rfl⟩ h
    change S2 (bit l) (bit m) (bit n) ∧
      ∀ t, C3 (move a (point x) t) (move b (point y) t) (move c (point z) t) at h
    by_cases ht : i=0 ∧ j=0 ∧ k=0
    · obtain ⟨rfl,rfl,rfl⟩ := ht
      have plane {i w} (hl : i ∈ labels 0 0) (hw : Listed i w) : point w 0 = 0 := by
        obtain ⟨xs,hi,hx⟩ := hw
        exact (center (i,xs) hi hl w hx).1
      simpa [allow,banned,move,C3,plane hl hx,plane hm hy,plane hn hz] using h.2 0
    by_contra! bad
    obtain ⟨d,e,f,hd,he,hf,eq,ban⟩ := exclusions i j k (a+b+c) (by simpa using bad) ht
    obtain ⟨u,pu,r,hr,bu,er⟩ := locate hl hx hd
    obtain ⟨w,pw,s,hs,bw,es⟩ := locate hm hy he
    obtain ⟨o,po,t,ht',bo,et⟩ := locate hn hz hf
    have hc := checked hr hs ht' (by rw [bu,bw,bo]; exact h.1)
      (by rw [er,es,et]; exact relocate h.2 eq)
    obtain ⟨no,ne⟩ := ban u pu w pw o po
    rw [no] at hc
    exact ne (hc.elim (by simp) (fun h => ⟨h.1,h.2.1⟩))

variable (hv : 0 < v) (V : Global cap)

private lemma count (i n : ℕ) (hn : 0 < n)
    (h : (i,n) ∈ leaves.map (fun r => (r.1,r.2.length))) :
    Bound V (frame hv) [i] (n * (if bit i = 0 then v else 1)) := by
  apply leaf V (frame hv) i n hn
  change (i,n) ∈ tagged.map _
  simpa only [tagged,List.map_map,Function.comp_def,List.length_map] using h

private lemma together {i j a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (i,a) ∈ leaves.map (fun r => (r.1,r.2.length)) ∧
      (j,b) ∈ leaves.map (fun r => (r.1,r.2.length)) ∧ bit i = 1 ∧ bit j = 0 ∧
      Fits crossing Seven.sumModel ![[i],[j]]) :
    Bound V (frame hv) [i,j] (a + b*v) := by
  obtain ⟨hi,hj,ei,ej,f⟩ := h
  have c := count hv V i a ha hi
  have d := count hv V j b hb hj
  simp only [ei,ej,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false,mul_one] at c d
  exact sum_node (by positivity) (by positivity) f c d

private lemma tips (i n : ℕ) (hn : 0 < n)
    (h : (i,n) ∈ leaves.map (fun r => (r.1,r.2.length)) ∧ bit i = 1) :
    Bound V (frame hv) [i] n := by
  simpa [h.2] using count hv V i n hn h.1

def terminal (a b : ℝ) := K V a a b

lemma terminal_pos {a b : ℝ} (ha : 0 < a) : 0 < terminal V a b :=
  ha.trans_le (ternary.lower V ![a,a,b] 0)

private lemma colored (i a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ j ∈ [i,i+2], (j,a) ∈ leaves.map (fun r => (r.1,r.2.length)) ∧
      (j+1,b) ∈ leaves.map (fun r => (r.1,r.2.length)) ∧ bit j = 1 ∧ bit (j+1) = 0 ∧
      Fits crossing Seven.sumModel ![[j],[j+1]])
    (ht : (i+4,c) ∈ leaves.map (fun r => (r.1,r.2.length)) ∧ bit (i+4) = 1)
    (f : Fits crossing ternary ![[i,i+1],[i+2,i+3],[i+4]]) :
    Bound V (frame hv) [i,i+1,i+2,i+3,i+4] (terminal V (a+b*v) c) :=
  three_node ternary (by positivity) f
    (together hv V ha hb (h _ (by simp : i ∈ [i,i+2])))
    (together hv V ha hb (h _ (by simp : i+2 ∈ [i,i+2])))
    (tips hv V _ _ hc ht)

private lemma add {a b : ℝ} {l r}
    (hl : Bound V (frame hv) l a) (hr : Bound V (frame hv) r b)
    (ha : 0 < a) (hb : 0 < b) (f : Fits crossing Seven.sumModel ![l,r]) :
    Bound V (frame hv) (l ++ r) (a+b) := sum_node ha hb.le f hl hr

/-- Roles in order are the center, P, P with the extra marked tips,
P with the extra ordinary tips, Q and Q with the extra ordinary tips. -/
def prices (v : ℝ) : Role → ℝ :=
  let z := terminal V (8+12*v) 4
  let u := 48+40*v+z
  let w := 32+16*v+2*z
  let a := 40+20*v+terminal V (12+14*v) 6
  let b := 56+32*v+terminal V (4+8*v) 2
  let c := 32+16*v+terminal V (12+8*v+terminal V (2+4*v) 1) (4+2*v)
  ![8+2*v,S V u a,S V u c,S V w a,S V u b,S V w b]

/-- Without the extra tips the second set of endpoints adds independently. -/
private lemma ordinary_bounds (j : ℕ) (hj : j = 1000 ∨ j = 2000) :
    Bound V (frame hv) (ordinary j false) (48+40*v+terminal V (8+12*v) 4) ∧
    Bound V (frame hv) (ordinary j true) (32+16*v+2*terminal V (8+12*v) 4) := by
  have s := together hv V (i := j) (j := j+1) (by decide : 0 < 32) (by decide : 0 < 16)
    (by rw [Words.sizes]; rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  have x := together hv V (i := j+20) (j := j+21) (by decide : 0 < 8) (by decide : 0 < 12)
    (by rw [Words.sizes]; rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  have y := together hv V (i := j+22) (j := j+23) (by decide : 0 < 8) (by decide : 0 < 12)
    (by rw [Words.sizes]; rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  have z := colored hv V (j+10) 8 12 4 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
    (by rw [Words.sizes]; rcases hj with rfl|rfl <;> decide)
    (by rcases hj with rfl|rfl <;> unfold Fits ternary C3 <;> decide +kernel)
  have w := colored hv V (j+20) 8 12 4 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
    (by rw [Words.sizes]; rcases hj with rfl|rfl <;> decide)
    (by rcases hj with rfl|rfl <;> unfold Fits ternary C3 <;> decide +kernel)
  norm_num at s x y z w
  have hz : 0 < terminal V (8+12*v) 4 := terminal_pos V (by positivity)
  have s₁ := add hv V s x (by positivity) (by positivity)
    (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  have s₂ := add hv V s₁ y (by positivity) (by positivity)
    (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  have a := add hv V s₂ z (by positivity) hz
    (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  have s₃ := add hv V s w (by positivity) hz
    (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  have b := add hv V s₃ z (by positivity) hz
    (by rcases hj with rfl|rfl <;> unfold Fits Seven.sumModel <;> decide +kernel)
  rw [show 32+16*v+(8+12*v)+(8+12*v) = 48+40*v by ring] at a
  rw [add_assoc (32+16*v),← two_mul] at b
  exact ⟨a,b⟩

/-- Each of the two outer heavy colors contains its own inner terminal. -/
private lemma nested_bound :
    Bound V (frame hv) nested
      (32+16*v+terminal V (12+8*v+terminal V (2+4*v) 1) (4+2*v)) := by
  have s := together hv V (i := 1200) (j := 1201) (by decide : 0 < 32) (by decide : 0 < 16)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
  have x := together hv V (i := 1210) (j := 1211) (by decide : 0 < 12) (by decide : 0 < 8)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
  have y := together hv V (i := 1212) (j := 1213) (by decide : 0 < 12) (by decide : 0 < 8)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
  have z := together hv V (i := 1214) (j := 1215) (by decide : 0 < 4) (by decide : 0 < 2)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
  have a := colored hv V 1220 2 4 1 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
    (by rw [Words.sizes]; decide) (by unfold Fits ternary C3; decide +kernel)
  have b := colored hv V 1230 2 4 1 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
    (by rw [Words.sizes]; decide) (by unfold Fits ternary C3; decide +kernel)
  norm_num at s x y z a b
  have hi : 0 < terminal V (2+4*v) 1 := terminal_pos V (by positivity)
  have p := add hv V x a (by positivity) hi
    (by unfold Fits Seven.sumModel; decide +kernel)
  have q := add hv V y b (by positivity) hi
    (by unfold Fits Seven.sumModel; decide +kernel)
  have h : 0 < 12+8*v+terminal V (2+4*v) 1 := by positivity
  have m := three_node ternary h
    (by change Fits crossing _ _; unfold Fits ternary C3; decide +kernel) p q z
  exact add hv V s m (by positivity) (terminal_pos V h)
    (by unfold Fits Seven.sumModel; decide +kernel)

private theorem tree (i : Role) : Bound V (frame hv) (labels i 0) (prices V v i) := by
  obtain ⟨u,w⟩ := ordinary_bounds hv V 1000 (.inl rfl)
  obtain ⟨u',w'⟩ := ordinary_bounds hv V 2000 (.inr rfl)
  have c := nested_bound hv V
  have d := together hv V (i := 0) (j := 1) (by decide : 0 < 8) (by decide : 0 < 2)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
  have s := together hv V (i := 1100) (j := 1101) (by decide : 0 < 40) (by decide : 0 < 20)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
  have t := together hv V (i := 2100) (j := 2101) (by decide : 0 < 56) (by decide : 0 < 32)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
  have x := colored hv V 1110 12 14 6 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
    (by rw [Words.sizes]; decide) (by unfold Fits ternary C3; decide +kernel)
  have y := colored hv V 2110 4 8 2 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; unfold Fits Seven.sumModel; decide +kernel)
    (by rw [Words.sizes]; decide) (by unfold Fits ternary C3; decide +kernel)
  norm_num at d s t x y
  have a := add hv V s x (by positivity) (terminal_pos V (by positivity))
    (by unfold Fits Seven.sumModel; decide +kernel)
  have b := add hv V t y (by positivity) (terminal_pos V (by positivity))
    (by unfold Fits Seven.sumModel; decide +kernel)
  have hz : 0 < terminal V (8+12*v) 4 := terminal_pos V (by positivity)
  have hu : 0 < 48+40*v+terminal V (8+12*v) 4 := by positivity
  have hw : 0 < 32+16*v+2*terminal V (8+12*v) 4 := by positivity
  fin_cases i
  · exact d
  · exact two_node ordered hu
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) u a
  · exact two_node ordered hu
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) u c
  · exact two_node ordered hw
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) w a
  · exact two_node ordered hu
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) u' b
  · exact two_node ordered hw
      (by change Fits crossing _ _; unfold Fits ordered S2; decide +kernel) w' b

include hv in
theorem start : ∃ R : Supports (graph v), Priced R V (prices V v) := by
  refine ⟨initial v,?_⟩
  intro i a
  obtain ⟨W,h⟩ := tree hv V i
  have hpos : 0 < prices V v i := by
    have hx : 0 < terminal V (12+14*v) 6 := terminal_pos V (by positivity)
    have hy : 0 < terminal V (4+8*v) 2 := terminal_pos V (by positivity)
    have hi : 0 < terminal V (2+4*v) 1 := terminal_pos V (by positivity)
    have hz : 0 < terminal V (12+8*v+terminal V (2+4*v) 1) (4+2*v) :=
      terminal_pos V (by positivity)
    fin_cases i <;> simp [prices]
    all_goals first | positivity | apply sp; positivity
  refine ⟨hpos,W.graph,h,⟨fun j => (bit (W.word j).1,move a (point (W.word j).2)),
    ?_,?_,fun _ => rfl⟩⟩
  · intro j
    obtain ⟨xs,hxs,hw⟩ := W.listed j
    obtain ⟨e,m⟩ := untag hxs hw
    exact ⟨_,W.tags j,_,m,by rw [e]; rfl⟩
  · intro j k l he
    have h' := relocate (a := a) (b := a) (c := a)
      (x := point (W.word j).2) (y := point (W.word k).2) (z := point (W.word l).2) he.2
      (show (0:Shift)+0+0 = a+a+a from (show ∀ b : Shift, 0+0+0=b+b+b by
        simp only [Prod.forall]; decide) a)
    refine ⟨he.1,?_⟩
    change ∀ t, C3 (point (W.word j).2 t) (point (W.word k).2 t) (point (W.word l).2 t)
    simpa only [move,Prod.fst_zero,Prod.snd_zero,ite_self,add_zero] using h'

theorem cost (t : Contact V) :
    V.val (graph t.v) ≤ capacity C3 ^ 6 / t.y := by
  rw [graph,V.multiply (Binary.sun t.v) (Seven.power 6) _ rfl]
  change Binary.s V t.v * _ ≤ _
  rw [t.bill,one_div,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Seven.power_bound V 6) (inv_nonneg.mpr t.yp.le)

end Shannon.Axial.Base

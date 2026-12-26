module

public import Shannon.RareCheck
public import Shannon.RareMeasure

@[expose] public section

noncomputable section
namespace Shannon.Layer.Active.Rare
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {X Y Z : Flag E} {U : Space E} {x y z : E} {a : Rows 6 E}

lemma one_read (a : Rows 6 E) (h : Dims 1 (U,adjoin U x)) :
    tiles a (U,adjoin U x) = read (draw a (gen U)) (draw a x) := by
  change read (draw a (gen U)) (draw a (ext (U,adjoin U x))) = _
  rcases common_basis h with g|g
  · rw [g]
  · rw [g,map_add,swap_extension]

lemma cycle_read (a : Rows 6 E) (h : Dims 1 (pair U x y))
    (h' : Dims 1 (pair U y z)) : tiles a (pair U x y) = read (draw a x) (draw a y) := by
  unfold pair
  rw [one_read a h,cycle_basis h h']

lemma on_edge (a : Rows 6 E) (hx : Dims 1 X) (hy : Dims 1 Y) (hz : Dims 1 Z)
    (e : Edge X Y Z) : accepted (tiles a X) (tiles a Y) (tiles a Z) = true := by
  rcases e with ⟨T,x,y,z,t,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · have hz' : z=x+y := by
      apply add_left_cancel (a := x+y)
      rw [t,double]
    rw [one_read a hx,one_read a hy,one_read a hz,hz',map_add]
    exact (checked _ _ _).1
  · rw [cycle_read a hx hy,cycle_read a hy hz,cycle_read a hz hx]
    exact (checked _ _ _).2

lemma edge_tile (hx : Dims 1 X) (hy : Dims 1 Y) (hz : Dims 1 Z)
    (e : Edge X Y Z) {p q r : Tile}
    (u : p ∈ tiles a X) (v : q ∈ tiles a Y) (w : r ∈ tiles a Z) : proper p q r = true := by
  have h := on_edge a hx hy hz e
  simp only [accepted,List.all_eq_true] at h
  exact h p u q v r w


lemma proper_path {p q r : Tile} (h : proper p q r = true) :
    compatible p.1 q.1 r.1 = true := by
  unfold proper at h
  by_cases e : same p.1 q.1 r.1 = true
  · simp [compatible,e]
  · rwa [ite_eq_right e] at h

def terminal (p : Path) : Prop :=
  p≠I ∧ p≠D false ∧ p≠D true ∧ p≠Q false ∧ p≠Q true

lemma terminal_free {p : Path} (h : terminal p) (hx : Dims 1 X) (hy : Dims 1 Y)
    (hz : Dims 1 Z) (u : group [p] a X) (v : group [p] a Y)
    (w : group [p] a Z) (e : Edge X Y Z) : False := by
  obtain ⟨x,hx',x'⟩ := u
  obtain ⟨y,hy',y'⟩ := v
  obtain ⟨z,hz',z'⟩ := w
  simp only [List.mem_singleton] at x' y' z'
  obtain ⟨b,c,d,f,g⟩ := h
  have he := edge_tile hx hy hz e hx' hy' hz'
  simp [proper,x',y',z',same,b,c,d,f,g] at he

lemma point_sum {m : ℕ} {p : Path} {f : Bit → Vector m}
    (test : ∀ x y z, proper (p,x) (p,y) (p,z) = true → f x+f y+f z=0)
    (hx : Dims 1 X) (hy : Dims 1 Y) (hz : Dims 1 Z)
    {i j k : Vector m} (u : tagged p f i a X) (v : tagged p f j a Y)
    (w : tagged p f k a Z) (e : Edge X Y Z) : i+j+k=0 := by
  obtain ⟨⟨b,x⟩,hu,hb,hx'⟩ := u
  obtain ⟨⟨c,y⟩,hv,hc,hy'⟩ := v
  obtain ⟨⟨d,z⟩,hw,hd,hz'⟩ := w
  change b=p at hb
  change c=p at hc
  change d=p at hd
  subst b c d
  rw [← hx',← hy',← hz']
  exact test x y z (edge_tile hx hy hz e hu hv hw)


def Fits {n : ℕ} (M : Model (Fin n)) (P : Fin n → List Path) : Prop :=
  ∀ i j k, ∀ a ∈ P i, ∀ b ∈ P j, ∀ c ∈ P k, compatible a b c = true → M.H i j k

variable {V : Global cap} {β : Type} {G : Model β} {s : Finset β} {L : β → Flag E}
  {w : β → ℝ} {t : ℝ} {l m r : List Path} {u v z' : ℝ}

lemma node (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) {n : ℕ} [Nonempty (Fin n)]
    (M : Model (Fin n)) (P : Fin n → List Path) (prices : Fin n → ℝ)
    (f : Fits M P) (sub : ∀ i, ∀ x ∈ P i, x ∈ l)
    (children : ∀ i, Mass V G L s w (group (P i)) (prices i)) :
    Mass V G L s w (group l) (M.price V prices) := by
  apply Mass.node M (fun i => group (P i)) prices hw children
  · rintro _ i _ _ ⟨x,hx,hx'⟩
    exact ⟨x,hx,sub i _ hx'⟩
  intro a i j k x y z hx hy hz u v w' e
  obtain ⟨p,hp,hp'⟩ := u
  obtain ⟨q,hq,hq'⟩ := v
  obtain ⟨r,hr,hr'⟩ := w'
  apply f i j k _ hp' _ hq' _ hr'
  rcases h.edges hx hy hz e with ⟨rfl,rfl⟩|g|g
  · exact diagonal _ _ p hp q hq r hr
  · exact proper_path (edge_tile (h.dims hx) (h.dims hy) (h.dims hz) g hp hq hr)
  · exact compatible_swap _ _ _ (proper_path
      (edge_tile (h.dims hx) (h.dims hz) (h.dims hy) g hp hr hq))


private lemma clipped (h : Mass V G L s w (group l) u) :
    Mass V G L s w (group l) (max u 0) := by
  rcases le_total 0 u with e|e
  · rwa [max_eq_left e]
  unfold Mass
  rw [max_eq_right e,zero_mul]
  exact mean_nonneg _ (fun _ => cost_nonneg _ _ _ _)

lemma plus (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i)
    (f : Fits (Layer.independent (Fin 2)) ![l,r])
    (hl : Mass V G L s w (group l) u) (hr : Mass V G L s w (group r) v) :
    Mass V G L s w (group (l ++ r)) (u+v) := by
  refine Mass.weaken
    (node h hw (Layer.independent (Fin 2)) ![l,r] ![max u 0,max v 0] f ?_ ?_) hw ?_
  · intro i; fin_cases i <;> simp <;> grind
  · intro i
    fin_cases i
    · exact clipped hl
    · exact clipped hr
  · rw [independent_price V _ (by intro i; fin_cases i <;> exact le_max_right _ _),
      Fin.sum_univ_two]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)

lemma three (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i)
    {M : Model (Fin 3)} (f : Fits M ![l,m,r])
    (hl : Mass V G L s w (group l) u) (hm : Mass V G L s w (group m) v)
    (hr : Mass V G L s w (group r) z') :
    Mass V G L s w (group (l ++ m ++ r)) (M.price V ![u,v,z']) := by
  apply node h hw M ![l,m,r] _ f
  · intro i; fin_cases i <;> simp <;> grind
  · intro i
    fin_cases i
    · exact hl
    · exact hm
    · exact hr

lemma threeA (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (f : Fits signed ![l,m,r])
    (hl : Mass V G L s w (group l) u) (hm : Mass V G L s w (group m) v)
    (hr : Mass V G L s w (group r) z') :
    Mass V G L s w (group (l ++ m ++ r)) (A V u v z') := three h hw f hl hm hr

lemma threeK (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (f : Fits ternary ![l,m,r])
    (hl : Mass V G L s w (group l) u) (hm : Mass V G L s w (group m) v)
    (hr : Mass V G L s w (group r) z') :
    Mass V G L s w (group (l ++ m ++ r)) (K V u v z') := three h hw f hl hm hr


lemma leafI (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (ht : Uniform E V 1 t) :
    Mass V G L s w (group [I]) (Points.price V 6 t /4096) := by
  rw [div_eq_inv_mul]
  apply Mass.points h hw ht (tagged I id)
  · exact fun _ _ _ _ e => tag_mem e
  · intro i j hj
    rw [tag_measure (h.dims hj),i_counts]; norm_num
  · exact fun _ _ _ _ _ u v => tag_unique u v
  · intro a i j k x y z hx hy hz
    exact point_sum (by simp [proper,same]) (h.dims hx) (h.dims hy) (h.dims hz)
  · norm_num

lemma leafD (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (side : Bool) :
    Mass V G L s w (group [D side]) (Points.price V 3 0/64) := by
  rw [div_eq_inv_mul]
  apply Mass.nonzero h hw (tagged (D side) psi)
  · exact fun _ _ _ _ e => tag_mem e
  · intro i hi j hj
    rw [tag_measure (h.dims hj),d_counts side i hi]; norm_num
  · exact fun _ _ _ _ _ u v => tag_unique u v
  · intro a i j k x y z hx hy hz
    exact point_sum (by cases side <;> simp [proper,same,D,I])
      (h.dims hx) (h.dims hy) (h.dims hz)
  · norm_num

lemma leafQ (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (side : Bool) :
    Mass V G L s w (group [Q side]) (Points.price V 5 0/2048) := by
  rw [div_eq_inv_mul]
  apply Mass.nonzero h hw (tagged (Q side) five)
  · exact fun _ _ _ _ e => tag_mem e
  · intro i hi j hj
    rw [tag_measure (h.dims hj),q_counts side i hi]; norm_num
  · exact fun _ _ _ _ _ u v => tag_unique u v
  · intro a i j k x y z hx hy hz
    exact point_sum (by cases side <;> norm_num [proper,same,Q,D,I])
      (h.dims hx) (h.dims hy) (h.dims hz)
  · norm_num


lemma leaf (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i)
    {p : Path} (e : terminal p) (eq : (count (visit p) : ℝ)/4096 = t) :
    Mass V G L s w (group [p]) t := by
  apply Mass.free V h hw
  · exact fun i hi => (group_measure (h.dims hi) p).trans eq
  · intro a i j k hi hj hk
    exact terminal_free e (h.dims hi) (h.dims hj) (h.dims hk)

lemma leafC (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) :
    Mass V G L s w (group [C]) (7/64) :=
  leaf V h hw (by unfold terminal; decide) (by rw [center_count]; norm_num)

lemma leafB₀ (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (side : Bool) :
    Mass V G L s w (group [B₀ side]) (3/32) :=
  leaf V h hw (by unfold terminal; cases side <;> decide)
    (by rw [(arm_counts side).1]; norm_num)

lemma leafB₁ (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (side : Bool) :
    Mass V G L s w (group [B₁ side]) (1/32) :=
  leaf V h hw (by unfold terminal; cases side <;> decide)
    (by rw [(arm_counts side).2.1]; norm_num)

lemma leafR (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (side : Bool) :
    Mass V G L s w (group [R side]) (1/8) :=
  leaf V h hw (by unfold terminal; cases side <;> decide)
    (by rw [(arm_counts side).2.2.1]; norm_num)

lemma leafT (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (side : Bool) :
    Mass V G L s w (group [T side]) (1/256) :=
  leaf V h hw (by unfold terminal; cases side <;> decide)
    (by rw [(arm_counts side).2.2.2]; norm_num)

end Shannon.Layer.Active.Rare


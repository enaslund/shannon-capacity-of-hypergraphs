module

public import Shannon.AxialIteration

@[expose] public section

/-!
# An extra ternary position after the translated pairs

When both shifts act on trit zero, all iterates use the same set of
suffixes. We price the starting graph on that restriction. Outside it,
two groups of independent suffixes and a ternary line give a second
block. The unused trit is free throughout this block.
-/

noncomputable section
namespace Shannon.Axial.Shadow
open Tensor Target Region
open scoped Classical NNReal

private def words : Fin 27 → Ternary.Word :=
  ![(31,0),(30,1),(19,12),(18,13),(11,20),(10,21),(7,24),(6,25),(26,4),(22,8),(14,16),(2,28),
    (25,6),(24,7),(21,10),(20,11),(13,18),(12,19),(1,30),(0,31),(28,2),(16,14),(8,22),(4,26),
    (0,0),(1,0),(0,1)]

private def bit (i : Fin 27) : Fin 2 := if i.val%12 < 8 then 1 else 0
private def trit (i : Fin 27) (j : Fin 5) := Ternary.digit (words i) (Fin.castLE (by decide) j)
private def edge (i j k : Fin 27) :=
  S2 (bit i) (bit j) (bit k) ∧ ∀ t, C3 (trit i t) (trit j t) (trit k t)

private def group (i : Fin 27) : Trit := Fin.ofNat _ (i.val/12)
private def hue (i : Fin 27) : Trit := Fin.ofNat _ (i.val%3)

set_option maxHeartbeats 7000000 in
private theorem triples : ∀ i j k, edge i j k → C3 (group i) (group j) (group k) ∧
    (group i = group j → group j = group k →
      if group i = 2 then C3 (hue i) (hue j) (hue k) else i=j ∧ j=k) := by
  unfold edge S2 C3
  decide +kernel

variable {v : ℝ} (V : Global cap)

private def suffix (v : ℝ) : Graph :=
  ⟨⟨Fin 27,edge,by unfold edge S2 C3; decide +kernel,fun i => if bit i = 0 then v.toNNReal else 1⟩,
    0,zero_lt_one⟩

private def pack (r : Fin 2) (j : Fin 12) : Fin 27 := ⟨12*r.val+j.val,by omega⟩
private def line (j : Trit) : Fin 27 := ⟨24+j.val,by omega⟩

private lemma arm (hv : 0 < v) (r : Fin 2) :
    Has V (host (suffix v)) (fun j => group j = r.castSucc) (8+4*v) := by
  let G : Graph := ⟨⟨Fin 12,fun i j k => i=j ∧ j=k,fun _ => ⟨rfl,rfl⟩,
    fun i => if i.val < 8 then 1 else v.toNNReal⟩,0,zero_lt_one⟩
  have e : ∀ i j, group (pack i j) = i.castSucc := by decide +kernel
  refine ⟨by positivity,G,?_,⟨pack r,e r,?_,?_⟩⟩
  · have z := V.code_bound G (by decide : 0 < 1) (fun i : Fin 12 => fun _ => i)
      (fun _ _ _ h => h 0)
    norm_num [G,Fin.sum_univ_succ,Real.coe_toNNReal _ hv.le] at z
    linarith
  · intro i j k h
    have w := (triples _ _ _ h).2 (by rw [e,e]) (by rw [e,e])
    rw [e,ite_eq_right (by fin_cases r <;> decide)] at w
    have inj : ∀ r, Function.Injective (pack r) := by unfold Function.Injective; decide +kernel
    exact ⟨inj r w.1,inj r w.2⟩
  · intro i
    change ((if bit (pack r i) = 0 then v.toNNReal else 1 : ℝ≥0) : ℝ) =
      ((if i.val < 8 then 1 else v.toNNReal : ℝ≥0) : ℝ)
    fin_cases r <;> fin_cases i <;> rfl

private lemma cap_mass (i : Trit) : cap.val.mass i = 1 := by
  fin_cases i <;> simp [cap,Model.graph]

private theorem price (hv : 0 < v) :
    K V (8+4*v) (8+4*v) (capacity C3) ≤ V.val (suffix v) := by
  refine Region.quotient ternary (D := host (suffix v)) (P := fun i x => group x = i) ?_
    (suffix v) id ?_ (by intros; assumption) (by intros; rfl)
  · intro i
    fin_cases i
    · exact arm V hv 0
    · exact arm V hv 1
    · refine ⟨by change 0 < capacity C3; linarith [one_le_capacity C3_diag],
        cap,(exact_cap V).ge,⟨line,by change ∀ i : Trit, group (line i) = 2; decide,?_,?_⟩⟩
      · intro i j k h
        change Trit at i j k
        have e : ∀ i, group (line i) = 2 := by decide
        have u : ∀ i, hue (line i) = i := by decide
        have w := (triples _ _ _ h).2 (by rw [e,e]) (by rw [e,e])
        rwa [e,ite_eq_left rfl,u,u,u] at w
      · intro i
        change Trit at i
        rw [cap_mass]
        change ((if bit (line i) = 0 then v.toNNReal else 1 : ℝ≥0) : ℝ) = _
        fin_cases i <;> rfl
  · rintro _ _ _ i j k rfl rfl rfl h
    exact (triples i j k h).1


/-- Encode the projected digit followed by the five constrained trits.
The mask records the suffixes completing a pair of new sites. -/
private def key (b : Fin 2) (x : Fin 5 → Trit) :=
  b.val * 243 + (x 0).val + 3*(x 1).val + 9*(x 2).val + 27*(x 3).val + 81*(x 4).val

private def outside (b : Fin 2) (x : Fin 5 → Trit) :=
  Nat.testBit
    0x39078039e390070381ff078e401f90780381c0ff80381ff00703fe3f1f8038fb8db1e30fb63b1d893b8c3ed88fb8db1d8ec49db1d893b63b1271389db1
    (key b x)

private theorem marked : ∀ i j b, S2 b (bit i) (bit j) →
    outside b (fun k => -(trit i k + trit j k)) = true := by
  unfold S2
  decide +kernel

private theorem clean : ∀ r ∈ Words.leaves, r.1 < 2 ∨ 1000 ≤ r.1 →
    ∀ w ∈ r.2, outside (Words.bit r.1) (fun k => Ternary.digit w k.succ.castSucc) = false := by
  decide +kernel

private def newSites (x : Base.Letter) :=
  ∃ i, x.1 = bit i ∧ ∀ t : Fin 5, x.2 t.succ = trit i t

private theorem separate {x y z : Base.Letter}
    (hx : Base.layer x) (hy : newSites y) (hz : newSites z) (h : (Base.graph v).val.H x y z) :
    False := by
  obtain ⟨r,hr,ha,hb,w,hw,e⟩ := hx
  obtain ⟨i,hi,ey⟩ := hy
  obtain ⟨j,hj,ez⟩ := hz
  have d : S2 x.1 y.1 z.1 := h.1
  rw [← hb,hi,hj] at d
  have f : (fun k : Fin 5 => Ternary.digit w k.succ.castSucc) =
      fun k => -(trit i k + trit j k) := by
    funext k
    have u : C3 (x.2 k.succ) (y.2 k.succ) (z.2 k.succ) := h.2 _
    rw [ey,ez] at u
    exact (e k).trans (eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact u))
  have a := clean r hr ha w hw
  rw [f,marked _ _ _ d] at a
  contradiction

private def prepend (x : Trit) (j : Fin 27) : Fin 6 → Trit := Fin.cons x (trit j)
private lemma tail (x : Trit) (i : Fin 27) (k : Fin 5) :
    prepend x i k.succ = trit i k := by simp [prepend]

private theorem free (hv : 0 < v) :
    Has V (host (Base.graph v)) newSites
      (capacity C3 * K V (8+4*v) (8+4*v) (capacity C3)) := by
  let Y := Signed.product cap (suffix v)
  have h := one_le_capacity C3_diag
  refine ⟨mul_pos (by linarith) (Base.terminal_pos V (by positivity)),Y,?_,
    ⟨fun i => (bit i.2,prepend i.1 i.2),?_,?_,?_⟩⟩
  · rw [V.multiply cap (suffix v) Y rfl,exact_cap]
    exact mul_le_mul_of_nonneg_left (price V hv) (by linarith)
  · exact fun i => ⟨i.2,rfl,fun t => tail i.1 i.2 t⟩
  · intro i j k h
    exact ⟨h.2 0,h.1,fun t => by
      have e : C3 (prepend i.1 i.2 t.succ) (prepend j.1 j.2 t.succ) (prepend k.1 k.2 t.succ) := h.2 t.succ
      erw [tail,tail,tail] at e
      exact e⟩
  · intro i
    change ((((Binary.sun v).val.mass (bit i.2)) * 1 : ℝ≥0) : ℝ) =
      ((cap.val.mass i.1 * (suffix v).val.mass i.2 : ℝ≥0) : ℝ)
    erw [cap_mass,one_mul,mul_one]
    rfl


private lemma restrict {G : Graph} {p : Role → ℝ} (R : Supports G)
    (hp : Priced R V p) (q : G.val.Letter → Prop)
    (hq : ∀ i a x, R.part i a x → q x) :
    ∃ h, Fit V h p ∧ Has V (host G) q h := by
  obtain ⟨w,hw⟩ : ∃ x, q x ∧ 0 < G.val.mass x := by
    obtain ⟨_,X,_,⟨F⟩⟩ := hp 0 0
    obtain ⟨i,hi⟩ := X.property
    exact ⟨F.f i,hq _ _ _ (F.member i),NNReal.coe_pos.mp
      ((F.wt i).symm ▸ NNReal.coe_pos.mpr hi : 0 < (host G).w _)⟩
  let Y : Graph := ⟨⟨Subtype q,fun a b c => G.val.H a b c,fun x => G.val.diag x,
    fun a => G.val.mass a⟩,⟨w,hw.1⟩,hw.2⟩
  let C : Supports Y := ⟨fun i a x => R.part i a x.val,fun hx hy hz h => R.test hx hy hz h⟩
  refine ⟨V.val Y,⟨Y,C,?_,le_rfl⟩,
    V.pos Y,Y,le_rfl,⟨Subtype.val,Subtype.property,fun _ _ _ h => h,fun _ => rfl⟩⟩
  intro i a
  obtain ⟨h,X,g,⟨F⟩⟩ := hp i a
  exact ⟨h,X,g,⟨fun x => ⟨F.f x,hq _ _ _ (F.member x)⟩,F.member,F.lift,F.wt⟩⟩

private theorem rotate {x y z} (h : (Base.graph v).val.H x y z) :
    (Base.graph v).val.H y z x := by
  exact ⟨(show ∀ i j k, S2 i j k → S2 j k i by unfold S2; decide) _ _ _ h.1,
    fun i => (show ∀ i j k, C3 i j k → C3 j k i by unfold C3; decide) _ _ _ (h.2 i)⟩

theorem start (t : Contact V) :
    ∃ h, 0 < h ∧ Fit V h (Base.folded V t.v) ∧
      S V h (capacity C3 * K V (8+4*t.v) (8+4*t.v) (capacity C3)) ≤ capacity C3 ^ 6 / t.y := by
  obtain ⟨R,hp,hq⟩ := Base.folded_start t.vp V
  obtain ⟨h,hf,hl⟩ := restrict V R hp Base.layer hq
  refine ⟨h,hl.pos,hf,?_⟩
  have hy := free V t.vp
  have g := Region.pair (s := true) (r := fun _ => True) hl hy
    (fun _ _ => trivial) (fun _ _ => trivial) (by
      intro i j k x y z hx hy hz e
      fin_cases i <;> fin_cases j <;> fin_cases k
      all_goals first
        | solve | norm_num [split,S2]
        | exact (separate (v := t.v) hx hy hz e).elim
        | exact (separate (v := t.v) hy hz hx (rotate (v := t.v) e)).elim
        | exact (separate (v := t.v) hz hx hy (rotate (v := t.v) (rotate (v := t.v) e))).elim)
  rw [ordered_value V _ _ hy.pos]
  exact (g.bound (Base.graph t.v) id (by intros; assumption) (by intros; rfl)).trans (Base.cost V t)

end Shannon.Axial.Shadow

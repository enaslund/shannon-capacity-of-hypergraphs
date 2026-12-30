module

public import Shannon.ProjectiveSplit

@[expose] public section

/-! # Prices of the two parts of a projected arm -/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {T : Graph} (V : Global T) {E : Type} [AddCommGroup E]
  {x y z : Label (Plane E)} {i : F}

private lemma ll (a : low i x) (b : low i y) (c : low i z) (e : link x y z) :
    x.2.2.2 + y.2.2.2 + z.2.2.2 = 0 := by
  rcases e with ⟨_,_,d⟩|t|t
  · rcases d with d|d
    · exact congrArg (fun u : Plane E => u.2.2) d
    exact congrArg (fun u : Plane E => u.2.2) (d.trans a.1)
  · exact (a.next t.1 (congrArg (fun u : Plane E => u.2.2) b.1)).elim
  · exact (a.next t.1 (congrArg (fun u : Plane E => u.2.2) c.1)).elim

variable [Module F E]

private lemma apart (a : high i x) (b : low i y) (c : side i z) (e : (flags _).H x y z) :
    False := by
  have ne : x.1 ≠ y.1 := fun t => a.off (congrArg (fun u : Plane E => u.2.2) (t.trans b.1))
  rcases e with ⟨rfl,rfl⟩|⟨t,_⟩|t|t
  · exact ne rfl
  · exact ne t
  · exact a.no_low b t.1
  · exact c.elim (fun h => h.no_low b t.2.1) (fun h => a.no_low h t.1)

omit [Module F E] in
private lemma rev (e : (flags _).H x y z) : (flags _).H x z y := by
  rcases e with ⟨rfl,rfl⟩|⟨a,b,u⟩|t|t
  · exact (flags _).diag _
  · exact .inr (.inl ⟨b,a,by rwa [add_right_comm]⟩)
  · exact .inr (.inr (.inr t))
  · exact .inr (.inr (.inl t))

variable (E) [Fintype E]

def domain := Finset.univ.filter (valid (E := E))
def rays := value V (flags _) (domain E)

private def rise (i : F) (u : F × E) (j : F) : Plane E := (u.1+i*j,j,u.2)

private lemma high_value (i : F) : 4 * rays V E ≤
    value V (flags _) (Finset.univ.filter (high (E := E) i)) := by
  let f := Prod.map (down (E := E) i) (down (E := E) i)
  let e (u : Label (F × E)) (k : F × F) := (rise E i u.1 k.1, rise E i u.2 k.2)
  have l (u : Label (F × E)) (k : F × F) : f (e u k) = u := by
    simp [e,rise,f,down,add_assoc,double]
  have h := lift V (flags _) (flags _) (Finset.univ.filter (high (E := E) i)) (domain E) f e
    (fun _ _ _ _ d => congrArg (fun x : Label (Plane E) => (x.1.2.1,x.2.2.1)) d)
    (by
      intro u hu k
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,l u k⟩
      change valid (f (e u k))
      rw [l]
      exact (Finset.mem_filter.mp hu).2)
    (by
      rintro a b c _ _ _ (⟨rfl,rfl⟩|t)
      · exact (flags _).diag _
      · exact .inr (t.map (down i)))
    (by
      rintro a b c ha _ _ (d|t) p q
      · exact d
      have g : distinct (f a) := (show high i a from (Finset.mem_filter.mp ha).2).2
      have u : link (f a) (f b) (f c) := t.map (down i)
      rw [← q,← p] at u
      exact (g.irrefl u).elim)
  simpa [rays,Fintype.card_prod,show Fintype.card F = 2 from ZMod.card 2] using h

private lemma low_value (i : F) : 4 * points V E ≤
    value V (flags _) (Finset.univ.filter (low (E := E) i)) := by
  let f (x : Label (Plane E)) := x.2.2.2
  let e (u : E) (k : F × F) : Label (Plane E) := (ray i,k.1,k.2,u)
  have h := lift V (flags _) (point E) (Finset.univ.filter (low (E := E) i)) (nz E) f e
    (fun _ _ _ _ d => congrArg (fun x : Label (Plane E) => (x.2.1,x.2.2.1)) d)
    (by intro u hu k; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(in_nz E).mp hu⟩,rfl⟩)
    (by
      rintro a b c ha hb hc (⟨rfl,rfl⟩|t)
      · exact (point _).diag _
      exact .inr (ll (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (Finset.mem_filter.mp hc).2 t))
    (by
      rintro a b c ha hb hc (d|t) p q
      · exact d
      have A := (Finset.mem_filter.mp ha).2
      have u : f a + f b + f c = 0 :=
        ll A (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2 t
      rw [←q,←p,double,zero_add] at u
      exact (A.2 u).elim)
  simpa [points,Fintype.card_prod,show Fintype.card F = 2 from ZMod.card 2] using h

private lemma arm_value (i : F) : 4*rays V E+4*points V E ≤
    value V (flags _) (Finset.univ.filter (side (E := E) i)) := by
  let t (j : Fin 2) := Finset.univ.filter (![high i,low i] j : Label (Plane E) → Prop)
  let p := ![4*rays V E,4*points V E]
  have nn (a : Fin 2) : 0 ≤ p a := by
    fin_cases a <;> simp only [p,
      points,rays,value] <;> exact mul_nonneg (by norm_num) (cost_nonneg _ _ _ _)
  have id : (independent _).price V p = 4*rays V E+4*points V E := by
    rw [independent_price V p nn,Fin.sum_univ_two]
    rfl
  rw [← id]
  apply quotient V _ (fun _ => 1) _ _ t _ (fun _ => zero_le_one)
  · intro j x hx
    apply Finset.mem_filter.mpr
    have q := (Finset.mem_filter.mp hx).2
    refine ⟨Finset.mem_univ _,?_⟩
    fin_cases j
    · exact .inl q
    · exact .inr q
  · intro a b c x y z hx hy hz e
    have a' := (Finset.mem_filter.mp hx).2
    have b' := (Finset.mem_filter.mp hy).2
    have c' := (Finset.mem_filter.mp hz).2
    have eq {a b : Fin 2} {x y z : Label (Plane E)} (h : x ∈ t a) (g : y ∈ t b)
        (u : side i z) (r : (flags _).H x y z) : a=b := by
      have v := (Finset.mem_filter.mp h).2
      have w := (Finset.mem_filter.mp g).2
      fin_cases a <;> fin_cases b
      · rfl
      · exact (apart v w u r).elim
      · exact (apart w v u (rev (flags_rotate r))).elim
      · rfl
    exact ⟨eq hx hy (by fin_cases c; exact .inl c'; exact .inr c') e,
      eq hy hz (by fin_cases a; exact .inl a'; exact .inr a') (flags_rotate e)⟩
  · intro j
    fin_cases j
    · exact high_value V E i
    · exact low_value V E i

omit [Module F E] in
private lemma center_value : 4 ≤
    value V (flags _) (Finset.univ.filter (center (E := E))) := by
  let e (k : F × F) : Label (Plane E) := (ray k.1,1+k.1*k.2,k.2,0)
  have h : ∀ k, center (e k) := by
    rintro ⟨a,b⟩
    simp [e,center,valid,distinct,ray]
    revert a b
    decide
  have b := count V (flags _) (Finset.univ.filter (center (E := E))) e
    (fun _ _ u => congrArg (fun x : Label (Plane E) => (x.1.1,x.2.2.1)) u)
    (fun k => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h k⟩) (fun _ _ _ x y z =>
      isolated (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2 (Finset.mem_filter.mp z).2)
  simpa [Fintype.card_prod,show Fintype.card F = 2 from ZMod.card 2] using b

lemma ray_step : let u := 4*rays V E+4*points V E
    A V 4 u u ≤ rays V (F × E) := by
  intro u
  apply quotient V _ (fun _ => 1) signed _ (fun i => Finset.univ.filter (part (E := E) i))
    _ (fun _ => zero_le_one)
  · exact fun _ _ h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,part.valid (Finset.mem_filter.mp h).2⟩
  · exact fun _ _ _ _ _ _ x y z => project (Finset.mem_filter.mp x).2
      (Finset.mem_filter.mp y).2 (Finset.mem_filter.mp z).2
  · intro j
    fin_cases j
    · exact center_value V E
    · exact arm_value V E 0
    · exact arm_value V E 1

end Shannon.Layer.Active.Projective

module

public import Shannon.AxialIteration

@[expose] public section

/-!
# A weighted ternary position in the two-direction construction

Restore the doubled bit to a pair of trits. Replace this coordinate by its
sum with the four coordinates fixed by both translations. This change of
basis preserves zero sums. The weight of the zero class can now vary,
while the translations still preserve every weight.

After deleting the tips, the two ordinary blocks each have 52 of their 192
sites in the zero class. The marked blocks each have 28 of 160. All twelve
sites of the center are outside it. We reuse the pair-completion checks on
the projected words.
-/

noncomputable section
namespace Shannon.Axial.Polar
open Tensor Target Region
open scoped NNReal
open Words (bit crossing leaves)
open Base (Listed)

abbrev Letter := Trit × (Fin 6 → Trit)

private def other (x : Fin 6 → Trit) := x 2 + x 3 + x 4 + x 5

/-- Add two so that the zero class gets the last of the three weights. -/
private def original (x : Letter) := x.1 - other x.2 - 2

private def fold (t : Trit) : Fin 2 := if t = 0 then 1 else 0

private def project (x : Letter) : Base.Letter := (fold (original x),x.2)

private def weak (x y z : Letter) := C3 x.1 y.1 z.1 ∧ ∀ i, C3 (x.2 i) (y.2 i) (z.2 i)

private lemma trits {x y z} (h : weak x y z) : C3 (original x) (original y) (original z) := by
  unfold weak C3 at h
  have e : other x.2 + other y.2 + other z.2 = 0 := by
    unfold other
    calc
      _ = (x.2 2+y.2 2+z.2 2) + (x.2 3+y.2 3+z.2 3) +
          (x.2 4+y.2 4+z.2 4) + (x.2 5+y.2 5+z.2 5) := by abel
      _ = 0 := by rw [h.2 2,h.2 3,
                       h.2 4,h.2 5]; rfl
  unfold C3 original
  calc
    _ = x.1+y.1+z.1 - (other x.2 + other y.2 + other z.2) - (2+2+2) := by abel
    _ = 0 := by rw [h.1,e]; rfl

private lemma binary {x y z} (h : weak x y z) :
    S2 (project x).1 (project y).1 (project z).1 := by
  exact (show ∀ i j k, C3 i j k → S2 (fold i) (fold j) (fold k) by
    unfold S2 C3 fold; decide) _ _ _ (trits h)

variable {a b : ℝ} (ha : 0 < a) (b : ℝ)
private def grid (ha : 0 < a) (b : ℝ) :=
  Signed.product (ternary.graph ![a,a,b] ⟨0,ha⟩) (Seven.power 6)

private def supports : Supports (grid ha b) where
  part i d x := Base.barePart (restrict i) d (project x)
  test := fun hx hy hz h =>
    allow_restrict _ _ _ _ (Base.bare_test hx hy hz ⟨binary h,h.2⟩)

/-- A list with all readings diagonal contributes the sum of its weights. -/
private lemma independent {α : Type} {G : Graph} {f : α → G.val.Letter}
    {l : List α} {p : G.val.Letter → Prop} (V : Global cap)
    (hn : l.Nodup) (hl : ∀ x ∈ l, p (f x))
    (hd : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, G.val.H (f x) (f y) (f z) → x=y ∧ y=z)
    (h : 0 < (l.map fun x => (G.val.mass (f x) : ℝ)).sum) :
    Has V (host G) p (l.map fun x => (G.val.mass (f x) : ℝ)).sum := by
  let t (i : Fin l.length) := f (l.get i)
  have e : (l.map fun x => (G.val.mass (f x) : ℝ)).sum = ∑ i, (G.val.mass (t i) : ℝ) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (by
      simpa only [List.map_ofFn,t,Function.comp_def] using
        (congrArg (List.map fun x => (G.val.mass (f x) : ℝ)) (List.ofFn_get l)).symm)
  rw [e] at h ⊢
  obtain ⟨i,hi⟩ : ∃ i, 0 < (G.val.mass (t i) : ℝ) := by
    by_contra! he
    exact h.not_ge (Finset.sum_nonpos fun i _ => he i)
  let X : Graph :=
    ⟨⟨Fin l.length,fun i j k => G.val.H (t i) (t j) (t k),fun _ => G.val.diag _,
        fun i => G.val.mass (t i)⟩,i,NNReal.coe_pos.mp hi⟩
  refine ⟨h,X,?_,⟨t,fun i => hl _ (l.get_mem i),fun _ _ _ e => e,fun _ => rfl⟩⟩
  have hc : IsCode X.val.H (fun i : Fin l.length => fun _ : Fin 1 => i) := by
    intro i j k hh
    obtain ⟨e₁,e₂⟩ := hd _ (l.get_mem i) _ (l.get_mem j) _ (l.get_mem k) (hh 0)
    exact ⟨List.nodup_iff_injective_get.mp hn e₁,List.nodup_iff_injective_get.mp hn e₂⟩
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]
    using V.code_bound X (by decide : 0 < 1) _ hc

private abbrev Site := ℕ × Ternary.Word × Trit

private def sites (l : List ℕ) : List Site :=
  leaves.flatMap fun r => if r.1 ∈ l then r.2.flatMap fun w =>
    (if bit r.1 = 0 then [1,2] else [0] : List Trit).map (fun t => (r.1,w,t))
    else []

private def letter (s : Site) : Letter :=
  let x := Base.point s.2.1
  (s.2.2 + other x + 2, x)

private lemma listed {l : List ℕ} {s : Site} (hs : s ∈ sites l) :
    s.1 ∈ l ∧ Listed s.1 s.2.1 ∧ project (letter s) = (bit s.1,Base.point s.2.1) := by
  obtain ⟨⟨i,xs⟩,hx,h⟩ := List.mem_flatMap.mp hs
  split at h
  next hi =>
    obtain ⟨w,hw,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ht
    refine ⟨hi,⟨xs,hx,hw⟩,Prod.ext ?_ rfl⟩
    change fold (t + other (Base.point w) + 2 - other (Base.point w) - 2) = bit i
    rw [show ∀ a b : Trit, a + b + 2 - b - 2 = a by decide]
    exact (show ∀ (u : Fin 2), ∀ d ∈ (if u = 0 then [1,2] else [0] : List Trit), fold d = u by
      decide) _ _ ht'
  · contradiction

private lemma read {l m n : List ℕ} {r s t : Site}
    (hr : r ∈ sites l) (hs : s ∈ sites m) (ht : t ∈ sites n)
    (h : weak (letter r) (letter s) (letter t)) :
    crossing r.1 s.1 t.1 = true ∨ (r=s ∧ s=t) := by
  obtain ⟨_,hx,ex⟩ := listed hr
  obtain ⟨_,hy,ey⟩ := listed hs
  obtain ⟨_,hz,ez⟩ := listed ht
  have hw : (Base.graph 1).val.H (project (letter r)) (project (letter s))
      (project (letter t)) := ⟨binary h,h.2⟩
  rw [ex,ey,ez] at hw
  rcases Base.checked hx hy hz hw.1 hw.2 with hc|⟨e₁,e₂,e₃,e₄⟩
  · exact Or.inl hc
  have hd (u : Site) : original (letter u) = u.2.2 := by
    simp only [original,letter]; abel
  have e : C3 r.2.2 s.2.2 t.2.2 := by simpa only [hd] using trits h
  have f : fold r.2.2 = bit r.1 := by rw [← hd r]; exact congrArg Prod.fst ex
  have g : fold s.2.2 = bit s.1 := by rw [← hd s]; exact congrArg Prod.fst ey
  have k : fold t.2.2 = bit t.1 := by rw [← hd t]; exact congrArg Prod.fst ez
  obtain ⟨e₅,e₆⟩ :=
    (show ∀ i j k, C3 i j k → fold i = fold j → fold j = fold k → i=j ∧ j=k by
      unfold fold C3; decide) _ _ _ e (by rw [f,g,e₁]) (by rw [g,k,e₂])
  exact Or.inr ⟨Prod.ext e₁ (Prod.ext e₃ e₅),Prod.ext e₂ (Prod.ext e₄ e₆)⟩

private def Count (l : List ℕ) (u v : ℕ) :=
  (sites l).Nodup ∧
    ((sites l).filter fun s => decide ((letter s).1 = 2)).length = v ∧
    ((sites l).filter fun s => decide (¬ (letter s).1 = 2)).length = u ∧
    ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, crossing i j k = false

private def slice (l : List ℕ) (x : Letter) := ∃ s ∈ sites l, x = letter s

variable {b} (hb : 0 < b) (V : Global cap)

include hb in
private theorem value {l : List ℕ} {u v : ℕ} (c : Count l u v) (hu : 0 < u) :
    Has V (host (grid ha b)) (slice l) (u*a + v*b) := by
  have wt : (fun s => ((grid ha b).val.mass (letter s) : ℝ)) =
      fun s => if (letter s).1 = 2 then b else a := by
    funext s
    change (((![a,a,b] (letter s).1).toNNReal * 1 : ℝ≥0) : ℝ) = _
    generalize (letter s).1 = t
    fin_cases t <;> simp [Real.coe_toNNReal _ ha.le,Real.coe_toNNReal _ hb.le]
  obtain ⟨hn,hv,hu',hc⟩ := c
  have e : ((sites l).map fun s => ((grid ha b).val.mass (letter s) : ℝ)).sum =
      u*a + v*b := by
    rw [wt,List.sum_map_ite (fun s => (letter s).1 = 2) (fun _ => b) (fun _ => a)]
    simp only [List.map_const',List.sum_replicate,hu',hv,nsmul_eq_mul,add_comm]
  have hp : 0 < (u:ℝ)*a + v*b := by positivity
  rw [← e] at hp ⊢
  refine independent V hn (fun s hs => ⟨s,hs,rfl⟩) ?_ hp
  intro r hr s hs t ht h
  exact (read hr hs ht h).resolve_left (by
    rw [hc _ (listed hr).1 _ (listed hs).1 _ (listed ht).1]; decide)

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private theorem center_count : Count [0,1] 12 0 := by
  unfold Count
  decide +kernel

private theorem arm_counts : ∀ j ∈ [1000,2000],
    Count (Base.core j) 140 52 ∧ Count (Base.heavy (j+100)) 132 28 ∧
    FiniteTree.Fits crossing ordered ![Base.core j,Base.heavy (j+100)] := by
  unfold Count FiniteTree.Fits ordered S2
  decide +kernel


private lemma widen {l m : List ℕ} {x} (h : slice l x) (h' : ∀ i ∈ l, i ∈ m) : slice m x := by
  obtain ⟨s,hs,rfl⟩ := h
  refine ⟨s,?_,rfl⟩
  obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hs
  refine List.mem_flatMap.mpr ⟨r,hr,?_⟩
  split at hm
  next he => rwa [ite_eq_left (h' _ he)]
  · contradiction

include hb in
private theorem arm (j : ℕ) (hj : j ∈ [1000,2000]) :
    Has V (host (grid ha b)) (slice (Base.core j ++ Base.heavy (j+100)))
      (S V (140*a + 52*b) (132*a + 28*b)) := by
  obtain ⟨hu,hm,hf⟩ := arm_counts j hj
  have u := value ha hb V hu (by decide)
  have m := value ha hb V hm (by decide)
  norm_num at u m
  rw [ordered_value V _ _ (by positivity)]
  refine pair (s := true) u m
    (fun _ h => widen h (by simp; grind)) (fun _ h => widen h (by simp; grind)) ?_
  intro i k l
  have e (d : Fin 2) : ![slice (Base.core j),slice (Base.heavy (j+100))] d =
      slice (![Base.core j,Base.heavy (j+100)] d) := by fin_cases d <;> rfl
  erw [e,e,e]
  rintro _ _ _ ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩ h
  apply hf i k l _ (listed hr).1 _ (listed hs).1 _ (listed ht).1
  exact (read hr hs ht h).imp_right (fun ⟨p,q⟩ => ⟨congrArg Prod.fst p,congrArg Prod.fst q⟩)

private def translate (d : Shift) (x : Letter) : Letter := (x.1,Base.move d x.2)

private lemma translate_weak (d : Shift) (x y z : Letter)
    (h : weak (translate d x) (translate d y) (translate d z)) : weak x y z := by
  refine ⟨h.1,fun i => ?_⟩
  exact (show ∀ a b c u, C3 (a+u) (b+u) (c+u) → C3 a b c by
    unfold C3; decide) _ _ _ _ (h.2 i)

private lemma move {i : Role} (d : Shift) {w}
    (h : Has V (host (grid ha b)) (slice (Base.bare (restrict i))) w) :
    Has V (host (grid ha b)) ((supports ha b).part i d) w := by
  refine h.embed (translate d) ?_ (fun x y z _ _ _ => translate_weak d x y z) (by intros; rfl)
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨hi,hw,e⟩ := listed hs
  refine ⟨_,hi,_,hw,Prod.ext ?_ rfl⟩
  have eq : other (Base.move d (letter s).2) = other (letter s).2 := by simp [other,Base.move]
  change fold ((letter s).1 - other (Base.move d (letter s).2) - 2) = _
  rw [eq]
  exact congrArg Prod.fst e

include ha hb in
/-- One weighted coordinate pays for an ordered quotient and the common continuation. -/
theorem bound : S V (140*a+52*b) (132*a+28*b) + 12*a*tail V ≤ K V a a b * capacity C3 ^ 6 := by
  let r := S V (140*a+52*b) (132*a+28*b)
  let p : Role → ℝ := ![12*a,r,r,r,r,r,r]
  have h : Fit V (K V a a b * capacity C3 ^ 6) p := by
    refine ⟨_,supports ha b,?_,?_⟩
    · intro i d
      apply move ha V d
      have m := value ha hb V center_count (by decide)
      norm_num at m
      have u := arm ha hb V 1000 (by decide)
      have v := arm ha hb V 2000 (by decide)
      fin_cases i
      · exact m
      · exact u
      · exact u
      · exact u
      · exact v
      · exact v
      · exact v
    · rw [grid,V.multiply _ _ _ rfl,K,ternary.eq V ⟨0,ha⟩]
      exact mul_le_mul_of_nonneg_left (Seven.power_bound V 6) (V.pos _).le
  have hx : (r+r)/2 + 12*a*tail V ≤ _ := h.close
  rwa [add_self_div_two] at hx

end Shannon.Axial.Polar

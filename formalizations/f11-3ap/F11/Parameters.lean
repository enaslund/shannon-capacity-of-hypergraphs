module

public import F11.TemplateTests

/-!
# The three line-parameter inequalities

Starting with empty nested lists, one step adds 22 boxes, each with
all previous trailing positions free. A common valuation lets us
use the supremum of the resulting normalized sums.
-/

@[expose] public section
noncomputable section
namespace Shannon.F11.Sites
open Source

variable {p : Layers}

private lemma fits_trans {u v w : Box} (h : Fits u v) (k : Fits v w) : Fits u w := by
  induction h generalizing w with
  | nil => exact k
  | cons h _ ih =>
    obtain ⟨_,_,ha,ht,rfl⟩ := List.forall₂_cons_left_iff.mp k
    exact .cons (Finset.Subset.trans h ha) (ih ht)

lemma contained (hp : Valid p) {l : List Entry} {s : Box} (h : Inside l s) :
    ∀ a ∈ p.expand l, Fits (axes a) (s ++ pad p.depth) := by
  intro a ha
  obtain ⟨e,he,hb⟩ := List.mem_flatMap.mp ha
  obtain ⟨b,ht,rfl⟩ := List.mem_map.mp hb
  exact fits_trans (projected hp e ht) (List.rel_append (h e he) (List.forall₂_refl _))

def step (p : Layers) : Layers :=
  ⟨p.depth + 1,p.expand level0,p.expand level1,p.expand level4⟩

private lemma valid_of_phases
    (h : ∀ s : Source, s = .v0 ∨ s = .v1 ∨ s = .v4 →
      (∀ a ∈ p.get s, Fits (axes a) ((front s).toFinset :: pad p.depth)) ∧
      Safe points (p.get s) (p.later s)) : Valid p := by
  constructor
  · intro s
    cases s with
    | fix d =>
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      simp only [axes,front,List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
      exact List.forall₂_refl _
    | _ => exact (h _ (by simp)).1
  · intro s
    cases s with
    | fix d =>
      intro b r hr a ha c hc
      have := hr.length_le
      simp [Layers.get] at this
      simp [Layers.later,this] at hc
    | _ => exact (h _ (by simp)).2

lemma valid_step (hp : Valid p) : Valid (step p) := by
  apply valid_of_phases
  rintro s (rfl|rfl|rfl)
  · refine ⟨?_,?_⟩
    · simpa only [pad,List.replicate_succ,step,Layers.get,List.cons_append,List.nil_append]
        using contained hp zero_in
    · simpa only [step,Layers.get,Layers.later,Layers.expand,List.flatMap_append]
        using expand_safe hp zero_test
  · refine ⟨?_,expand_safe hp one_test⟩
    simpa only [pad,List.replicate_succ,step,Layers.get,List.cons_append,List.nil_append]
      using contained hp one_in
  · refine ⟨?_,expand_safe hp four_test⟩
    simpa only [pad,List.replicate_succ,step,Layers.get,List.cons_append,List.nil_append]
      using contained hp four_in

def layers : ℕ → Layers
  | 0 => ⟨0,[],[],[]⟩
  | m+1 => step (layers m)

lemma valid (m : ℕ) : Valid (layers m) := by
  induction m with
  | zero =>
    apply valid_of_phases
    rintro s (rfl|rfl|rfl) <;> simp [layers,Layers.get,Safe]
  | succ _ ih => exact valid_step ih

variable (V : Prices)

def total (l : List Cell) := (l.map fun c => size V (points c)).sum

/-- Erase fixed digits. Only the free alphabets and the phase affect value. -/
abbrev Output := Source × List ℕ

def out (e : Entry) : Output :=
  (match e.1 with | fix _ => fix 0 | s => s, e.2.after.filter (· ≥ 11))

def weight (p : Layers) (o : Output) :=
  ((o.2.map alphabet).map (price V)).prod * total V (p.get o.1)

private lemma fixed {i : ℕ} (h : i < 11) : price V (alphabet i) = 1 := by
  have e : digits i = [(i : F)] := by unfold digits; split <;> first | rfl | omega
  simp [price,alphabet,e]

@[simp] lemma total_fix (p : Layers) (x : ℕ) :
    total V (p.get (fix x)) = price V B ^ p.depth := by
  simp [total,Layers.get,points,axes,size_space,pad,price]

private lemma inserted (p : Layers) (e : Entry) :
    total V ((p.get e.1).map (insertAt e.2)) = weight V p (out e) := by
  have aux (l : List ℕ) : (((l.filter (· ≥ 11)).map alphabet).map (price V)).prod =
      ((l.map alphabet).map (price V)).prod := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.filter_cons]
      split
      · rw [List.map_cons,List.map_cons,List.prod_cons,ih,List.map_cons,List.map_cons,List.prod_cons]
      · rename_i h
        simp at h
        rw [ih,List.map_cons,List.map_cons,List.prod_cons,fixed V h,one_mul]
  have he : total V (p.get (out e).1) = total V (p.get e.1) := by
    unfold out
    cases e.1 <;> simp
  rw [weight,he]
  change _ = ((((e.2.after.filter (· ≥ 11)).map alphabet).map (price V)).prod * _)
  rw [aux,total,total,List.map_map,← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  cases h : e.2.before <;> simp [Function.comp_def,insertAt,h,points,axes,price]

lemma tally {l : List Entry} {t : List Output} (p : Layers) (h : (l.map out).Perm t) :
    total V (p.expand l) = (t.map (weight V p)).sum := by
  rw [← (h.map (weight V p)).sum_eq]
  clear h
  induction l with
  | nil => rfl
  | cons e r ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,← ih,← inserted]
    simp only [total,Layers.expand,List.flatMap_cons,List.map_append,List.sum_append]

lemma packed (hp : Valid p) {l : List Entry} {s : Box} (hin : Inside l s) (ht : Test l []) :
    total V (p.expand l) ≤ (s.map (price V)).prod * price V B ^ p.depth := by
  have sub : cover points (p.expand l) ⊆ space (s ++ pad p.depth) := by
    intro w hw
    obtain ⟨a,ha,h⟩ := (mem_cover _).mp hw
    exact space_mono (contained hp hin _ ha) h
  refine (ordered_sum V _ (expand_safe hp ht)).trans
    ((value_mono V wordModel sub).trans_eq ?_)
  change size V _ = _
  simp [pad]

def grouped (r : List ℕ) : List Output := [(.v0,r),(.v1,r),(.v4,r)]
def plain (n : ℕ) (r : List ℕ) : List Output := List.replicate n (fix 0,r)

def nested (p : Layers) : ℝ := total V p.zero + total V p.one + total V p.four

@[simp] lemma plain_total (p : Layers) (n : ℕ) (l : List ℕ) :
    ((plain n l).map (weight V p)).sum =
      n * (((l.map alphabet).map (price V)).prod * price V B ^ p.depth) := by
  simp [plain,weight,nsmul_eq_mul]

@[simp] lemma grouped_total (p : Layers) (l : List ℕ) :
    ((grouped l).map (weight V p)).sum =
      ((l.map alphabet).map (price V)).prod * nested V p := by
  simp [grouped,weight,Layers.get,nested,mul_add,add_assoc]

lemma more (p : Layers) :
    nested V (step p) = 22 * price V B ^ p.depth + nested V p := by
  have h : ((level0 ++ level1 ++ level4).map out).Perm (plain 22 [] ++ grouped []) :=
    by decide +kernel
  have e := tally V p h
  have u : total V (p.expand (level0 ++ level1 ++ level4)) = nested V (step p) := by
    simp [total,nested,step,Layers.expand,add_assoc]
  rw [u] at e
  rw [e]
  simp

lemma ab (hp : Valid p) :
    (24 + price V B) * price V B ^ p.depth + 2 * nested V p ≤
      price V A * price V B * price V B ^ p.depth := by
  have h : (ruleAB.map out).Perm (plain 24 [] ++ plain 1 [11] ++ grouped [] ++ grouped []) :=
    by decide +kernel
  have g := packed V hp ab_in ab_test
  rw [tally V p h] at g
  norm_num [B] at g ⊢
  linear_combination g

lemma abd (hp : Valid p) :
    (35 + (23 + price V B) * price V D) * price V B ^ p.depth + price V D * nested V p ≤
      price V A * price V B * price V D * price V B ^ p.depth := by
  have h : (ruleABD.map out).Perm
      (plain 35 [] ++ plain 23 [12] ++ plain 1 [11,12] ++ grouped [12]) := by decide +kernel
  have g := packed V hp abd_in abd_test
  rw [tally V p h] at g
  norm_num [B,D] at g ⊢
  linear_combination g

set_option maxHeartbeats 1000000 in
lemma aabb (hp : Valid p) :
    (43 + 203 * price V B + 4 * price V B ^ 2) * price V B ^ p.depth +
      2 * (1 + price V B) * nested V p ≤ (price V A)^2 * (price V B)^2 * price V B ^ p.depth := by
  have h : (ruleAABB.map out).Perm (plain 43 [] ++ plain 203 [11] ++ plain 4 [11,11] ++
      grouped [] ++ grouped [] ++ grouped [11] ++ grouped [11]) := by decide +kernel
  have g := packed V hp aabb_in aabb_test
  rw [tally V p h] at g
  norm_num [B] at g ⊢
  linear_combination g

end Shannon.F11.Sites

namespace Shannon.F11

/-- The four comparisons used by the final arithmetic certificate. -/
structure Laws (a b d r : ℝ) : Prop where
  pa : 0 < a
  pb : 0 < b
  pd : 0 < d
  pr : 0 < r
  aa : 43 + 203*b + 4*b^2 + 2*(1+b)*r ≤ a^2*b^2
  ab : 24 + b + 2*r ≤ a*b
  ad : 35 + (23+b)*d + d*r ≤ a*b*d
  br : 22 + r ≤ b*r

open Sites

private lemma normalize {a b c x t : ℝ} (ht : 0 < t) (h : a*t + b*x ≤ c*t) :
    a + b*(x/t) ≤ c := by
  rw [← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ ht]
  linarith only [h]

private lemma pass_sup {f : ℕ → ℝ} {a b c : ℝ} (hb : 0 < b)
    (h : ∀ n, a+b*f n ≤ c) : a+b*sSup (Set.range f) ≤ c := by
  rw [← le_sub_iff_add_le',← le_div_iff₀' hb]
  apply csSup_le (Set.range_nonempty f)
  rintro _ ⟨n,rfl⟩
  rw [le_div_iff₀' hb]
  linarith [h n]

theorem parameter_laws (V : Prices) :
    ∃ r, Laws (price V A) (price V B) (price V D) r := by
  have pos {s : Finset F} (h : 0 ∈ s) : 0 < price V s := by
    have hh := value_mono V digit (Finset.singleton_subset_iff.mpr h)
    rw [value_single] at hh
    exact one_pos.trans_le hh
  have ha : 0 < price V A := pos (by decide)
  have hb : 0 < price V B := pos (by decide)
  have hd : 0 < price V D := pos (by decide)
  let f (n : ℕ) := nested V (layers n) / price V B ^ (layers n).depth
  let r := sSup (Set.range f)
  have g (n) : 24 + price V B + 2*f n ≤ price V A * price V B :=
    normalize (pow_pos hb _) (ab V (valid n))
  have bdd : BddAbove (Set.range f) := by
    refine ⟨price V A * price V B / 2, ?_⟩
    rintro _ ⟨n,rfl⟩
    linarith [g n]
  have upper (n : ℕ) : f n ≤ r := le_csSup bdd (Set.mem_range_self n)
  have step (n : ℕ) : 22 + f n ≤ price V B * r := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (upper (n+1)) hb.le)
    simp only [f,layers,more,show ∀ p : Layers, (Sites.step p).depth = p.depth + 1 from fun _ => rfl,
      pow_succ]
    field_simp
  have hr : 22 + r ≤ price V B * r := by
    rw [← le_sub_iff_add_le']
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨n,rfl⟩
    linarith only [step n]
  have h₀ : f 0 = 0 := by simp [f,nested,layers,total]
  have hp : 0 < r := pos_of_mul_pos_right (by linarith [upper 0] : 0 < price V B * r) hb.le
  exact ⟨r, ha, hb, hd, hp,
    pass_sup (f := f) (by positivity) (fun n => normalize (pow_pos hb _) (aabb V (valid n))),
    pass_sup (by norm_num) g,
    pass_sup (f := f) hd (fun n => normalize (pow_pos hb _) (abd V (valid n))),hr⟩

end Shannon.F11

module

public import Shannon.ParityHole
public import Shannon.RegionTensor

@[expose] public section

/-!
# Matchings on three fresh positions and a residual block

The three positions and the block are the vertices of a complete graph.
Keep the six edges as masks, using the odd class when the block is
present. Three edges with no vertex of degree one are equal or form a
triangle. Thus opposite edges add, and the three sums form a ternary
line. The nonempty even class of the block supplies the singleton side
of an ordered comparison.
-/

noncomputable section
namespace Shannon
open Tensor Target Region

namespace Region.Pattern
variable {α ι : Type} {T : Graph} {V : Global T} {D : Host α} {F : Pattern D ι}
  {l m r : List ι} {a b c : ℝ}

def lineTest (F : Pattern D ι) (l m r : List ι) : Bool :=
  [0,1,2].all fun i : Fin 3 => [0,1,2].all fun j : Fin 3 => [0,1,2].all fun k : Fin 3 =>
    (![l,m,r] i).all fun u => (![l,m,r] j).all fun v => (![l,m,r] k).all fun w =>
      !(F.reads u v w) || i + j + k == 0

lemma Priced.line (A : F.Priced V l a) (B : F.Priced V m b) (C : F.Priced V r c)
    (hd : ∀ x, D.H x x x) (h : F.lineTest l m r) : F.Priced V (l++m++r) (K V a b c) := by
  apply combine _ hd ternary (P := fun i x => ∃ u ∈ ![l,m,r] i, F.part u x)
  · intro i
    fin_cases i
    · exact A
    · exact B
    · exact C
  · rintro i x ⟨u,hu,hx⟩
    refine ⟨u,?_,hx⟩
    fin_cases i <;> simp at hu <;> simp [hu]
  rintro i j k x y z ⟨u,hu,hx⟩ ⟨v,hv,hy⟩ ⟨w,hw,hz⟩ he
  have all : ∀ i : Fin 3, i ∈ [0,1,2] := by decide
  simp only [lineTest,List.all_eq_true] at h
  change C3 i j k
  simpa [C3,F.test hx hy hz he] using h i (all _) j (all _) k (all _) _ hu _ hv _ hw

end Region.Pattern

namespace Parity.Matching
variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {i j k : ℕ}
  {x y : ℝ}

private structure Tag where
  a : Fin 2
  b : Fin 2
  c : Fin 2
  r : Digit

private def reads (u v w : Tag) :=
  S2 u.a v.a w.a ∧ S2 u.b v.b w.b ∧ S2 u.c v.c w.c ∧ Ak 2 u.r v.r w.r

private instance (u v w : Tag) : Decidable (reads u v w) := by
  unfold reads S2 Ak
  infer_instance

private def cells (D : Board) (J : Mask) (i j k : ℕ) :
    Pattern (arena D (insert i (insert j (insert k J)))) Tag where
  part u := lift D i u.a (lift D j u.b (lift D k u.c (part D J u.r)))
  reads u v w := decide (reads u v w)
  test := by
    intro u v w X Y Z a b c h
    have s := clear_reads i h
    have t := clear_reads j s
    refine decide_eq_true ⟨?_,?_,?_,signs a.2.2.2.2.2.2 b.2.2.2.2.2.2 c.2.2.2.2.2.2 (clear_reads k t)⟩
    · rw [← a.1,← b.1,← c.1]
      exact projected (h i)
    · rw [← a.2.2.1,← b.2.2.1,← c.2.2.1]
      exact projected (s j)
    · rw [← a.2.2.2.2.1,← b.2.2.2.2.1,← c.2.2.2.2.1]
      exact projected (t k)

private def mul (t : Fin 2) (a r : ℝ) := if t = 0 then a*r else r

private lemma site (t : Fin 2) (hi : i ∉ J) {p : Word → Prop}
    (hp : ∀ z, p z → Good D J z) (h : Has V (arena D J) p x) :
    Has V (arena D (insert i J)) (lift D i t p) (mul t (D i).total x) := by
  fin_cases t
  · exact present hi hp h
  · exact absent hi hp h

private lemma edge (hi : i ∉ insert j (insert k J)) (hj : j ∉ insert k J) (hk : k ∉ J)
    (a b c : Fin 2) {r : Digit} (h : Price V D J r x) :
    (cells D J i j k).Priced V [⟨a,b,c,r⟩]
      (mul a (D i).total (mul b (D j).total (mul c (D k).total x))) := by
  apply Pattern.leaf
  exact site a hi (fun _ p => good_lift (fun _ q => good_lift (fun _ z => z.1) q) p)
    (site b hj (fun _ p => good_lift (fun _ z => z.1) p) (site c hk (fun _ z => z.1) h))

def line (V : Global T) (a b c x s : ℝ) :=
  K V (a*x+b*(c*s)) (b*x+a*(c*s)) (c*x+a*(b*s))

set_option maxHeartbeats 600000 in
lemma step (hi : i ∉ insert j (insert k J)) (hj : j ∉ insert k J) (hk : k ∉ J)
    (X : Price V D J 1 x) (Y : Price V D J 2 y) :
    Price V D (insert i (insert j (insert k J))) 2
      (S V (line V (D i).total (D j).total (D k).total x 1) y) := by
  have Z := center V D J
  have p := (edge hi hj hk 0 1 1 X).join (edge hi hj hk 1 0 0 Z) false rfl
  have q := (edge hi hj hk 1 0 1 X).join (edge hi hj hk 0 1 0 Z) false rfl
  have r := (edge hi hj hk 1 1 0 X).join (edge hi hj hk 0 0 1 Z) false rfl
  have h := (p.line q r (refl _ _) rfl).join (edge hi hj hk 1 1 1 Y) true rfl
  apply h.weaken
  rintro u ⟨t,ht,hu⟩
  have e : next t.a (next t.b (next t.c t.r)) = 2 := by
    simp only [List.mem_append,List.mem_singleton] at ht
    rcases ht with ((((rfl|rfl)|(rfl|rfl))|(rfl|rfl))|rfl) <;> rfl
  rw [← e]
  apply part_lift hi
  exact ⟨hu.1,hu.2.1,part_lift hj ⟨hu.2.2.1,hu.2.2.2.1,part_lift hk hu.2.2.2.2⟩⟩

open Filter
open scoped Topology

private lemma limit {a b c s : ℝ} {f : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hx : 0 < x) (hf : Tendsto f atTop (𝓝 (x/s))) :
    Tendsto (fun n => line V a b c (f n) 1) atTop (𝓝 (line V a b c x s / s)) := by
  unfold line
  have aux (a b c : ℝ) :
      Tendsto (fun n => a*f n+b*(c*1)) atTop (𝓝 ((a*x+b*(c*s))/s)) := by
    rw [mul_one,← mul_assoc b]
    exact scaled_add _ hs (scaled_mul _ hf)
  exact scaled_line hs (aux ..) (aux ..) (aux ..) (by positivity) (by positivity) (by positivity)

theorem normalized {w l : ℕ} {B : Block}
    (hi : i ∉ insert j (insert k J)) (hj : j ∉ insert k J) (hk : k ∉ J)
    (pi : i < w) (pj : j < w) (pk : k < w)
    (X : Claim V D w B J 1 l x) (Y : Claim V D w B J 2 l y) :
    Claim V D w B (insert i (insert j (insert k J))) 2 l
      (S V (line V (D i).total (D j).total (D k).total x (B.q^l)) y) := by
  obtain ⟨f,hf,H⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  have hi' := (D i).positive
  have hj' := (D j).positive
  have hk' := (D k).positive
  have hs := pow_pos B.pos l
  refine ⟨by simpa [pi,pj,pk] using X.small, Axial.sp V Y.pos,?_,_,
    scaled_S hs (limit hi' hj' hk' hs X.pos hf) hg ?_ Y.pos,?_⟩
  · intro e
    rw [e,pow_zero]
    exact step hi hj hk (X.base e) (Y.base e)
  · have hx := X.pos
    exact lt_of_lt_of_le (by positivity : 0 < (D i).total*x + (D j).total*((D k).total*B.q^l))
      (ternary.lower V ![_,_,_] 0)
  filter_upwards [H,G] with n hn hm
  have hn₁ : i ∉ insert j (insert k (span w J (l*n))) := by
    simpa [span,not_le.mpr pi] using hi
  have hn₂ : j ∉ insert k (span w J (l*n)) := by simpa [span,not_le.mpr pj] using hj
  have hn₃ : k ∉ span w J (l*n) := by simp [span,hk,not_le.mpr pk]
  simpa only [span,Finset.insert_union,pad,ite_eq_left pi,ite_eq_left pj,ite_eq_left pk]
    using step hn₁ hn₂ hn₃ hn hm

/-! ## Two new positions

The two incident edges can be joined either before or after the
edge between the new positions. In the first case the three edges
give a ternary quotient. In the second they give an ordered split. -/

private structure PairTag where
  a : Fin 2
  b : Fin 2
  r : Digit

private def pairReads (u v w : PairTag) :=
  S2 u.a v.a w.a ∧ S2 u.b v.b w.b ∧ Ak 2 u.r v.r w.r

private instance (u v w : PairTag) : Decidable (pairReads u v w) := by
  unfold pairReads S2 Ak
  infer_instance

private def duo (D : Board) (J : Mask) (i j : ℕ) :
    Pattern (arena D (insert i (insert j J))) PairTag where
  part u := lift D i u.a (lift D j u.b (part D J u.r))
  reads u v w := decide (pairReads u v w)
  test := by
    intro u v w X Y Z a b c h
    have s := clear_reads i h
    refine decide_eq_true ⟨?_,?_,signs a.2.2.2.2 b.2.2.2.2 c.2.2.2.2 (clear_reads j s)⟩
    · rw [← a.1,← b.1,← c.1]
      exact projected (h i)
    · rw [← a.2.2.1,← b.2.2.1,← c.2.2.1]
      exact projected (s j)

private lemma vertex (hi : i ∉ insert j J) (hj : j ∉ J)
    (a b : Fin 2) {r : Digit} (h : Price V D J r x) :
    (duo D J i j).Priced V [⟨a,b,r⟩] (mul a (D i).total (mul b (D j).total x)) := by
  apply Pattern.leaf
  exact site a hi (fun _ p => good_lift (fun _ q => q.1) p) (site b hj (fun _ z => z.1) h)

def pairValue (V : Global T) (tr : Bool) (a b x y c : ℝ) :=
  if tr then S V (K V (a*x) (b*x) (a*b*c)) y else S V (a*x+b*x) (y+a*b*c)

private lemma pairStep (tr : Bool) (hi : i ∉ insert j J) (hj : j ∉ J)
    (X : Price V D J 1 x) (Y : Price V D J 2 y) :
    Price V D (insert i (insert j J)) 2 (pairValue V tr (D i).total (D j).total x y 1) := by
  have A := vertex hi hj 0 1 X
  have B := vertex hi hj 1 0 X
  have C := vertex hi hj 0 0 (center V D J)
  have E := vertex hi hj 1 1 Y
  change (duo D J i j).Priced V _ ((D i).total*((D j).total*1)) at C
  rw [← mul_assoc] at C
  cases tr
  · apply ((A.join B false rfl).join (E.join C false rfl) true rfl).weaken
    rintro z ⟨t,ht,h⟩
    have e : next t.a (next t.b t.r) = 2 := by
      simp only [List.mem_append,List.mem_singleton] at ht
      rcases ht with ((rfl|rfl)|(rfl|rfl)) <;> rfl
    rw [← e]
    exact part_lift hi ⟨h.1,h.2.1,part_lift hj h.2.2⟩
  · apply ((A.line B C (refl _ _) rfl).join E true rfl).weaken
    rintro z ⟨t,ht,h⟩
    have e : next t.a (next t.b t.r) = 2 := by
      simp only [List.mem_append,List.mem_singleton] at ht
      rcases ht with (((rfl|rfl)|rfl)|rfl) <;> rfl
    rw [← e]
    exact part_lift hi ⟨h.1,h.2.1,part_lift hj h.2.2⟩

private lemma pairLimit (tr : Bool) {a b c : ℝ} {f g : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hf : Tendsto f atTop (𝓝 (x/c))) (hg : Tendsto g atTop (𝓝 (y/c))) :
    Tendsto (fun n => pairValue V tr a b (f n) (g n) 1) atTop
      (𝓝 (pairValue V tr a b x y c / c)) := by
  cases tr <;> simp only [pairValue,ite_true,ite_false,Bool.false_eq_true,mul_one]
  · apply scaled_S hc _ (scaled_add _ hc hg) (by positivity) (by positivity)
    rw [add_div]
    exact (scaled_mul a hf).add (scaled_mul b hf)
  · have h : Tendsto (fun _ : ℕ => a*b) atTop (𝓝 (a*b*c/c)) := by
      rw [mul_div_cancel_right₀ _ hc.ne']
      exact tendsto_const_nhds
    apply scaled_S hc (scaled_line hc (scaled_mul a hf) (scaled_mul b hf) h (by positivity)
      (by positivity) (by positivity)) hg _ hy
    exact lt_of_lt_of_le (mul_pos ha hx) (ternary.lower V ![_,_,_] 0)

theorem pairNormalized {w l : ℕ} {B : Block} (tr : Bool)
    (hi : i ∉ insert j J) (hj : j ∉ J) (pi : i < w) (pj : j < w)
    (X : Claim V D w B J 1 l x) (Y : Claim V D w B J 2 l y) :
    Claim V D w B (insert i (insert j J)) 2 l
      (pairValue V tr (D i).total (D j).total x y (B.q^l)) := by
  obtain ⟨f,hf,H⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  have a := (D i).positive
  have b := (D j).positive
  have c := pow_pos B.pos l
  have hy := Y.pos
  refine ⟨by simpa [pi,pj] using X.small,?_,?_,_,pairLimit tr a b c X.pos hy hf hg,?_⟩
  · unfold pairValue
    split <;> apply Axial.sp <;> positivity
  · intro e
    rw [e,pow_zero]
    exact pairStep tr hi hj (X.base e) (Y.base e)
  filter_upwards [H,G] with n hn hm
  have hn₁ : i ∉ insert j (span w J (l*n)) := by simpa [span,not_le.mpr pi] using hi
  have hn₂ : j ∉ span w J (l*n) := by simp [span,hj,not_le.mpr pj]
  simpa only [span,Finset.insert_union,pad,ite_eq_left pi,ite_eq_left pj]
    using pairStep tr hn₁ hn₂ hn hm

end Parity.Matching
end Shannon

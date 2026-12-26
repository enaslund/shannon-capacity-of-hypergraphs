module

public import Shannon.ActiveZeros

@[expose] public section

/-!
# A three-row selector

With primary rows a,b and third row c, retain the old active upper
spaces and also those for which a+b is zero on U and the restrictions of
a,c to U span at most one dimension. In the latter case one of a,c,a+c
vanishes on U. This description avoids a rank computation in the proof.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] {T : Space E}

def three (a b c : Form E) : Rows 3 E := ![a,b,c]

def selector (R : Rows 3 E) (T : Space E) : Prop :=
  hit (R 0 + R 1) T ∨ ¬hit (R 0) T ∨ ¬hit (R 2) T ∨ ¬hit (R 0 + R 2) T

def tripleEquiv (E : Type) [AddCommGroup E] [Module F E] :
    Form E × Form E × Form E ≃ Rows 3 E where
  toFun p := three p.1 p.2.1 p.2.2
  invFun R := (R 0,R 1,R 2)
  left_inv _ := rfl
  right_inv R := by funext i; fin_cases i <;> rfl

lemma union_weight (a c : Form E) :
    ind (¬hit a T ∨ ¬hit c T ∨ ¬hit (a+c) T) =
      ind (¬hit a T) + ind (¬hit c T) + ind (¬hit (a+c) T) -
        2*(ind (¬hit a T) * ind (¬hit c T)) := by
  by_cases ha : hit a T <;> by_cases hc : hit c T
  · by_cases h : hit (a+c) T <;> norm_num [ind,ha,hc,h]
  · have h : hit (a+c) T := by
      by_contra g
      exact ha (miss (by simpa only [add_assoc,double,add_zero] using add_miss g hc))
    norm_num [ind,ha,hc,h]
  · have h : hit (a+c) T := by
      by_contra g
      exact hc (miss (by simpa only [← add_assoc,double,zero_add] using add_miss ha g))
    norm_num [ind,ha,hc,h]
  · norm_num [ind,ha,hc,add_miss ha hc]

variable [Finite E] {d : ℕ}

lemma triple_mean (f : Rows 3 E → ℝ) :
    (𝔼 R, f R) = 𝔼 a, 𝔼 b, 𝔼 c, f (three a b c) := by
  rw [← Fintype.expect_equiv (tripleEquiv E) (fun p => f (three p.1 p.2.1 p.2.2))
    f (fun _ => rfl)]
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply mean_eq
  intro a
  rw [← Finset.univ_product_univ,Finset.expect_product]


lemma shifted_miss (a : Form E) (T : Space E) (h : Module.finrank F T = d) :
    𝔼 b, ind (¬hit (a+b) T) = 1/2^d := by
  rw [← prob_miss h]
  exact Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ => rfl

lemma selector_marginal (d : ℕ) :
    let x : ℝ := 1/2^d
    Marginal (E := E) d selector (1-x/2+3*x^2/4-x^3/4) := by
  intro x T hT
  let U (a c : Form E) := ¬hit a T ∨ ¬hit c T ∨ ¬hit (a+c) T
  have e (a b c : Form E) :
      ind (selector (three a b c) T) = 1 - ind (¬hit (a+b) T) * (1-ind (U a c)) := by
    change ind (hit (a+b) T ∨ U a c) = _
    by_cases h : hit (a+b) T <;> by_cases g : U a c <;> simp [ind,h,g]
  have m : 𝔼 a, 𝔼 c, ind (U a c) =
      3*(1/2^(d+1))-2*(1/2^(d+1))^2 := by
    unfold U
    simp_rw [union_weight,Finset.expect_sub_distrib,Finset.expect_add_distrib,
      shifted_miss _ T hT,Fintype.expect_const,← Finset.mul_expect,prob_miss hT,
      ← Finset.expect_mul,prob_miss hT]
    ring
  rw [triple_mean]
  simp_rw [e,Finset.expect_sub_distrib,Fintype.expect_const,← Finset.mul_expect,
    ← Finset.expect_mul,shifted_miss _ T hT]
  unfold x
  rw [← Finset.mul_expect]
  simp_rw [Finset.expect_sub_distrib,Fintype.expect_const,m,pow_succ]
  ring


variable {a b c : Form E} {X Y Z : Flag E}

lemma killed_active (h : Dims d X) (u : killed (three a b c) X.1) :
    selector (three a b c) X.2 := by
  have ha := killed_iff.mp u 0
  have hc := killed_iff.mp u 2
  change ¬hit a X.1 at ha
  change ¬hit c X.1 at hc
  rw [← h.adjoin]
  change _ ∨ ¬hit a _ ∨ ¬hit c _ ∨ ¬hit (a+c) _
  right
  rw [hit_adjoin ha,hit_adjoin hc,hit_adjoin (add_miss ha hc),LinearMap.add_apply]
  exact (show ∀ x y : F, x ≠ 1 ∨ y ≠ 1 ∨ x+y ≠ 1 by decide) _ _

omit [Finite E] in
lemma disjoint (p : claimed a b (hit c) X) (u : killed (three a b c) X.1) : False := by
  obtain ⟨i,r,h⟩ := p
  have ha : ¬hit a X.1 := killed_iff.mp u 0
  have hb : ¬hit b X.1 := killed_iff.mp u 1
  have hc : ¬hit c X.1 := killed_iff.mp u 2
  fin_cases i
  · exact hc (h rfl)
  · exact (show Arm a b (hit c) X from r).elim (fun g => ha g.1) (fun g => hb g.2.1)
  · exact (show Arm b a (hit c) X from r).elim (fun g => hb g.1) (fun g => ha g.2.1)

omit [Finite E] in
private lemma predecessor_arm {x y : E}
    (ha : ¬hit a (adjoin T y)) (hb : ¬hit b (adjoin T y)) (hc : ¬hit c (adjoin T y))
    (p : Arm a b (hit c) (pair T x y)) : False := by
  have cut' (u : Form E) (hu : ¬hit u (adjoin T y)) (e : hit u (adjoin T x)) :
      (pair T x y).2 ⊓ u.ker = adjoin T y := by
    have ht : ¬hit u T := fun g => hu (g.mono (le_adjoin _ _))
    change adjoin (adjoin T x) y ⊓ u.ker = _
    rw [cut_zero _ _ _ (miss hu (here T y)),cut_one ht ((hit_adjoin ht).mp e)]
  rcases p with p|p
  · have h := p.2
    rw [cut' a ha p.1] at h
    exact hb h
  · have h := p.2.2
    rw [cut' b hb p.2.1] at h
    exact hc h


omit [Finite E] in
lemma predecessor (e : Edge X Y Z) (p : claimed a b (hit c) X)
    (u : killed (three a b c) Y.1) : False := by
  rcases e with ⟨T,x,y,z,t,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · exact disjoint p u
  obtain ⟨i,r,h⟩ := p
  have ha : ¬hit a (adjoin T y) := killed_iff.mp u 0
  have hb : ¬hit b (adjoin T y) := killed_iff.mp u 1
  have hc : ¬hit c (adjoin T y) := killed_iff.mp u 2
  fin_cases i
  · have h' : Core a b (pair T x y) := r
    exact h'.2.2 (adjoin_le (miss (add_miss h'.1 h'.2.1)) (miss (add_miss ha hb) (here T y)))
  · exact predecessor_arm (x := x) ha hb hc r
  · exact predecessor_arm (x := x) hb ha hc r

variable {β : Type} {G : Model β} {L : β → Flag E} {s : Finset β} {w : β → ℝ}
    {V : Global cap} {g t : ℝ}

lemma joint (V : Global cap) (a b c : Form E) (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    signed.price V (weights V G w L s a b (hit c)) +
      cost V G w (keep L s (fun X => killed (three a b c) X.1)) ≤
      cost V G w (keep L s (fun X => selector (three a b c) X.2)) := by
  refine (add_le_add_left (signedValue V a b (hit c) h hw) _).trans ?_
  apply (h.sub (subset _ _ _)).split V hw
  · intro i hi
    obtain ⟨i',_,r,_⟩ := kept.mp hi
    exact kept.mpr ⟨i',Or.inl (r.active (h.dims i').1)⟩
  · intro i hi
    exact kept.mpr ⟨(kept.mp hi).1,killed_active (h.dims (kept.mp hi).1) (kept.mp hi).2⟩
  · exact fun _ hi hj => disjoint (kept.mp hi).2 (kept.mp hj).2
  · exact fun _ _ _ hi hj _ e => predecessor e (kept.mp hi).2 (kept.mp hj).2


theorem returns (hg : Bound E V d g) (ht : Uniform E V (d+1) t) :
    let x : ℝ := 1/2^(d+1)
    let a := (1-x)*x^2/2
    let b := (1-x)*(1+x/2)*g
    Select V E (d+1) (1-x/2+3*x^2/4-x^3/4)
      (A V a b b + x^3*(Points.price V 3 t/8)) := by
  intro x α τ
  refine ⟨Rows 3 E,inferInstance,inferInstance,selector,selector_marginal (d+1),?_⟩
  intro β G L s w h hw
  let m := ∑ i ∈ s, w i
  let W (a b c : Form E) := weights V G w L s a b (hit c)
  let Q (R : Rows 3 E) := cost V G w (keep L s fun X => killed R X.1)
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => hw i
  have hp : Marginal (E := E) d hit (1-x) := fun _ hT => prob_hit hT
  have ht' : τ = (1-x)*(g+x*g/2) := by unfold τ; ring
  have hw' (i : Fin 3) : m * ![α,τ,τ] i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i := by
    fin_cases i
    · exact (mul_comm m α).trans_le (center_average h w id (χ := hit) hp).ge
    · rw [ht']; exact arm_average h hw hg hg
    · rw [ht',Finset.expect_comm]; exact arm_average h hw hg hg
  have signedMean := three_means V signed W (fun a b c => weights_nonneg _ _ _ _ _ _ _ _ hw)
    (v := fun i => m * ![α,τ,τ] i) hw'
  rw [signed.scale V _ hm] at signedMean
  have hq : x^3 * (Points.price V 3 t/8) * m ≤ 𝔼 R, Q R := by
    have he : x^3 * (Points.price V 3 t/8) = (1/2^(d+1+1))^3 * Points.price V 3 t := by
      unfold x
      rw [pow_succ _ (d+1)]
      ring
    rw [he]
    exact zero_mass 3 h hw ht
  rw [add_mul,mul_comm (A _ _ _ _),triple_mean]
  rw [triple_mean] at hq
  refine (add_le_add signedMean hq).trans ?_
  simp_rw [← Finset.expect_add_distrib]
  exact mean_le fun a => mean_le fun b => mean_le fun c => joint V a b c h hw

end Shannon.Layer.Active


module

public import Shannon.AdmForms
public import Shannon.AdmCircuit

@[expose] public section

/-!
# Certified computations with signed linear forms

The three coefficients of each form are evaluated by directed arithmetic.
A support proof carries exact real witnesses for these coefficients. The
same convention for points records simultaneous upper bounds.
-/
namespace Shannon.Adm

open Tensor AdmCircuit

def Tracks (y : ℕ → ℝ) (t : Tr Term) (p : Tr ℝ) : Prop :=
  Valid (costs y) t.a p.a ∧ Valid (costs y) t.b p.b ∧ Valid (costs y) t.c p.c

def Supports (V : Global adm) (y : ℕ → ℝ) (t : Tr Term) : Prop :=
  ∃ p, Tracks y t p ∧ Lower V p

def Input (V : Global adm) (y : ℕ → ℝ) (t : Tr Term) : Prop :=
  ∃ p, Tracks y t p ∧ Upper V p

def product (l : Term) (p m k : Tr Term) : Tr Term :=
  ⟨add (add (prod p.a k.a) (prod (prod p.b m.a) k.b)) (prod p.c k.c),
   add (prod (prod p.b m.b) k.b) (prod p.c k.a),
   add (prod p.b (add (prod m.a k.a) (prod m.c k.c))) (prod (prod p.c l) k.b)⟩

def dot (p k : Tr Term) : Term :=
  add (add (prod p.a k.a) (prod p.b k.b)) (prod p.c k.c)

def frac (m d : ℕ) := lit (m*D/d)

lemma frac_ok {y : ℕ → ℝ} {m d : ℕ} (hd : 0 < d) :
    Valid (costs y) (frac m d) ((m:ℝ)/d) := by
  refine (literal _).weaken ?_
  unfold mass
  rw [div_le_div_iff₀ dr (by positivity)]
  exact_mod_cast Nat.div_mul_le_self (m*D) d

structure Data (V : Global adm) (y : ℕ → ℝ) (p q : ℕ) : Prop where
  pos : 0 < p + q + q
  box : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1
  lambda : y 0 = lam V
  unit : Upper V ⟨y 2,y 2,y 2⟩
  contact : Upper V ⟨y 3,y 4,y 4⟩
  form : Lower V ⟨((p:ℝ)/(p+q+q))/y 3,((q:ℝ)/(p+q+q))/y 4,((q:ℝ)/(p+q+q))/y 4⟩

variable {V : Global adm} {y : ℕ → ℝ} {p q : ℕ}

lemma Supports.swap {a : Tr Term} (ha : Supports V y a) : Supports V y a.swap := by
  obtain ⟨r,⟨h₁,h₂,h₃⟩,hr⟩ := ha
  exact ⟨r.swap,⟨h₁,h₃,h₂⟩,lower_swap V hr⟩

lemma Supports.product {a b c : Tr Term} {l : Term} (ha : Supports V y a)
    (hb : Supports V y b) (hc : Input V y c) (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    (hl : Valid (costs y) l (lam V)) :
    Supports V y (Adm.product l a b c) := by
  obtain ⟨r,⟨r₁,r₂,r₃⟩,hr⟩ := ha
  obtain ⟨s,⟨s₁,s₂,s₃⟩,hs⟩ := hb
  obtain ⟨t,⟨t₁,t₂,t₃⟩,ht⟩ := hc
  have hn := nn hy
  exact ⟨⟨_,_,_⟩,⟨((r₁.prod t₁).add hn ((r₂.prod s₁).prod t₂)).add hn (r₃.prod t₃),
    ((r₂.prod s₂).prod t₂).add hn (r₃.prod t₁),
    (r₂.prod ((s₁.prod t₁).add hn (s₃.prod t₃))).add hn ((r₃.prod hl).prod t₂)⟩,
      square_form V hr hs ht r₂.1 r₃.1⟩

lemma Supports.dot {a c : Tr Term} (ha : Supports V y a) (hc : Input V y c)
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (w : ℕ) :
    0 ≤ cost (costs y) (bill (Adm.dot a c) w) := by
  obtain ⟨r,⟨r₁,r₂,r₃⟩,hr⟩ := ha
  obtain ⟨t,⟨t₁,t₂,t₃⟩,ha,hb,hc,ht⟩ := hc
  exact payable (((r₁.prod t₁).add (nn hy) (r₂.prod t₂)).add (nn hy) (r₃.prod t₃))
    ((hr _ _ _ ha hb hc).trans ht) w

abbrev Hint := List ℕ

def atVar (x : Hint) (i : ℕ) := leaf (x[i]?.getD 0 * D / 10^12) i false
def atInv (x : Hint) (i : ℕ) := leaf (10^12 * D / x[i]?.getD 0) i true

def onUnit (x : Hint) : Tr Term := ⟨atVar x 2, atVar x 2, atVar x 2⟩
def onContact (x : Hint) : Tr Term := ⟨atVar x 3, atVar x 4, atVar x 4⟩
def onForm (x : Hint) (p q : ℕ) : Tr Term :=
  ⟨prod (frac p (p+q+q)) (atInv x 3),
    prod (frac q (p+q+q)) (atInv x 4),prod (frac q (p+q+q)) (atInv x 4)⟩
def onEnd (x : Hint) : Tr Term :=
  ⟨prod (frac 1 2) (atInv x 0),frac 1 2,frac 1 2⟩

namespace Data

variable (h : Data V y p q) (x : Hint)
include h

lemma unit_ok : Input V y (onUnit x) := by
  have hv : Valid (costs y) (atVar x 2) (y 2) := input h.box _ 2 false
  exact ⟨⟨_,_,_⟩,⟨hv,hv,hv⟩,h.unit⟩

lemma contact_ok : Input V y (onContact x) := by
  have ha : Valid (costs y) (atVar x 3) (y 3) := input h.box _ 3 false
  have hb : Valid (costs y) (atVar x 4) (y 4) := input h.box _ 4 false
  exact ⟨⟨_,_,_⟩,⟨ha,hb,hb⟩,h.contact⟩

lemma form_ok : Supports V y (onForm x p q) := by
  have ha : Valid (costs y) (atInv x 3) (y 3)⁻¹ := input h.box _ 3 true
  have hb : Valid (costs y) (atInv x 4) (y 4)⁻¹ := input h.box _ 4 true
  have h₁ := (frac_ok (m := p) h.pos).prod ha
  have h₂ := (frac_ok (m := q) h.pos).prod hb
  push_cast at h₁ h₂
  refine ⟨_,?_,h.form⟩
  simpa only [div_eq_mul_inv] using
    (show Tracks y (onForm x p q) ⟨_,_,_⟩ from ⟨h₁,h₂,h₂⟩)

lemma end_ok : Supports V y (onEnd x) := by
  have hl : Valid (costs y) (atInv x 0) (y 0)⁻¹ := input h.box _ 0 true
  rw [h.lambda] at hl
  have half := frac_ok (y := y) (m := 1) (d := 2) (by decide)
  norm_num at half
  refine ⟨_,?_,lower_end V⟩
  have he : 1/(2*lam V) = 1/2*(lam V)⁻¹ := by ring
  rw [he]
  exact ⟨half.prod hl,half,half⟩

lemma lambda_ok : Valid (costs y) (atVar x 0) (lam V) := by
  rw [← h.lambda]
  exact input h.box _ 0 false

end Data

def boundsFor (p q n d : ℕ) : List (ℕ × ℕ) :=
  [(1,2),(1,1),(d,n),(p,p+q+q),(q,p+q+q)]

theorem from_supports {n d : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hd : 0 < d) (hn : d ≤ n) (acc : Vec)
    (checked : exceeds acc (boundsFor p q n d) = true)
    (h : ∀ V y, Data V y p q → 0 ≤ cost (costs y) acc) :
    (n:ℝ)/d < capacity (Ak 2) := by
  by_contra! hu
  obtain ⟨V⟩ := global_exists adm
  have hden : 0 < (p:ℝ)+q+q := by positivity
  have hs : (p:ℝ)/(p+q+q) + q/(p+q+q:ℝ) + q/(p+q+q:ℝ) = 1 := by
    rw [← add_div,← add_div,div_self hden.ne']
  obtain ⟨a,b,ha,hb,hk,hf⟩ := ordinary V (by positivity) (by positivity) hs
  have ha' : a ≤ 1 := (Target.signed.lower V ![a,b,b] 0).trans hk.2.2.2
  have hb' : b ≤ 1 := (Target.signed.lower V ![a,b,b] 1).trans hk.2.2.2
  have hl := (endpointLaws V).slope_lower
  have hs' : 1 ≤ (n:ℝ)/d := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  have hs'' : 0 < (n:ℝ)/d := zero_lt_one.trans_le hs'
  let y : ℕ → ℝ
    | 0 => lam V
    | 1 => 1
    | 2 => ((n:ℝ)/d)⁻¹
    | 3 => a
    | 4 => b
    | _ => 1
  have hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1 := by
    rintro (_|_|_|_|_|i)
    · exact ⟨lam_pos V,(endpointLaws V).slope_upper⟩
    · exact ⟨zero_lt_one,le_rfl⟩
    · exact ⟨inv_pos.mpr hs'', inv_le_one_of_one_le₀ hs'⟩
    · exact ⟨hk.1,ha'⟩
    · exact ⟨hk.2.1,hb'⟩
    · exact ⟨zero_lt_one,le_rfl⟩
  apply cost_contradiction _ _ checked hy _ (h V y
    ⟨by omega,hy,rfl,upper_unit V hs'' hu,hk,hf⟩)
  intro i m k he
  have hi : i < 5 := by
    have ht := (List.getElem?_eq_some_iff.mp he).choose
    simpa [boundsFor] using ht
  interval_cases i <;> simp [boundsFor] at he <;> obtain ⟨rfl,rfl⟩ := he
  · norm_num [y,lam]
    exact hl
  · simp [y]
  · simp [y]
  · simpa [y] using ha
  · simpa [y] using hb

end Shannon.Adm
